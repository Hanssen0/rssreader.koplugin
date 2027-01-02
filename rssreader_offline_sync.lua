--[[
Offline Mode read-state sync: sends the read/unread changes made in the
Offline list to the accounts' servers, and pulls Miniflux read-state deltas.

Automatic mode runs it when the device comes online, before a download, and
before a remote account's tree loads; manual mode only from the Offline
menu or the Dispatcher action. It runs in one go (no yields), so the queue
cannot change under it. Items that fail stay queued for the next run.
]]

local ConfirmBox = require("ui/widget/confirmbox")
local InfoMessage = require("ui/widget/infomessage")
local NetworkMgr = require("ui/network/manager")
local UIManager = require("ui/uimanager")
local logger = require("logger")
local _ = require("gettext")
local T = require("ffi/util").template

local OfflineStore = require("rssreader_offline_store")
local OfflineDownload = require("rssreader_offline_download")

local OfflineSync = {}

local LOG_TAG = "RSSReader Offline"
-- Above this many server requests, an automatic sync asks first.
local CONFIRM_REQUESTS = 20
local BATCH_SIZE = 100

local running = false

local function groupByAccount(queue, only_account)
    local groups, order = {}, {}
    for _i, item in ipairs(queue) do
        if not only_account or item.account == only_account then
            if not groups[item.account] then
                groups[item.account] = {}
                table.insert(order, item.account)
            end
            table.insert(groups[item.account], item)
        end
    end
    return groups, order
end

local function hasBatch(client)
    return type(client.markStoriesAsRead) == "function"
end

local function estimateRequests(client, items)
    local reads, unreads = 0, 0
    for _i, item in ipairs(items) do
        if item.read then
            reads = reads + 1
        else
            unreads = unreads + 1
        end
    end
    if hasBatch(client) then
        return math.ceil(reads / BATCH_SIZE) + unreads
    end
    return reads + unreads
end

-- pcall around a backend call that returns ok, err.
local function call(client, method, ...)
    local fn = client[method]
    if type(fn) ~= "function" then
        return false, "unsupported"
    end
    local call_ok, ok, err = pcall(fn, client, ...)
    if not call_ok then
        return false, ok
    end
    return ok and true or false, err
end

-- Sends one account's items; every item that reached the server goes into
-- the sent set.
local function sendAccount(client, items, sent, prepare)
    local reads, unreads = {}, {}
    for _, item in ipairs(items) do
        table.insert(item.read and reads or unreads, item)
    end
    local function send(batch, method)
        local ready = prepare and prepare(batch) or (not prepare and batch)
        if not ready then return end
        if #ready == 0 then return end
        local ok, err
        if method == "markStoriesAsRead" then
            local stories = {}
            for _, item in ipairs(ready) do table.insert(stories, item.story) end
            ok, err = call(client, method, stories)
        else
            local item = ready[1]
            ok, err = call(client, method, item.feed_id, item.story)
        end
        if ok then
            for _, item in ipairs(ready) do sent[item] = true end
        else
            logger.warn(LOG_TAG, "Mark read state failed", err)
        end
    end
    if hasBatch(client) then
        local size = prepare and BATCH_SIZE or math.max(1, #reads)
        for start = 1, #reads, size do
            local batch = {}
            for i = start, math.min(start + size - 1, #reads) do
                table.insert(batch, reads[i])
            end
            send(batch, "markStoriesAsRead")
        end
    else
        for _, item in ipairs(reads) do send({item}, "markStoryAsRead") end
    end
    for _, item in ipairs(unreads) do send({item}, "markStoryAsUnread") end
end

local function entryId(story)
    local id = type(story) == "table" and (story.id or story.story_id)
    return id and tostring(id) or nil
end

-- Pull account-wide Miniflux changes before uploading pending states or
-- applying retention. Match by entry ID, not virtual feed ID: the same
-- article can exist in multiple downloaded lists.
local function pullMiniflux(account_name, client, full_pull, verify_items, feed_states)
    local manifests, cached = {}, {}
    local queue, queue_err = OfflineStore.loadPending()
    if queue_err then return false, queue_err end
    local all_manifests, manifest_err = OfflineStore.listFeeds(account_name)
    if manifest_err then return false, manifest_err end

    local pending, remote = {}, feed_states or {}
    local cursor = OfflineStore.getReadSyncCursor(account_name)
    local earliest = cursor
    for _, manifest in ipairs(all_manifests) do
        if manifest.account == account_name and manifest.account_type == "miniflux" then
            table.insert(manifests, manifest)
            for _, entry in ipairs(manifest.stories) do
                local id = entryId(entry.story)
                if id then
                    cached[id] = math.max(cached[id] or 0, entry.server_changed_at or 0)
                end
                -- Without a cursor, recover from the server state captured at
                -- fetch time, not the later completion of the download.
                -- Old manifests have only the download time.
                local bound = entry.server_changed_at or entry.downloaded
                if not cursor and type(bound) == "number"
                        and (not earliest or bound < earliest) then
                    earliest = bound
                end
            end
        end
    end
    for _, item in ipairs(queue) do
        if item.account == account_name then
            local id = entryId(item.story)
            if not id then return false, "Missing pending Miniflux entry ID" end
            pending[id] = item
        end
    end

    local new_cursor
    if full_pull then
        -- Seed the watermark before the first download. Subsequent passes
        -- never rewind to an old pending edit; check its current state by ID
        -- before uploading instead.
        local start = (next(cached) or (cursor and next(pending))) and math.max(0, math.floor(earliest or 0) - 1) or nil
        local ok, result = client:fetchChangedEntries(start, function(id, read, changed_at)
            if cached[id] or pending[id] then
                remote[id] = { read = read, changed_at = changed_at }
            end
        end)
        if not ok then return false, result end
        new_cursor = result
    end

    -- Legacy queued edits have no reliable timestamp: preserve them unless
    -- the server already agrees. On equal seconds, keep the local edit.
    local function isResolved(item, state)
        return state and (state.missing or state.read == item.read
            or not OfflineStore.localReadWins(item, state.changed_at))
    end
    local resolved, verify = {}, {}
    for _, item in ipairs(verify_items or {}) do
        verify[entryId(item.story)] = true
    end
    for id, state in pairs(remote) do
        if state.changed_at and state.changed_at < (cached[id] or 0) then
            remote[id] = nil
        end
    end
    for id, item in pairs(pending) do
        local state = remote[id]
        if verify[id] and not isResolved(item, state) then
            -- The bounded delta can miss an entry changed after its upper
            -- boundary. Do not upload on the strength of an absent result.
            local ok, current = client:fetchEntryReadState(id)
            if not ok then return false, current end
            state = current
            remote[id] = current
        end
        if isResolved(item, state) then resolved[item] = true end
    end
    local updated = 0
    for _, manifest in ipairs(manifests) do
        local dirty = false
        for _, entry in ipairs(manifest.stories) do
            local id = entryId(entry.story)
            local state, item = remote[id], pending[id]
            -- A still-pending local edit wins, including in another cached
            -- copy of the same article. Otherwise accept a fresh server state.
            local read
            if item and (not resolved[item] or (state and state.missing)) then
                read = item.read
            elseif state and not state.missing and (not entry.server_changed_at
                    or state.changed_at >= entry.server_changed_at) then
                read = state.read
            end
            if read ~= nil then
                if entry.read ~= read then
                    updated = updated + 1
                    entry.read = read
                    dirty = true
                end
                if state and state.changed_at and (not entry.server_changed_at or state.changed_at > entry.server_changed_at) then
                    entry.server_changed_at = state.changed_at
                    dirty = true
                end
            end
        end
        if dirty and not OfflineStore.saveManifest(manifest.dir, manifest) then
            return false, "Cannot save offline read states"
        end
    end
    if next(resolved) then
        local kept = {}
        for _, item in ipairs(queue) do
            if not resolved[item] then table.insert(kept, item) end
        end
        if not OfflineStore.savePending(kept) then
            return false, "Cannot save pending read states"
        end
    end
    if new_cursor and (not cursor or new_cursor > cursor) then
        OfflineStore.setReadSyncCursor(account_name, new_cursor)
    end
    return true, updated
end

-- Feed pages are a second source of server read-state evidence, potentially
-- newer than the bounded delta. Use the same account-wide reconciliation
-- and queue persistence before choosing which downloaded copies to retain.
function OfflineSync.reconcileFeedStories(account_name, stories)
    local states = {}
    local utils = require("rssreader_menu_utils")
    for _, story in ipairs(stories) do
        local id = entryId(story)
        if id and type(story.changed_at) == "number" then
            states[id] = { read = not utils.isUnread(story), changed_at = story.changed_at }
        end
    end
    return pullMiniflux(account_name, nil, false, nil, states)
end

function OfflineSync.pendingCount(account_name)
    return OfflineStore.countPending(OfflineStore.loadPending(), account_name)
end

function OfflineSync.isAuto()
    return OfflineStore.getSyncMode() == OfflineStore.SYNC_AUTO
end

-- opts.account: only this account's items.
-- opts.confirm: ask first when it would take many requests (automatic runs).
-- opts.quiet: no message when there was nothing to send.
-- opts.pull: also pull Miniflux accounts which have cached stories but no pending changes.
-- opts.push: false for a download in manual upload mode.
-- opts.on_done(result): always called once, also when nothing ran.
function OfflineSync.run(builder, opts)
    opts = opts or {}
    local finished = false
    local function done(result)
        if finished then return end
        finished = true
        if opts.on_done then
            opts.on_done(result or { sent = 0, failed = 0 })
        end
    end

    if running or (OfflineDownload.isDownloading() and not opts.download) then
        done({ sent = 0, failed = 0, pull_skipped = true })
        return
    end

    local queue, queue_err = OfflineStore.loadPending()
    if queue_err then
        UIManager:show(InfoMessage:new{ text = _("Could not load pending read states."), timeout = 3 })
        done({ sent = 0, failed = 0, pull_skipped = true })
        return
    end
    local groups, order = groupByAccount(queue, opts.account)
    if opts.pull then
        local function add(account_name, account_type)
            if account_type == "miniflux" and (not opts.account or account_name == opts.account)
                    and not groups[account_name] then
                groups[account_name] = {}
                table.insert(order, account_name)
            end
        end
        for _, manifest in ipairs(OfflineStore.listFeeds()) do
            add(manifest.account, manifest.account_type)
        end
        for _, entry in ipairs(opts.selection or {}) do
            add(entry.account, entry.account_type)
        end
    end
    local plans, total_items, total_requests = {}, 0, 0
    for _, account_name in ipairs(order) do
        local account = OfflineDownload.findAccount(builder, account_name)
        local client = account and OfflineDownload.getClient(builder, account)
        if client then
            local items = groups[account_name]
            local pull = type(client.fetchChangedEntries) == "function"
            if (pull and opts.pull) or (opts.push ~= false and #items > 0) then
                table.insert(plans, { client = client, account = account_name, pull = pull })
                if opts.push ~= false then
                    total_items = total_items + #items
                    total_requests = total_requests + estimateRequests(client, items) + (pull and #items or 0)
                end
            end
        else
            logger.info(LOG_TAG, "Skipping read states of unavailable account", account_name)
        end
    end

    if #plans == 0 then
        if not opts.quiet then
            UIManager:show(InfoMessage:new{ text = _("No read states to sync."), timeout = 2 })
        end
        done()
        return
    end

    local function go()
        if OfflineDownload.isDownloading() and not opts.download then
            running = false
            done({ sent = 0, failed = 0, pull_skipped = true })
            return
        end
        running = true
        local progress = InfoMessage:new{ text = _("Syncing read states…"), timeout = nil }
        UIManager:show(progress)
        UIManager:forceRePaint()

        local sent, pull_failed = {}, {}
        local updated, failed, sent_count = 0, 0, 0
        local queue_failed = false
        for _, plan in ipairs(plans) do
            if plan.pull and opts.pull then
                local call_ok, ok, count = pcall(pullMiniflux, plan.account, plan.client, true)
                if call_ok and ok then
                    updated = updated + count
                else
                    pull_failed[plan.account] = true
                    logger.warn(LOG_TAG, "Read-state pull failed", plan.account, call_ok and count or ok)
                end
            end
            if opts.push ~= false then
                -- Reload after pulling: newer remote states may have resolved
                -- pending edits, and the queue might have changed before go.
                local current_queue, queue_err = OfflineStore.loadPending()
                local items = groupByAccount(current_queue, plan.account)
                items = items[plan.account] or {}
                local resolved = {}
                if queue_err then
                    queue_failed = true
                    logger.warn(LOG_TAG, "Cannot reload pending read states", queue_err)
                elseif not pull_failed[plan.account] then
                    local prepare
                    if plan.pull then
                        prepare = function(batch)
                            if pull_failed[plan.account] or queue_failed then return nil end
                            local call_ok, ok, count = pcall(pullMiniflux, plan.account, plan.client, false, batch)
                            if not call_ok or not ok then
                                pull_failed[plan.account] = true
                                logger.warn(LOG_TAG, "Read-state verification failed", plan.account, call_ok and count or ok)
                                return nil
                            end
                            updated = updated + count
                            local latest, err = OfflineStore.loadPending()
                            if err then queue_failed = true return nil end
                            local kept = {}
                            for _, item in ipairs(latest) do
                                if item.account == plan.account then kept[item.key] = true end
                            end
                            local ready = {}
                            for _, item in ipairs(batch) do
                                if kept[item.key] then table.insert(ready, item)
                                else resolved[item] = true end
                            end
                            return ready
                        end
                    end
                    sendAccount(plan.client, items, sent, prepare)
                end
                for _, item in ipairs(items) do
                    if sent[item] then
                        sent_count = sent_count + 1
                    elseif not resolved[item] then
                        failed = failed + 1
                    end
                end
            end
        end
        local sent_items = {}
        for item in pairs(sent) do table.insert(sent_items, item) end
        if #sent_items > 0 then
            local current_queue, queue_err = OfflineStore.loadPending()
            if queue_err or not OfflineStore.savePending(OfflineStore.removeSent(current_queue, sent_items)) then
                queue_failed = true
                logger.warn(LOG_TAG, "Cannot save pending read states")
                failed = failed + sent_count
                sent_count = 0
            end
        end
        running = false
        UIManager:close(progress)

        local text = T(_("%1 read states synced."), sent_count)
        if updated > 0 then
            text = text .. "\n" .. T(_("%1 offline read states updated from the server."), updated)
        end
        if failed > 0 then
            text = text .. "\n" .. T(_("%1 could not be synced; they will be tried again next time."), failed)
        end
        if queue_failed then
            text = text .. "\n" .. _("Could not load or save pending read states.")
        end
        if next(pull_failed) then
            text = text .. "\n" .. _("Could not fetch Miniflux read states; they will be tried again next time.")
        end
        if not opts.quiet or sent_count > 0 or updated > 0 or failed > 0 or queue_failed or next(pull_failed) then
            UIManager:show(InfoMessage:new{ text = text, timeout = (failed > 0 or queue_failed or next(pull_failed)) and 4 or 2 })
        end
        done({ sent = sent_count, failed = failed, updated = updated, pull_failed = pull_failed, queue_failed = queue_failed })
    end

    local function start()
        if opts.confirm and total_requests > CONFIRM_REQUESTS then
            -- Counts as running while the question is up, so another
            -- trigger (say, NetworkConnected) does not ask a second time.
            running = true
            UIManager:show(ConfirmBox:new{
                text = T(_("Send %1 read states from offline reading to the server now?\nThis takes about %2 requests."),
                    total_items, total_requests),
                ok_text = _("Sync"),
                cancel_text = _("Later"),
                ok_callback = go,
                cancel_callback = function()
                    running = false
                    if opts.download then
                        opts.push = false
                        go()
                    else
                        done()
                    end
                end,
            })
        else
            go()
        end
    end
    if opts.download then
        start() -- the download runner is already online
    else
        NetworkMgr:runWhenOnline(start)
    end
end

-- The automatic run: nothing at all in manual mode or with an empty queue.
function OfflineSync.autoSync(builder, opts)
    opts = opts or {}
    if not OfflineSync.isAuto() or OfflineSync.pendingCount(opts.account) == 0 then
        if opts.on_done then
            opts.on_done({ sent = 0, failed = 0 })
        end
        return
    end
    OfflineSync.run(builder, {
        account = opts.account,
        confirm = true,
        quiet = true,
        on_done = opts.on_done,
    })
end

-- Downloading always pulls cached Miniflux states; manual mode still only
-- uploads local edits when the user explicitly asks.
function OfflineSync.syncForDownload(builder, selection, on_done)
    OfflineSync.run(builder, {
        download = true,
        selection = selection,
        pull = true,
        push = OfflineSync.isAuto(),
        confirm = OfflineSync.isAuto(),
        quiet = true,
        on_done = on_done,
    })
end

-- True when opening this account should wait for its read states first.
function OfflineSync.shouldSyncBeforeOpen(account_name)
    return OfflineSync.isAuto() and OfflineSync.pendingCount(account_name) > 0
end

return OfflineSync

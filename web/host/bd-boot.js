// bd-boot.js — Thin, zero-logic browser syscall glue for Bleed (/editor.wasm).
// All state, URL parsing, rendering, text, images, storage, sync, and RPC live in Blood.
import { mountWasm } from "./blood-dom.js";
import { applyCanvas2d } from "./blood-canvas2d.js";
import { createImgHost } from "./bd-img.js";
import { createTextShim } from "./bd-text-shim.js";
import { createNetShim } from "./bd-net-shim.js";
import { createStorageShim } from "./bd-storage-shim.js";
import { createExplode } from "./bd-explode.js";

const HOST_FONTS_READY = 12, HOST_EXT = 21, HOST_EXT_BIN = 22, CMD_EXT = 28, CMD_EXT_BIN = 29;
const te = new TextEncoder(), td = new TextDecoder("utf-8");
const ROTATE_CUR = "url(\"data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='24' height='24' viewBox='0 0 24 24'%3E%3Cpath d='M6.5 14.5a6.5 6.5 0 0 1 6.5-6.5h2.5M13.5 5l3.5 3-3.5 3M3.5 12.5l3 3.5 3-3.5' fill='none' stroke='%23fff' stroke-width='3' stroke-linecap='round' stroke-linejoin='round'/%3E%3Cpath d='M6.5 14.5a6.5 6.5 0 0 1 6.5-6.5h2.5M13.5 5l3.5 3-3.5 3M3.5 12.5l3 3.5 3-3.5' fill='none' stroke='%23111' stroke-width='1.5' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E\") 12 12, alias";
const CURSORS = [
  "default", "crosshair", "grab", "grabbing", "move", "text", "pointer", "nwse-resize", "nesw-resize",
  "ew-resize", "ns-resize", "none", "copy", "zoom-in", "zoom-out", "not-allowed", "cell", ROTATE_CUR,
];
const modsOf = (e) => (e?.shiftKey ? 1 : 0) | (e?.ctrlKey ? 2 : 0) | (e?.altKey ? 4 : 0) | (e?.metaKey ? 8 : 0);
const ptypeOf = (t) => (t === "pen" ? 1 : t === "touch" ? 2 : 0);
const isEditable = (el) => !!(el && (/^(INPUT|TEXTAREA|SELECT)$/.test(el.tagName) || el.isContentEditable));
const waitRafs = (n = 1) => new Promise((ok) => { const s = () => (--n <= 0 ? ok() : requestAnimationFrame(s)); requestAnimationFrame(s); });
const noop = () => {};

function packTag(tag, headLen, fill, tail) {
  const tl = tail ? tail.byteLength : 0, out = new Uint8Array(1 + headLen + tl);
  out[0] = tag;
  if (fill) fill(new DataView(out.buffer), out);
  if (tl) out.set(tail, 1 + headLen);
  return out;
}
const packId = (tag, id, u8) => packTag(tag, 4, (dv) => dv.setUint32(1, id >>> 0, true), u8);

function showFatal(root, title, detail) {
  root.textContent = "";
  const mk = (tag, css, txt) => { const el = document.createElement(tag); el.style.cssText = css; if (txt) el.textContent = txt; return el; };
  const card = mk("div", "max-width:440px;margin:18vh auto;padding:24px;border-radius:12px;background:#1c1c1e;color:#f5f5f7;border:1px solid #333;font:14px/1.5 system-ui,sans-serif");
  card.setAttribute("role", "alert");
  card.append(mk("h1", "margin:0 0 8px;font-size:16px;font-weight:600", title), mk("p", "margin:0;color:#a1a1aa;word-break:break-word", String(detail || "Unknown startup error")));
  root.appendChild(card);
}

export async function bootEditor(root = document.getElementById("app"), opts = {}) {
  if (!root) return null;
  const doc = root.ownerDocument || document, win = doc.defaultView || window;
  const wasmUrl = opts.wasmUrl || root.dataset.wasm || "/editor.wasm";
  const wantGl2 = new URLSearchParams(location.search).get("backend") === "webgl2";
  const gpuModP = !wantGl2 && navigator.gpu ? import("./bd-rhi-webgpu.js").then((m) => ({ m, pre: m.probeWebGpu() })).catch(() => null) : null;
  const destroyPre = () => { gpuModP?.then((g) => g?.pre?.then?.((p) => { try { p?.device?.destroy(); } catch {} }).catch(noop)); };
  const fontP = doc.fonts?.load ? Promise.race([doc.fonts.load('400 12px "Inter"').catch(noop), new Promise((r) => setTimeout(r, 150))]) : Promise.resolve();
  const memoryRef = { memory: null }, randBuf = new Uint8Array(8), randDv = new DataView(randBuf.buffer);
  const pendingIn = [], pendingQa = new Map(), pendingRpc = new Map(), exportMeta = new Map(), cleanups = [];
  let app = null, rhi = null, destroyed = false, inWasm = false, isReady = false, resolveReady;
  let canvasEl = null, overlayEl = null, stageEl = null, rxEl = null, ryEl = null, ro = null;
  let needStageSync = false, stageSyncQueued = false, stageRaf = 0;
  const stageTransitions = new Set();
  let rafId = 0, rafChained = false, schedAt = 0, settleTimer = 0, forceNext = false, lastTs = 0, frameCount = 0, lastFrameMs = 0, lastCur = -1, wantCoalesce = false;
  let lastSizeKey = "", tickId = 0, dragCleanup = null, dropDepth = 0, reqSeq = 1, lastDownX = null, lastDownY = null, fontsP = null, fontsTimer = 0;
  const readyPromise = new Promise((ok) => { resolveReady = ok; });
  const u8At = (p, l) => new Uint8Array(memoryRef.memory.buffer, p >>> 0, Number(l));
  const strAt = (p, l) => (Number(l) ? td.decode(u8At(p, l)) : "");
  const on = (el, ev, fn, o) => { el.addEventListener(ev, fn, o); cleanups.push(() => el.removeEventListener(ev, fn, o)); };
  const withWasm = (fn) => { inWasm = true; try { return fn(); } finally { inWasm = false; } };

  function flushIn() {
    while (!destroyed && app && !inWasm && pendingIn.length) {
      const [kind, payload] = pendingIn.shift();
      withWasm(() => app.notify(kind, 0, payload));
    }
  }
  const enqueue = (kind, payload) => { if (!destroyed) { pendingIn.push([kind, payload]); if (app && !inWasm) flushIn(); } };
  const sendExt = (obj) => enqueue(HOST_EXT, JSON.stringify(obj)), sendBin = (u8) => enqueue(HOST_EXT_BIN, u8);

  // Tabs of one paired browser share its policy and its end. Only the public pairing ID is sent.
  const pairBc = typeof BroadcastChannel === "function" ? new BroadcastChannel("bleed-browser-pair") : null;
  if (pairBc) pairBc.onmessage = (e) => { const d = e?.data; if (d && typeof d === "object" && typeof d.kind === "string") sendExt({ op: "pair.sync", kind: d.kind, bid: String(d.bid || ""), value: Boolean(d.value) }); };

  function callOutStr(invoke, flush) {
    const ex = app.ex;
    let cap = 4096, ptr = ex.blood_alloc(cap, 16) >>> 0;
    try {
      let need = invoke(ptr, cap) >>> 0;
      if (need > cap) {
        ex.blood_free(ptr, cap); cap = need; ptr = ex.blood_alloc(cap, 16) >>> 0;
        need = (flush || invoke)(ptr, cap) >>> 0;
      }
      return td.decode(new Uint8Array(ex.memory.buffer, ptr, need));
    } finally { ex.blood_free(ptr, cap); }
  }

  function syncChrome() {
    if (destroyed || !app || inWasm) return;
    const frame = withWasm(() => app.callOut((p, c) => app.ex.bd_sync_chrome(app.handle, p, c)));
    if (frame?.byteLength) app.applyFrame(frame);
    flushIn();
  }

  function handleRet(bits, ev, allowZeroCur = false) {
    if (allowZeroCur) wantCoalesce = !!(bits & 16);
    if (!bits && !allowZeroCur) return;
    if ((bits & 4) && ev?.preventDefault) ev.preventDefault();
    const cid = (bits >>> 16) & 0xff;
    if (canvasEl && cid < CURSORS.length && (allowZeroCur || cid > 0) && cid !== lastCur) {
      lastCur = cid; canvasEl.style.cursor = CURSORS[cid];
    }
    if (bits & 2) syncChrome();
    if (bits & 9) scheduleFrame(false);
    if (bits & 32) {
      if (settleTimer) win.clearTimeout(settleTimer);
      settleTimer = win.setTimeout(() => { settleTimer = 0; lastTs = 0; scheduleFrame(false); }, 140);
    }
  }

  function scheduleFrame(force = false) {
    if (destroyed) return;
    if (force) forceNext = true;
    if (!rafId) {
      schedAt = performance.now();
      rafId = win.requestAnimationFrame((ts) => {
        rafId = 0;
        const now = performance.now();
        let dt = 16.67;
        if (rafChained && lastTs) {
          const raw = ts - lastTs;
          dt = raw >= 0 && raw < 1000 ? Math.min(100, raw) : 16.67;
        } else if (schedAt) {
          // Measure rAF/GPU-backpressure wait since scheduling, not idle gaps between discrete wheel ticks.
          const wait = now - schedAt;
          dt = wait >= 0 && wait < 1000 ? Math.min(100, Math.max(1, wait)) : 16.67;
        }
        const f = forceNext;
        lastTs = ts; schedAt = 0; forceNext = false; rafChained = false;
        runFrame(f, dt);
        rafChained = !!rafId;
      });
    }
  }

  function runFrame(force, dtMs) {
    if (destroyed || !app || inWasm) return 0;
    if (needStageSync) syncResize(true);
    if (settleTimer) { win.clearTimeout(settleTimer); settleTimer = 0; }
    const flags = typeof force === "number" ? (force >>> 0) : (force ? 1 : 0);
    const t0 = performance.now();
    const bits = withWasm(() => app.ex.bd_frame(app.handle, Date.now(), dtMs, flags) >>> 0);
    lastFrameMs = performance.now() - t0; frameCount++;
    wantCoalesce = !!(bits & 16); handleRet(bits); flushIn();
    return bits;
  }

  function syncResize(force = false) {
    if (destroyed || !app || inWasm) return;
    if (force) needStageSync = false;
    const ww = win.innerWidth || 1, wh = win.innerHeight || 1, dpr = win.devicePixelRatio || 1;
    const r = stageEl?.getBoundingClientRect?.() || { left: 0, top: 0, width: ww, height: wh };
    const key = `${ww},${wh},${r.left},${r.top},${r.width},${r.height},${dpr}`;
    if (!force && key === lastSizeKey) return;
    lastSizeKey = key;
    handleRet(withWasm(() => app.ex.bd_resize(app.handle, ww, wh, r.left, r.top, r.width, r.height, dpr) >>> 0));
  }

  function afterApply() {
    refreshRefs();
    // notify() can apply a complete patch inside withWasm. Coalesce its layout reads
    // until the host can call bd_resize again, retaining any explicit stage.sync.
    if (!inWasm) syncResize(needStageSync);
    else if (!stageSyncQueued) {
      stageSyncQueued = true;
      queueMicrotask(() => { stageSyncQueued = false; syncResize(needStageSync); });
    }
  }

  // ResizeObserver misses changes of origin when both stage edges move together.
  const transitionEvents = ["transitionrun", "transitionend", "transitioncancel"];
  function trackStage() {
    stageRaf = 0;
    syncResize(false);
    if (stageTransitions.size && !stageRaf) stageRaf = win.requestAnimationFrame(trackStage);
  }
  function onStageTransition(e) {
    if (e.target !== stageEl || !/^(left|right|inset(?:-.+)?)$/.test(e.propertyName)) return;
    if (e.type === "transitionrun") {
      stageTransitions.add(e.propertyName);
      if (!stageRaf) stageRaf = win.requestAnimationFrame(trackStage);
    } else {
      stageTransitions.delete(e.propertyName);
      if (stageTransitions.size) return;
      if (stageRaf) win.cancelAnimationFrame(stageRaf);
      stageRaf = 0;
      syncResize(true);
    }
  }
  function unbindStage(el) {
    for (const ev of transitionEvents) el?.removeEventListener(ev, onStageTransition);
    if (stageRaf) win.cancelAnimationFrame(stageRaf);
    stageRaf = 0;
    stageTransitions.clear();
  }
  cleanups.push(() => unbindStage(stageEl));

  function refreshRefs() {
    const prevRx = rxEl, prevRy = ryEl, prevStage = stageEl;
    if (!canvasEl?.isConnected) canvasEl = root.querySelector("canvas.bd-canvas");
    if (!overlayEl?.isConnected) overlayEl = root.querySelector("canvas.bd-overlay-canvas");
    if (!stageEl?.isConnected) stageEl = root.querySelector(".bd-stage");
    if (!rxEl?.isConnected || !ryEl?.isConnected) {
      const hasR = !!root.querySelector(".bd-ruler");
      if (!rxEl?.isConnected) rxEl = hasR ? root.querySelector('.bd-ruler[data-axis="x"] > canvas') : null;
      if (!ryEl?.isConnected) ryEl = hasR ? root.querySelector('.bd-ruler[data-axis="y"] > canvas') : null;
    }
    if (stageEl !== prevStage) {
      unbindStage(prevStage);
      for (const ev of transitionEvents) stageEl?.addEventListener(ev, onStageTransition);
      if (prevStage) ro?.unobserve(prevStage);
      if (stageEl) ro?.observe(stageEl);
    }
    if ((rxEl && rxEl !== prevRx) || (ryEl && ryEl !== prevRy)) scheduleFrame(true);
  }

  const sendRgba = (reqId, w, h, u8) => sendBin(packTag(8, 12, (dv) => {
    dv.setUint32(1, reqId >>> 0, true); dv.setUint32(5, w >>> 0, true); dv.setUint32(9, h >>> 0, true);
  }, u8));

  async function sendFiles(files, sx = 0, sy = 0) {
    for (const f of files || []) {
      if (!f) continue;
      const nb = te.encode(f.name || "file"), mb = te.encode(f.type || ""), bytes = new Uint8Array(await f.arrayBuffer());
      sendBin(packTag(9, 12 + nb.length + mb.length, (dv, out) => {
        dv.setFloat32(1, sx, true); dv.setFloat32(5, sy, true);
        dv.setUint16(9, nb.length, true); dv.setUint16(11, mb.length, true);
        out.set(nb, 13); out.set(mb, 13 + nb.length);
      }, bytes));
    }
  }

  const loadWasmData = (url, fn) => fetch(url).then((r) => (r.ok ? r.arrayBuffer() : null)).then(async (ab) => {
    if (!ab || destroyed || !app || typeof fn !== "function") return;
    await new Promise((r) => setTimeout(r, 0));
    if (destroyed || !app) return;
    const len = app.writeIn(new Uint8Array(ab));
    handleRet(withWasm(() => fn(app.handle, app.inPtr, len) >>> 0));
  }).catch(noop);
  const ML_MODELS = ["auto", "fast", "hd", "ultra"];
  let mlP = null, mlInst = null;
  const getMl = () => (mlP ||= import("/js/bd-ml.js").then((m) => (mlInst = m.createBdMl({
    getDevice: () => rhi?.device || null,
    onProgress: (p) => sendExt({ op: "ml.progress", model: p.model || "", phase: p.phase || "", pct: Math.round(p.pct || 0), loaded: p.loaded || 0, total: p.total || 0 }),
  }))).catch(() => { mlP = null; return null; }));
  const readMlStatus = async () => {
    if (mlInst) {
      const s = await mlInst.status().catch(() => null);
      if (s) return { supported: !!s.supported, cachedFast: !!s.cached?.fast, cachedHd: !!s.cached?.hd, loadedFast: !!s.loaded?.fast, loadedHd: !!s.loaded?.hd };
    }
    let cachedFast = false, cachedHd = false;
    try {
      if (typeof caches !== "undefined" && caches?.open) {
        const ks = await (await caches.open("bleed-ml-v1")).keys();
        for (const k of ks) { if (k.url.includes("u2netp")) cachedFast = true; if (k.url.includes("birefnet")) cachedHd = true; }
      }
    } catch {}
    return { supported: !!(rhi?.device || navigator.gpu), cachedFast, cachedHd, loadedFast: false, loadedHd: false };
  };
  let fontsDone = false;
  const pendingFontOps = new Set();
  const trackFontOp = (p) => { const t = Promise.resolve(p).catch(noop).finally(() => pendingFontOps.delete(t)); pendingFontOps.add(t); return t; };
  const waitPendingFonts = async (budgetMs = 2500) => {
    const end = Date.now() + budgetMs;
    while (pendingFontOps.size > 0 && Date.now() < end) {
      const rem = Math.max(0, end - Date.now());
      await Promise.race([Promise.all([...pendingFontOps]), new Promise((ok) => setTimeout(ok, rem))]);
      // Allow a fetched font.css message to dispatch follow-up font.face commands before checking again.
      if (pendingFontOps.size === 0 && Date.now() + 20 < end) await new Promise((ok) => setTimeout(ok, 16));
    }
    const rem = Math.max(0, end - Date.now());
    if (rem > 0 && doc.fonts?.ready) await Promise.race([doc.fonts.ready, new Promise((ok) => setTimeout(ok, rem))]);
  };
  const ensureFonts = () => {
    if (!app || destroyed) return Promise.resolve();
    if (!fontsP) { if (fontsTimer) { win.clearTimeout(fontsTimer); fontsTimer = 0; } fontsP = loadWasmData("/data/fonts-catalog.json", app.ex.bd_load_fonts_catalog).then(() => loadWasmData("/data/fonts-vibe.bin", app?.ex?.bd_load_fonts_vibe)).finally(() => { fontsDone = true; }); }
    return fontsP;
  };

  async function runAgentEnv(env) {
    if (destroyed || !app) return { ok: false, error: { code: "unavailable", message: "Editor closed" } };
    const b = env?.body, cmd = String(b?.cmd || ""), tool = String(b?.params?.name || ""), sub = String(b?.params?.arguments?.cmd || "");
    if (cmd.startsWith("fonts.") || sub.startsWith("fonts.") || /font/i.test(tool)) {
      await ensureFonts();
      if (destroyed || !app) return { ok: false, error: { code: "unavailable", message: "Editor closed" } };
    }
    if (cmd.startsWith("render.") || sub.startsWith("render.") || tool.startsWith("render_")) {
      await waitPendingFonts(6000);
      if (destroyed || !app) return { ok: false, error: { code: "unavailable", message: "Editor closed" } };
    }
    const len = app.writeIn(JSON.stringify(env));
    const raw = withWasm(() => callOutStr(
      (p, c) => app.ex.bd_agent_rpc(app.handle, app.inPtr, len, p, c),
      (p, c) => app.ex.bd_rpc_flush(app.handle, p, c),
    ));
    syncChrome();
    const res = JSON.parse(raw || "{}");
    return typeof res?.__bd_pending_req === "number" ? new Promise((ok) => pendingRpc.set(res.__bd_pending_req, ok)) : res;
  }

  const storage = createStorageShim({ onDirChanged: (id) => sendExt({ op: "dir.changed", id }) });
  const peerP = storage.getPeerSlot();
  const img = createImgHost({
    onHeader: (hash, hdr, mime) => {
      const hb = te.encode(hash), mb = te.encode(mime || "");
      sendBin(packTag(7, 4 + hb.length + mb.length, (dv, out) => {
        dv.setUint16(1, hb.length, true); dv.setUint16(3, mb.length, true); out.set(hb, 5); out.set(mb, 5 + hb.length);
      }, hdr));
    },
    onDecoded: (reqId, bmpId, w, h) => {
      if (destroyed || !app) { if (bmpId) img.freeBitmap(bmpId); return; }
      const go = () => { if (!destroyed && app) handleRet(withWasm(() => app.ex.bd_img_decoded(app.handle, reqId >>> 0, bmpId >>> 0, w >>> 0, h >>> 0) >>> 0)); };
      if (inWasm) queueMicrotask(go); else go();
    },
    onRgba: (reqId, _h, w, h, u8) => sendRgba(reqId, w, h, u8), onMissing: (hash) => sendExt({ op: "img.missing", hash }),
  });
  const text = createTextShim({
    hostEl: doc.body,
    onFontLoaded: (family, weight, style, ok) => sendExt({ op: "font.loaded", family, weight, style, ok }),
    onFontOp: trackFontOp,
    onTextEdit: (msg) => sendExt(msg),
  });
  const net = createNetShim({
    onBcMsg: (u8) => sendBin(packTag(1, 0, null, u8)),
    onWsOpen: (id) => sendExt({ op: "ws.open", id }),
    onWsMsg: (id, d) => (typeof d !== "string" ? sendBin(packId(2, id, d)) : (!fontsDone && (d.includes("fonts.") || d.includes("fonts_") || d.includes("font_")) ? void ensureFonts().then(() => sendExt({ op: "ws.msg", id, text: d })) : sendExt({ op: "ws.msg", id, text: d }))),
    onWsClose: (id, code, reason) => sendExt({ op: "ws.close", id, code, reason }),
    onRtcOpen: (id) => sendExt({ op: "rtc.open", id }), onRtcClose: (id) => sendExt({ op: "rtc.close", id }),
    onRtcMsg: (id, u8) => sendBin(packId(3, id, u8)),
    onRtcCursor: (id, u8) => sendBin(packId(12, id, u8)),
    onLocalAgentRpc: (token, body) => runAgentEnv({ __bd_kind: body?.jsonrpc ? "mcp" : "rpc", __bd_local_qa: false, __bd_token: String(token || ""), body }),
  });

  const explode = createExplode({ doc, win, getStage: () => stageEl, send: sendExt, focusCanvas: () => focusCanvasPtr() });

  function startDrag(cursor, sx, sy) {
    dragCleanup?.();
    let lx = typeof sx === "number" ? sx : lastDownX, ly = typeof sy === "number" ? sy : lastDownY;
    if (cursor && doc.body) doc.body.style.cursor = cursor;
    const emit = (op, e) => { const dx = lx === null ? 0 : e.clientX - lx, dy = ly === null ? 0 : e.clientY - ly; lx = e.clientX; ly = e.clientY; sendExt({ op, x: lx, y: ly, dx, dy, mods: modsOf(e) }); };
    const mv = (e) => emit("drag.move", e), up = (e) => { emit("drag.end", e); dragCleanup?.(); };
    for (const [ev, fn] of [["pointermove", mv], ["pointerup", up], ["pointercancel", up]]) win.addEventListener(ev, fn, true);
    dragCleanup = () => {
      dragCleanup = null; if (doc.body) doc.body.style.cursor = "";
      for (const [ev, fn] of [["pointermove", mv], ["pointerup", up], ["pointercancel", up]]) win.removeEventListener(ev, fn, true);
    };
  }

  function onExtBin(raw) {
    if (!raw.byteLength) return;
    const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength), tag = raw[0];
    const rd = (o, n) => td.decode(raw.subarray(o, o + n));
    if (tag === 1) return net.bcSend(raw.subarray(1));
    if (tag === 2 || tag === 3) return (tag === 2 ? net.wsSendBin : net.rtcSend)(dv.getUint32(1, true), raw.subarray(5));
    if (tag === 4) { const k = dv.getUint32(1, true); return void net.aesImport(k, raw.subarray(5)).then(() => sendExt({ op: "aes.ready", keyId: k })).catch(noop); }
    if (tag === 5 || tag === 6) {
      const rid = dv.getUint32(1, true), kid = dv.getUint32(5, true), al = dv.getUint32(9, true);
      const fn = tag === 5 ? net.aesEncrypt : net.aesDecrypt;
      return void fn(kid, raw.subarray(13, 25), raw.subarray(25, 25 + al), raw.subarray(25 + al)).then((o) => sendBin(packId(tag - 1, rid, o))).catch(() => sendExt({ op: "aes.err", reqId: rid }));
    }
    if (tag === 7) { const pl = dv.getUint16(1, true); return void storage.write(rd(3, pl), raw.subarray(3 + pl).slice()).catch(noop); }
    if (tag === 8 || tag === 10) {
      const al = dv.getUint16(1, true), bl = dv.getUint16(3, true), a = rd(5, al), b = rd(5 + al, bl), bytes = raw.subarray(5 + al + bl).slice();
      return tag === 8 ? img.putBlob(a, new Blob([bytes], { type: b })) : storage.download(a, bytes, b);
    }
    if (tag === 9) { const fl = dv.getUint16(1, true); return void trackFontOp(text.loadFontFace(rd(3, fl), raw.subarray(3 + fl).slice().buffer, "100 900", "normal")); }
    if (tag === 11) {
      let p = 1;
      const rs = () => { const n = dv.getUint16(p, true), s = rd(p + 2, n); p += 2 + n; return s; };
      const pid = rs(), wc = dv.getUint32(p, true), writes = [], deletes = []; p += 4;
      for (let i = 0; i < wc; i++) { const path = rs(); p++; const dl = dv.getUint32(p, true); p += 4; writes.push({ path, is_bin: true, bytes: raw.subarray(p, p + dl).slice() }); p += dl; }
      const dc = dv.getUint32(p, true); p += 4;
      for (let i = 0; i < dc; i++) deletes.push(rs());
      storage.dirWrite(pid, writes, deletes).catch(noop);
    }
    if (tag === 12) return net.rtcSendCursor(dv.getUint32(1, true), raw.subarray(5));
    if (tag === 13) {
      const ul = dv.getUint16(1, true), cl = dv.getUint16(3, true), hl = dv.getUint16(5, true), o = 7 + ul + cl;
      const url = rd(7, ul), cap = rd(7 + ul, cl), hash = rd(o, hl), body = raw.subarray(o + hl).slice();
      return void fetch(url, { method: "PUT", headers: { Authorization: "Bearer " + cap, "Content-Type": "application/octet-stream" }, body })
        .then((r) => sendExt({ op: "blob.status", action: "put", hash, status: r.status, ok: r.ok }))
        .catch(() => sendExt({ op: "blob.status", action: "put", hash, status: 0, ok: false }));
    }
    if (tag === 14) {
      const rid = dv.getUint32(1, true), w = Math.max(1, dv.getUint32(5, true)), h = Math.max(1, dv.getUint32(9, true)), bwc2 = raw.subarray(13).slice();
      return void waitPendingFonts(2500).then(async () => {
        const oc = new OffscreenCanvas(w, h); applyCanvas2d(oc, bwc2);
        await rhiOpts.onExport(rid, await oc.convertToBlob({ type: "image/png" }), oc.width, oc.height, "image/png");
      }).catch(() => sendExt({ op: "export.done", reqId: rid, ok: false }));
    }
    if (tag === 15) {
      if (raw.byteLength < 14) return;
      const rid = dv.getUint32(1, true), mc = raw[5], w = dv.getUint32(6, true), h = dv.getUint32(10, true), rgba = raw.subarray(14).slice();
      const model = ML_MODELS[mc] || "auto", fail = () => sendBin(packTag(15, 14, (d) => d.setUint32(1, rid, true)));
      if (!w || !h || rgba.byteLength < w * h * 4) return fail();
      return void (async () => {
        const ml = await getMl();
        if (!ml || destroyed) return fail();
        const run = (m) => ml.segment({ model: m, rgba, w, h, box: null }).catch(() => null);
        let r = await run(model);
        if ((!r?.ok || !r.mask) && model !== "fast") r = await run("fast");
        if (!r?.ok || !r.mask || r.maskW > 65535 || r.maskH > 65535 || r.mask.byteLength !== r.maskW * r.maskH) return fail();
        const uc = Math.max(1, ML_MODELS.indexOf(r.model));
        sendBin(packTag(15, 14, (d) => { d.setUint32(1, rid, true); d.setUint8(5, 1); d.setUint8(6, uc); d.setUint16(7, r.maskW, true); d.setUint16(9, r.maskH, true); d.setUint32(11, Math.max(0, Math.round(r.ms || 0)) >>> 0, true); }, r.mask));
      })().catch(fail);
    }
  }

  const extOps = {
    frame: (m) => scheduleFrame(!!m.force),
    theme: (m) => { const t = m.dark ? "dark" : "light"; doc.documentElement.dataset.theme = t; try { localStorage.setItem("bd-theme", t); } catch {} },
    "hash.set": (m) => { try { history.replaceState(null, "", location.pathname + location.search + (m.hash || "")); } catch {} },
    "url.set_doc": (m) => { try { if (!m.id) return; const u = new URL(location.href); u.pathname = "/app"; u.searchParams.delete("sample"); u.searchParams.delete("new"); u.searchParams.delete("view"); u.searchParams.set("doc", String(m.id)); const next = u.pathname + u.search + u.hash; if (next !== location.pathname + location.search + location.hash) history.replaceState(null, "", next); } catch {} },
    "url.open": (m) => {
      try {
        const raw = typeof m.url === "string" ? m.url.trim() : "";
        const cleaned = raw.replace(/[\x00-\x20\x7f]/g, "").toLowerCase();
        if (!cleaned || cleaned.includes("&#")) return;
        let safe = false;
        if (cleaned.startsWith("#") || cleaned.startsWith("?")) {
          safe = true;
        } else if (cleaned.startsWith("/")) {
          safe = !cleaned.startsWith("//") && !cleaned.startsWith("/\\");
        } else {
          const cut = cleaned.search(/[/?#]/);
          const head = cut === -1 ? cleaned : cleaned.slice(0, cut);
          if (!head.includes("&") && !head.includes("\\")) {
            const ci = head.indexOf(":");
            safe = ci === -1 || ["https", "http", "mailto", "tel"].includes(head.slice(0, ci));
          }
        }
        if (safe) win.open(raw, "_blank", "noopener,noreferrer");
      } catch {}
    },
    "bc.open": (m) => net.bcOpen(m.name), "bc.close": () => net.bcClose(),
    "ws.open": (m) => net.wsOpen(m.id, m.url), "ws.send_text": (m) => net.wsSendText(m.id, m.text),
    "ws.close": (m) => net.wsClose(m.id, m.code || 1000, m.reason || ""), "aes.drop": (m) => net.aesDrop(m.keyId),
    "rtc.offer": (m) => net.rtcCreateOffer(m.id, { stun: !!m.stun, room: !!m.room }).then((sdp) => sendExt({ op: "rtc.offer", id: m.id, sdp })).catch(noop),
    "rtc.accept_offer": (m) => net.rtcAcceptOffer(m.id, m.sdp, { stun: !!m.stun, room: !!m.room }).then((sdp) => sendExt({ op: "rtc.answer", id: m.id, sdp })).catch(noop),
    "rtc.accept_answer": (m) => net.rtcAcceptAnswer(m.id, m.sdp).catch(noop), "rtc.close": (m) => net.rtcClose(m.id),
    "sto.read": (m) => (async () => {
      let out = null;
      if (m.path) {
        const mem = m.hash ? img.getBlob(m.hash) : null;
        if (mem && mem.size > 0) out = new Uint8Array(await mem.arrayBuffer());
        if (!out?.byteLength) { const u8 = await storage.read(m.path).catch(() => null); if (u8?.byteLength) out = u8; }
      } else if (m.url) {
        const r = await fetch(m.url, { credentials: "omit" }).catch(() => null);
        if (r?.ok) out = new Uint8Array(await r.arrayBuffer());
      }
      sendBin(packTag(6, 5, (dv) => { dv.setUint32(1, m.reqId >>> 0, true); dv.setUint8(5, out ? 1 : 0); }, out));
    })().catch(() => sendBin(packTag(6, 5, (dv) => dv.setUint32(1, m.reqId >>> 0, true)))),
    "blob.get": (m) => fetch(m.url, { headers: { Authorization: "Bearer " + m.cap } }).then(async (r) => {
      if (!r.ok) return sendExt({ op: "blob.status", action: "get", hash: m.hash, status: r.status, ok: false, uploading: r.headers.get("X-Uploading") === "1" });
      const hb = te.encode(m.hash), u8 = new Uint8Array(await r.arrayBuffer());
      sendBin(packTag(13, 2 + hb.length, (dv, out) => { dv.setUint16(1, hb.length, true); out.set(hb, 3); }, u8));
    }).catch(() => sendExt({ op: "blob.status", action: "get", hash: m.hash, status: 0, ok: false })),
    "blob.head": (m) => fetch(m.url, { method: "HEAD", headers: { Authorization: "Bearer " + m.cap } })
      .then((r) => sendExt({ op: "blob.status", action: "head", hash: m.hash, status: r.status, ok: r.ok, size: Number(r.headers.get("Content-Length") || 0), uploading: r.headers.get("X-Uploading") === "1" }))
      .catch(() => sendExt({ op: "blob.status", action: "head", hash: m.hash, status: 0, ok: false })),
    "blob.claim": (m) => fetch(m.url, { method: "POST", headers: { Authorization: "Bearer " + m.cap } })
      .then(async (r) => { const j = await r.json().catch(() => null); sendExt({ op: "blob.status", action: "claim", hash: m.hash, status: r.status, ok: r.ok, state: j?.status || "" }); })
      .catch(() => sendExt({ op: "blob.status", action: "claim", hash: m.hash, status: 0, ok: false })),
    "pair.claim": (m) => fetch(m.url, { method: "POST", headers: { Authorization: "Bearer " + m.cap, "Content-Type": "application/json" }, body: JSON.stringify(m.body || {}) })
      .then((r) => sendExt({ op: "pair.claimed", pairId: m.pairId, ok: r.ok, status: r.status }))
      .catch(() => sendExt({ op: "pair.claimed", pairId: m.pairId, ok: false, status: 0 })),
    "pair.sync": (m) => { try { pairBc?.postMessage(m.msg); } catch {} },
    "browser.revoke": (m) => fetch(m.url, { method: "POST", headers: { Authorization: "Bearer " + m.owner, "Content-Type": "application/json" }, body: JSON.stringify({ token_sha256: m.tokenSha || "" }), signal: AbortSignal.timeout?.(10000) })
      .then((r) => sendExt({ op: "browser.revoked", bid: m.bid, ok: r.ok, status: r.status }))
      .catch(() => sendExt({ op: "browser.revoked", bid: m.bid, ok: false, status: 0 })),
    "feedback.send": (m) => fetch(m.url, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(m.body || {}), signal: AbortSignal.timeout?.(10000) })
      .then((r) => sendExt({ op: "feedback.sent", ok: r.ok, status: r.status }))
      .catch(() => sendExt({ op: "feedback.sent", ok: false, status: 0 })),
    "font.pick_match_img": () => storage.pickFiles("image/*", false).then(async (fs) => {
      if (!fs?.[0]) return;
      const bmp = await createImageBitmap(fs[0]), s = Math.min(1, 256 / Math.max(1, bmp.width, bmp.height));
      const w = Math.max(1, Math.round(bmp.width * s)), h = Math.max(1, Math.round(bmp.height * s));
      const cx = new OffscreenCanvas(w, h).getContext("2d", { willReadFrequently: true });
      cx.drawImage(bmp, 0, 0, w, h); bmp.close();
      sendBin(packTag(14, 8, (dv) => { dv.setUint32(1, w, true); dv.setUint32(5, h, true); }, new Uint8Array(cx.getImageData(0, 0, w, h).data.buffer)));
    }).catch(noop),
    "sto.remove": (m) => storage.remove(m.path).catch(noop),
    "dir.pick": (m) => { const reqId = (m.reqId || 0) >>> 0; storage.pickDir(m.id, reqId).then((r) => sendExt(r ? { op: "dir.picked", id: m.id, reqId, ...r } : { op: "dir.pick_cancel", reqId })).catch(() => sendExt({ op: "dir.pick_cancel", reqId })); },
    "dir.commit": (m) => { const reqId = (m.reqId || 0) >>> 0, replace = Boolean(m.replace); storage.commitDir(reqId, m.id, replace).then((r) => sendExt(r ? { op: "dir.committed", id: m.id, name: r.name, reqId, replace, stale: r.stale || [] } : { op: "dir.pick_cancel", reqId })).catch(() => sendExt({ op: "dir.pick_cancel", reqId })); },
    "dir.discard": (m) => storage.discardDir((m.reqId || 0) >>> 0),
    "dir.unlink": (m) => storage.unlinkDir(m.id).then(() => sendExt({ op: "dir.unlinked", id: m.id })).catch(noop),
    "dir.detach_all": () => storage.detachAllDirs(),
    "dir.read": (m) => {
      const reqId = (m.reqId || 0) >>> 0;
      storage.dirReadAll(m.id).then((fs) => {
        const pb = te.encode(m.id), parts = fs.map((f) => [te.encode(f.path), f.bytes]);
        const total = 10 + pb.length + parts.reduce((s, [p, b]) => s + 6 + p.length + b.length, 0);
        sendBin(packTag(11, total, (dv, out) => {
          let o = 1; dv.setUint32(o, reqId, true); o += 4;
          dv.setUint16(o, pb.length, true); out.set(pb, o + 2); o += 2 + pb.length; dv.setUint32(o, parts.length, true); o += 4;
          for (const [p, b] of parts) { dv.setUint16(o, p.length, true); out.set(p, o + 2); o += 2 + p.length; dv.setUint32(o, b.length, true); out.set(b, o + 4); o += 4 + b.length; }
        }));
      }).catch(() => sendExt({ op: "dir.read_err", reqId }));
    },
    "pick.files": (m) => storage.pickFiles(m.accept, m.multiple).then((fs) => sendFiles(fs)).catch(noop), "download.text": (m) => storage.download(m.name, m.text, m.mime),
    "clip.rich": (m) => {
      const items = {}, cp = navigator.clipboard, fb = () => cp?.writeText?.(m.text || m.svg || "").catch(noop);
      for (const [k, v] of [["text/plain", m.text], ["text/html", m.html], ["image/svg+xml", m.svg]]) if (v) items[k] = new Blob([v], { type: k });
      if (cp?.write && typeof ClipboardItem === "function" && Object.keys(items).length) cp.write([new ClipboardItem(items)]).catch(fb); else fb();
    },
    "img.ensure": (m) => void img.ensure(m.hash, m.url || ""), "img.decode": (m) => img.decode(m), "img.cancel": (m) => img.cancel(m.reqIds), "img.clear": () => img.clear(),
    "img.rgba": (m) => img.readRgba(m.reqId, m.hash, m.url || "", m.maxDim || 8192),
    "font.face": (m) => void trackFontOp(text.loadFontFace(m.family, m.url, m.weight, m.style, m.range || "").then((ok) => { if (m.reqKey) sendExt({ op: "font.loaded", family: m.family, weight: String(m.weight || "400"), style: String(m.style || "normal"), reqKey: String(m.reqKey), ok: !!ok }); })),
    "font.warm": (m) => { const key = String(m.key || ""), info = text.ensureFeatureFont(m.family, m.ot || "", "", true, m.va || ""), done = () => { if (key) sendExt({ op: "font.alias", key, loading: false }); }; if (info?.status === "loading" && info.promise) trackFontOp(info.promise).finally(done); else done(); },
    "font.fetch_css": (m) => void trackFontOp(text.fetchText(m.url).then((css) => sendExt({ op: "font.css", reqId: m.reqId, url: m.url, css }))),
    "font.local": () => text.queryLocalFonts().then((fs) => sendExt({ op: "font.local_list", families: [...new Set(fs.map((f) => f.family).filter(Boolean))] })),
    "fonts.ensure": () => void ensureFonts(),
    "ml.status": (m) => void readMlStatus().then((s) => sendExt({ op: "ml.status", reqId: (m.reqId || 0) >>> 0, ...s })).catch(() => sendExt({ op: "ml.status", reqId: (m.reqId || 0) >>> 0, supported: false, cachedFast: false, cachedHd: false, loadedFast: false, loadedHd: false })),
    "ml.preload": (m) => { const model = ML_MODELS.includes(m.model) && m.model !== "auto" ? m.model : "fast", reqId = (m.reqId || 0) >>> 0; void getMl().then(async (ml) => { const ok = ml ? !!(await ml.preload(model).catch(() => false)) : false; const s = await readMlStatus(); sendExt({ op: "ml.preload", reqId, model, ok, ...s }); }).catch(() => sendExt({ op: "ml.preload", reqId, model, ok: false })); },
    "text_edit.open": text.openTextEdit,
    "text_edit.sync": text.syncTextEdit,
    "text_edit.caret": text.moveTextCaret,
    "text_edit.wake": text.wakeTextEdit,
    "text_edit.close": (m) => { if (text.closeTextEdit(m)) focusCanvasPtr(); },
    "stage.sync": () => { needStageSync = true; if (!inWasm) afterApply(); },
    "drag.start": (m) => startDrag(m.cursor, m.x, m.y), "drag.stop": () => dragCleanup?.(),
    "eyedrop.open": () => typeof win.EyeDropper === "function" ? new win.EyeDropper().open().then((r) => sendExt({ op: "eyedrop.color", hex: r.sRGBHex })).catch(noop) : sendExt({ op: "eyedrop.fallback" }),
    "shader.validate": (m) => { const reqId = (m.reqId || 0) >>> 0; void Promise.resolve().then(() => (rhi?.validateShader ? rhi.validateShader(m.code) : { ok: true, skipped: true, msg: "" })).then((r) => sendExt({ op: "shader.validate", reqId, ok: !!r?.ok, msg: String(r?.msg || "") })).catch(() => sendExt({ op: "shader.validate", reqId, ok: true, msg: "" })); },
    "explode.open": (m) => explode.open(m), "explode.wait": (m) => explode.wait(m),
    "export.expect": (m) => exportMeta.set(m.reqId, m),
    "qa.reply": (m) => { const r = pendingQa.get(m.reqId); if (r) { clearTimeout(r.t); pendingQa.delete(m.reqId); r.ok(m); } },
    "rpc.reply": (m) => { const ok = pendingRpc.get(m.reqId); if (ok) { pendingRpc.delete(m.reqId); ok(m.body); } },
    timer: (m) => { if (m.on && !tickId) tickId = win.setInterval(() => sendExt({ op: "tick" }), 1000); else if (!m.on && tickId) { win.clearInterval(tickId); tickId = 0; } },
    ready: () => { isReady = true; doc.documentElement.dataset.ready = "true"; resolveReady(true); },
  };
  const onExtCmd = (kind, _reqId, payload) => {
    if (kind === CMD_EXT_BIN) onExtBin(payload);
    else if (kind === CMD_EXT) { const m = JSON.parse(td.decode(payload)); extOps[m.op]?.(m); }
  };

  const env = {
    bd_rhi_submit: (cp, cl, up, ul) => rhi?.submit(u8At(cp, cl), u8At(up, ul)),
    bd_rhi_upload_buf: (slot, dp, dl) => rhi?.uploadBuf(slot >>> 0, u8At(dp, dl)),
    bd_rhi_upload_tex: (id, fmt, x, y, w, h, dp, dl) => rhi?.uploadTex(id >>> 0, fmt >>> 0, x >>> 0, y >>> 0, w >>> 0, h >>> 0, u8At(dp, dl)),
    bd_c2d_present: (tid, bp, bl) => { const c = tid === 0 ? overlayEl : tid === 1 ? rxEl : ryEl; if (c && Number(bl) >= 16) applyCanvas2d(c, u8At(bp, bl)); },
    bd_measure_run: (fp, fl, tp, tl, ls, op, ol) => {
      if (Number(ol) < 12) return 0;
      const m = text.measureRun(strAt(fp, fl), strAt(tp, tl), ls), dv = new DataView(memoryRef.memory.buffer, op >>> 0, 12);
      dv.setFloat32(0, m.width, true); dv.setFloat32(4, m.ascent, true); dv.setFloat32(8, m.descent, true);
      return 12;
    },
    bd_now_ms: () => Date.now(),
    bd_rand_u64: () => { crypto.getRandomValues(randBuf); return randDv.getBigUint64(0, true); },
  };

  const rhiOpts = {
    bitmaps: img.bitmaps,
    onShaderError: (pipeId, msg) => { if (pipeId < 100) console.error(`Bleed shader ${pipeId}:`, msg); sendExt({ op: "shader.err", pipeId, msg: String(msg || "") }); },
    onPipelineReady: (pipeId) => sendExt({ op: "pipe.ready", pipeId }),
    onReadPixel: (reqId, r, g, b, a) => sendExt({ op: "pixel.read", reqId, r, g, b, a }),
    onLost: () => sendExt({ op: "gpu.lost" }), onRestored: () => sendExt({ op: "gpu.restored" }),
    onError: (err) => console.error("Bleed GPU:", err?.message || err),
    async onExport(reqId, blob, w, h, mime) {
      const meta = exportMeta.get(reqId) || { mode: "wasm" };
      exportMeta.delete(reqId);
      if (meta.mode === "download") { storage.download(meta.name || "export.png", blob, mime); return sendExt({ op: "export.done", reqId }); }
      if (meta.mode === "clip") { try { await navigator.clipboard?.write?.([new ClipboardItem({ [mime]: blob })]); } catch {} return sendExt({ op: "export.done", reqId }); }
      if (meta.mode === "explode") { void explode.plane(reqId, blob); return sendExt({ op: "export.done", reqId }); }
      if (meta.mode === "rgba") {
        try {
          const bmp = await createImageBitmap(blob, { premultiplyAlpha: "premultiply" });
          const rw = bmp.width, rh = bmp.height;
          const ctx = new OffscreenCanvas(rw, rh).getContext("2d", { willReadFrequently: true });
          ctx.drawImage(bmp, 0, 0); bmp.close();
          return sendRgba(reqId, rw, rh, new Uint8Array(ctx.getImageData(0, 0, rw, rh).data.buffer));
        } catch {
          return sendExt({ op: "export.done", reqId, ok: false });
        }
      }
      const mb = te.encode(mime || "image/png"), bytes = new Uint8Array(await blob.arrayBuffer());
      sendBin(packTag(10, 14 + mb.length, (dv, out) => {
        dv.setUint32(1, reqId >>> 0, true); dv.setUint32(5, w >>> 0, true); dv.setUint32(9, h >>> 0, true); dv.setUint16(13, mb.length, true); out.set(mb, 15);
      }, bytes));
    },
  };

  const origin = location.origin || "";
  const init = {
    search: location.search || "", hash: location.hash || "", peerHex: await peerP, origin,
    wsOrigin: origin.replace(/^http/, "ws"), winW: win.innerWidth, winH: win.innerHeight,
    dpr: win.devicePixelRatio || 1, theme: doc.documentElement.dataset.theme || "dark",
    reducedMotion: !!win.matchMedia?.("(prefers-reduced-motion: reduce)").matches,
    supportsFsaa: storage.supportsFsaa(), supportsEyeDropper: typeof win.EyeDropper === "function",
    supportsLocalFonts: typeof win.queryLocalFonts === "function",
  };
  on(root, "pointerdown", (e) => { lastDownX = e.clientX; lastDownY = e.clientY; if (e.target?.closest?.('[aria-label^="Font"]')) void ensureFonts(); }, true);
  try {
    app = await mountWasm(wasmUrl, root, {
      state: JSON.stringify(init), initialOutCap: 131072, imports: { env }, memoryRef, onExtCmd,
      onAfterApply: afterApply,
    });
  } catch (err) {
    destroyPre(); cleanups.forEach((fn) => fn()); text.destroy();
    console.error("Bleed WASM boot failed:", err);
    showFatal(root, "Bleed could not start", err?.message || err);
    return null;
  }
  refreshRefs();

  const want = wantGl2 ? "webgl2" : (root.querySelector(".bd-app")?.dataset.backend || "webgpu");
  if (want !== "webgl2" && navigator.gpu) {
    const gm = (await gpuModP) || await import("./bd-rhi-webgpu.js").then((m) => ({ m, pre: null })).catch(() => null);
    if (gm) rhi = await gm.m.createWebGpuRhi(canvasEl, { ...rhiOpts, preloaded: gm.pre }).catch(() => null);
    if (!rhi) destroyPre();
  } else destroyPre();
  if (!rhi) {
    const { createWebGl2Rhi } = await import("./bd-rhi-webgl2.js").catch(() => ({}));
    if (createWebGl2Rhi) {
      rhi = await createWebGl2Rhi(canvasEl, rhiOpts).catch(() => null);
      if (!rhi && want !== "webgl2" && canvasEl) {
        const c2 = canvasEl.cloneNode(false); canvasEl.replaceWith(c2); canvasEl = c2;
        rhi = await createWebGl2Rhi(canvasEl, rhiOpts).catch(() => null);
      }
    }
  }
  if (!rhi) { cleanups.forEach((fn) => fn()); text.destroy(); showFatal(root, "Graphics unavailable", "Bleed requires WebGPU or WebGL2 to render the canvas."); app.close(); return null; }

  const sendPtr = (kind, e) => {
    if (destroyed || !app || inWasm) return;
    const list = kind === 2 && e.buttons !== 0 && (wantCoalesce || e.pointerType === "pen") && e.getCoalescedEvents?.(), evs = list?.length ? list : [e];
    let flags = 0, cur = 0xff;
    withWasm(() => {
      for (const ev of evs) {
        const pr = ev.pointerType === "pen" ? ev.pressure : (ev.buttons ? 0.5 : 0);
        const r = app.ex.bd_pointer(app.handle, kind, ev.clientX, ev.clientY, pr, ev.button >>> 0, ev.buttons >>> 0, modsOf(ev), ev.pointerId >>> 0, ptypeOf(ev.pointerType)) >>> 0;
        flags |= r & 0xffff; cur = (r >>> 16) & 0xff;
      }
    });
    handleRet(flags | (cur << 16), e, true); flushIn();
  };
  function focusCanvasPtr() {
    if (!canvasEl || canvasEl.inert) return;
    canvasEl.dataset.ptrFocus = "1";
    canvasEl.focus({ preventScroll: true, focusVisible: false });
  }
  function keepTextFocus(e) {
    if (e.button !== 0 || !text.isTextEditOpen() || canvasEl.inert) return;
    e.preventDefault();
    text.focusTextEdit();
  }
  function canvasDown(e) {
    const editing = text.isTextEditOpen();
    if (!editing) focusCanvasPtr();
    // bd_pointer flushes open/close commands before returning, still in the gesture.
    sendPtr(1, e);
    if (text.isTextEditOpen()) keepTextFocus(e);
    else if (editing && doc.activeElement !== canvasEl) focusCanvasPtr();
  }
  on(canvasEl, "blur", () => { delete canvasEl.dataset.ptrFocus; });
  on(canvasEl, "mousedown", keepTextFocus);
  const rightDock = '.bd-dock[data-side="right"]';
  on(root, "mousedown", (e) => {
    if (!text.isTextEditOpen() || e.button !== 0 || isEditable(e.target)) return;
    const button = e.target?.closest?.("button");
    if (button?.closest(`${rightDock}, .bd-popover, .bd-hud`) &&
        !e.target.closest('input, textarea, select, [contenteditable], [aria-modal="true"], .bd-dialog, dialog')) e.preventDefault();
  }, true);
  const openOverlaySel = ':is([aria-modal="true"], .bd-popover, .bd-menu):not([data-state="closed"], [data-state="closed"] *)';
  const refocusTextAfterOverlay = () => win.setTimeout(() => {
    if (destroyed || !text.isTextEditOpen() || canvasEl?.inert) return;
    if (!root.querySelector(openOverlaySel)) text.focusTextEdit();
  }, 0);
  function returnFromInspector(e) {
    if (!text.isTextEditOpen() || e.isComposing || e.keyCode === 229 || (e.key !== "Enter" && e.key !== "Escape")) return;
    const field = e.target;
    if (!/^(INPUT|SELECT)$/.test(field?.tagName) || !field.closest(`${rightDock}, .bd-popover`) || field.closest('[aria-modal="true"], .bd-dialog, dialog')) return;
    // Prevent Enter's default action and defer refocus past the current key task so a
    // newline cannot leak into the hidden textarea and closing popovers settle first.
    if (e.key === "Enter" && field.tagName === "INPUT" && !field.closest("form")) e.preventDefault();
    refocusTextAfterOverlay();
  }
  on(root, "keydown", returnFromInspector);
  // The DOM host stops Escape on the root in capture after reverting a field.
  on(root, "keydown", (e) => { if (e.cancelBubble) returnFromInspector(e); }, true);
  // Also return focus to the active text edit when Escape dismisses a popover/menu from body (e.g. after reverting a dirty field).
  on(doc, "keydown", (e) => {
    if (e.key === "Escape" && !e.isComposing && e.keyCode !== 229 && text.isTextEditOpen() && root.querySelector(openOverlaySel)) {
      refocusTextAfterOverlay();
    }
  }, true);
  // Two-finger touch pan & pinch-zoom (routes through bd_wheel; cancels any 1-finger drag cleanly).
  const touches = new Map();
  let pinching = false, prevPinch = null, primaryTouch = null;
  const pinchState = () => {
    const [a, b] = touches.values();
    return { mx: (a.x + b.x) * 0.5, my: (a.y + b.y) * 0.5, dist: Math.hypot(b.x - a.x, b.y - a.y) };
  };
  const sendWheel = (x, y, dx, dy, mods, e) => {
    if (!destroyed && app && !inWasm) handleRet(withWasm(() => app.ex.bd_wheel(app.handle, x, y, dx, dy, 0, mods) >>> 0), e);
  };
  on(canvasEl, "pointerdown", (e) => {
    if (e.button !== 2) { try { canvasEl.setPointerCapture(e.pointerId); } catch {} }
    if (e.pointerType === "touch") {
      touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (touches.size >= 2) {
        if (!pinching && primaryTouch) sendPtr(4, primaryTouch);
        pinching = true; primaryTouch = null; prevPinch = pinchState();
        return;
      }
      if (pinching) return;
      primaryTouch = e;
    }
    canvasDown(e);
  });
  on(root, "pointerdown", (e) => {
    const rc = e.target?.closest?.('.bd-ruler[data-axis="x"] > canvas, .bd-ruler[data-axis="y"] > canvas');
    if (!rc || !canvasEl || e.button !== 0) return;
    e.preventDefault();
    let cap = false;
    try { canvasEl.setPointerCapture(e.pointerId); cap = true; } catch {}
    canvasDown(e);
    if (!cap) {
      const mv = (ev) => { if (ev.pointerId === e.pointerId) sendPtr(2, ev); };
      const up = (ev) => { if (ev.pointerId !== e.pointerId) return; win.removeEventListener("pointermove", mv); win.removeEventListener("pointerup", up); win.removeEventListener("pointercancel", up); sendPtr(ev.type === "pointercancel" ? 4 : 3, ev); };
      win.addEventListener("pointermove", mv); win.addEventListener("pointerup", up); win.addEventListener("pointercancel", up);
    }
  });
  const endTouch = (e, kind) => {
    if (e.pointerType !== "touch") { sendPtr(kind, e); return; }
    touches.delete(e.pointerId);
    if (pinching) {
      prevPinch = touches.size >= 2 ? pinchState() : null;
      if (touches.size === 0) pinching = false;
      return;
    }
    if (primaryTouch?.pointerId === e.pointerId) primaryTouch = null;
    sendPtr(kind, e);
  };
  on(canvasEl, "pointerup", (e) => { try { canvasEl.releasePointerCapture(e.pointerId); } catch {} endTouch(e, 3); });
  on(canvasEl, "pointercancel", (e) => endTouch(e, 4));
  on(canvasEl, "pointermove", (e) => {
    if (e.pointerType === "touch") {
      if (touches.has(e.pointerId)) touches.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pinching) {
        if (touches.size >= 2) {
          const cur = pinchState();
          if (prevPinch) {
            const dx = prevPinch.mx - cur.mx, dy = prevPinch.my - cur.my;
            if (dx || dy) sendWheel(cur.mx, cur.my, dx, dy, 0, e);
            if (prevPinch.dist > 4 && cur.dist > 4 && cur.dist !== prevPinch.dist) {
              // Matches handle_wheel: factor = exp(-dy * 0.006).
              sendWheel(cur.mx, cur.my, 0, -Math.log(cur.dist / prevPinch.dist) / 0.006, 2, e);
            }
          }
          prevPinch = cur;
        }
        return;
      }
    }
    sendPtr(2, e);
  });
  on(canvasEl, "pointerleave", (e) => { if (!pinching) sendPtr(5, e); });
  on(canvasEl, "dblclick", (e) => { if (!pinching) { sendPtr(6, e); keepTextFocus(e); } });
  on(canvasEl, "contextmenu", (e) => {
    e.preventDefault();
    const editing = text.isTextEditOpen();
    sendPtr(7, e);
    if (editing && !text.isTextEditOpen() && doc.activeElement !== canvasEl) focusCanvasPtr();
  });
  on(root, "contextmenu", (e) => {
    if (!isEditable(e.target) && e.target?.closest?.(".bd-menu, .bd-scrim-hit")) e.preventDefault();
  });
  on(canvasEl, "wheel", (e) => {
    if (!destroyed && app && !inWasm) handleRet(withWasm(() => app.ex.bd_wheel(app.handle, e.clientX, e.clientY, e.deltaX, e.deltaY, e.deltaMode >>> 0, modsOf(e)) >>> 0), e);
  }, { passive: false });

  if (typeof ResizeObserver === "function") { ro = new ResizeObserver(() => syncResize(false)); ro.observe(root); if (stageEl) ro.observe(stageEl); }
  const onTip = (open) => (e) => {
    if (open && (e.pointerType === "touch" || (e.type === "focusin" && win.matchMedia?.("(hover: none)").matches))) return;
    const el = e.target?.closest?.("[data-tip]");
    if (!el || (!open && el.contains(e.relatedTarget))) return;
    const r = open ? el.getBoundingClientRect() : { left: 0, top: 0, width: 0, height: 0 };
    const zone = el.closest(".bd-belt") ? "belt" : el.closest(".bd-rail") ? "rail" : el.closest('[data-side="right"]') ? "right" : "";
    sendExt({ op: "tip", open, text: el.getAttribute("data-tip") || "", kbd: el.getAttribute("data-kbd") || "", x: r.left, y: r.top, w: r.width, h: r.height, zone });
  };
  on(root, "pointerover", onTip(true)); on(root, "pointerout", onTip(false));
  on(root, "focusin", onTip(true)); on(root, "focusout", onTip(false));
  on(win, "resize", () => syncResize(false));
  on(win, "focus", () => sendExt({ op: "win.focus" }));
  on(win, "hashchange", () => sendExt({ op: "hash.change", hash: location.hash || "" }));
  on(win, "paste", (e) => {
    const cd = !text.isTextEditFocused() && !isEditable(e.target) && e.clipboardData;
    if (!cd) return;
    if (cd.files?.length) { e.preventDefault(); void sendFiles([...cd.files]); return; }
    sendExt({ op: "paste", text: cd.getData("text/plain") || "", html: cd.getData("text/html") || "" });
  });
  on(win, "dragenter", (e) => { if (e.dataTransfer?.types?.includes("Files")) { e.preventDefault(); if (++dropDepth === 1) sendExt({ op: "drop.hover", on: true }); } });
  on(win, "dragover", (e) => { if (e.dataTransfer?.types?.includes("Files")) e.preventDefault(); });
  on(win, "dragleave", () => { if (dropDepth > 0 && --dropDepth === 0) sendExt({ op: "drop.hover", on: false }); });
  on(win, "drop", (e) => { if (e.dataTransfer?.files?.length) { e.preventDefault(); dropDepth = 0; void sendFiles([...e.dataTransfer.files], e.clientX, e.clientY); } });

  const qaReq = (op, extra, ms = 8000) => new Promise((ok) => {
    const reqId = `qa_${reqSeq++}`, t = setTimeout(() => { pendingQa.delete(reqId); ok(null); }, ms);
    pendingQa.set(reqId, { ok, t }); sendExt({ op, reqId, ...extra });
  });
  const qaCmd = async (action, value = "") => { sendExt({ op: "qa.cmd", action, value: String(value ?? ""), reqId: "" }); scheduleFrame(false); await waitRafs(1); return true; };
  const ready = Object.assign(() => readyPromise, { then: (a, b) => readyPromise.then(a, b), catch: (a) => readyPromise.catch(a), finally: (a) => readyPromise.finally(a) });
  const readStats = () => (!app || inWasm ? {} : withWasm(() => JSON.parse(callOutStr((p, c) => app.ex.bd_stats_json(app.handle, p, c)) || "{}")));
  const debugApi = {
    ready, get isReady() { return isReady; },
    backend: () => rhi?.backendName ?? null,
    wasmMemoryBytes: () => memoryRef.memory?.buffer.byteLength ?? 0,
    wasmUsedBytes: () => (typeof app?.ex?.blood_heap_used === "function" ? Number(app.ex.blood_heap_used()) : null),
    frameStats: () => ({ ...readStats(), backend: rhi?.backendName ?? null, count: frameCount, frameCount, lastFrameMs, rhiGpuBytes: rhi?.getGpuBytes?.() ?? 0, wasmMemoryBytes: memoryRef.memory?.buffer.byteLength ?? 0 }),
    docDigest: async () => { const r = await qaReq("qa.cmd", { action: "digest", value: "" }); if (!r?.digest) throw new Error("docDigest unavailable"); return String(r.digest); },
    async loadSynthetic({ nodes, seed = 42, image8k } = {}) {
      if (Number(nodes) > 0) { sendExt({ op: "qa.stress", count: Math.trunc(Number(nodes)), seed: Math.trunc(Number(seed)) }); scheduleFrame(true); await waitRafs(2); }
      if (image8k) {
        const oc = new OffscreenCanvas(8192, 8192), cx = oc.getContext("2d"), g = cx.createLinearGradient(0, 0, 8192, 8192);
        g.addColorStop(0, "#1d4ed8"); g.addColorStop(0.5, "#e12631"); g.addColorStop(1, "#f59e0b");
        cx.fillStyle = g; cx.fillRect(0, 0, 8192, 8192);
        const blob = await oc.convertToBlob({ type: "image/jpeg", quality: 0.7 });
        await sendFiles([new File([blob], "synthetic-8k.jpg", { type: "image/jpeg" })]);
        scheduleFrame(true); await waitRafs(2);
      }
      return true;
    },
    clearDoc: async () => { await qaCmd("clear_doc"); scheduleFrame(true); await waitRafs(2); return true; },
    setTheme: (v) => qaCmd("set_theme", v === "light" ? "light" : "dark"),
    select: (id) => (id == null || id === "" ? qaCmd("clear_selection") : qaCmd("select", id)),
    clearSelection: () => qaCmd("clear_selection"),
    createAgentSession: ({ ttlMs = 60000, scope = "edit", name = "Agent" } = {}) => qaReq("qa.create_agent", { ttlMs, scope, name }),
    revokeAgentSession: async (sid) => !!(await qaReq("qa.revoke_agent", { sid: String(sid || "") }))?.ok,
    rpc: (cmd, params = {}, token = "") => runAgentEnv({
      __bd_kind: "rpc", __bd_local_qa: !token, __bd_token: String(token || ""),
      body: cmd && typeof cmd === "object" ? cmd : { v: 1, id: `qa_${reqSeq++}`, cmd: String(cmd || ""), params },
    }),
    waitFonts: (ms = 6000) => waitPendingFonts(Math.max(0, Math.min(15000, Number(ms) || 6000))),
    measureText: () => qaReq("qa.text_metrics", {}),
    renderNow: (force = true) => { runFrame(force ? 1 : 2, 16.67); return frameCount; },
  };
  for (const [k, a] of Object.entries({ setMode: "set_mode", setTool: "set_tool", setRail: "set_rail", setTab: "set_tab", setView: "set_view", setPanels: "set_panels", setUi: "set_ui", setState: "set_state", loadSample: "load_sample", selectKind: "select_kind", openOverlay: "open_overlay", openAdjustment: "open_adjustment", createNamedNode: "create_named_node" })) debugApi[k] = (v) => qaCmd(a, v);
  const dbgHost = (win.location?.hostname || "").toLowerCase();
  const isLoopback = dbgHost === "127.0.0.1" || dbgHost === "localhost" || dbgHost === "[::1]" || dbgHost === "::1";
  const qaParam = (new URLSearchParams(win.location?.search || "").get("qa") || "").toLowerCase();
  const qaMode = qaParam === "1" || qaParam === "true";
  if (isLoopback) win.__bdDebug = debugApi;

  await Promise.race([Promise.all([fontP, doc.fonts?.ready ?? Promise.resolve()]), new Promise((r) => setTimeout(r, 160))]);
  withWasm(() => app.ex.bd_init_gpu(app.handle, rhi.backend, rhi.maxTexDim));
  if (doc.fonts?.status === "loaded" && doc.fonts?.check?.('400 12px "Inter"') !== false) enqueue(HOST_FONTS_READY, "1");
  if (win.__bdDesktop) sendExt({ op: "host.env", desktop: true });
  if (doc.hasFocus?.()) sendExt({ op: "win.focus" });
  flushIn(); syncResize(true); runFrame(true, 16.67);
  fontsTimer = win.setTimeout(() => { fontsTimer = 0; if (win.requestIdleCallback) win.requestIdleCallback(() => void ensureFonts(), { timeout: 1500 }); else void ensureFonts(); }, 300);
  const swDisabled = new URLSearchParams(win.location?.search || "").get("sw") === "0";
  let swTimer = 0;
  if (!qaMode && !swDisabled && !win.__bdDesktop && win.isSecureContext && "serviceWorker" in navigator) {
    const regSw = () => { if (!destroyed) navigator.serviceWorker.register("/sw.js", { scope: "/", updateViaCache: "none" }).catch(noop); };
    swTimer = win.setTimeout(() => { swTimer = 0; if (win.requestIdleCallback) win.requestIdleCallback(regSw, { timeout: 2000 }); else regSw(); }, 500);
  }

  return { destroy() {
    if (destroyed) return;
    destroyed = true;
    if (rafId) win.cancelAnimationFrame(rafId);
    if (settleTimer) win.clearTimeout(settleTimer);
    if (tickId) win.clearInterval(tickId);
    if (fontsTimer) win.clearTimeout(fontsTimer);
    if (swTimer) win.clearTimeout(swTimer);
    dragCleanup?.(); ro?.disconnect(); cleanups.forEach((fn) => fn());
    mlP?.then((m) => m?.dispose?.()).catch(noop);
    for (const s of [rhi, img, text, net, storage, explode]) s?.destroy();
    pairBc?.close();
    app?.close();
  } };
}

if (typeof document !== "undefined") {
  const start = () => { if (document.getElementById("app")) void bootEditor(); };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start, { once: true }); else start();
}

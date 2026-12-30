// bd-explode.js — Explode layers: stacks a frame's rendered planes in 3D so a buried one can be picked.
// Blood splits the frame and renders the planes (`apps/editor/explode.blood`). This only shows them,
// orbits them, and reports which one was clicked. It starts and ends flat, exactly over the canvas.
const YAW = -28, PITCH = -18, SPREAD = 50, MAX_YAW = 72, MAX_PITCH = 62, PERSPECTIVE = 1650, MAX_REACH = 4;
const MIN_ZOOM = 0.4, MAX_ZOOM = 5, CLICK_SLOP = 4, HIT_SIDE = 256, HIT_ALPHA = 28, LOAD_MS = 5000;
const RAD = Math.PI / 180;
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const mix = (a, b, t) => a + (b - a) * t;

/** Screen position of a point. `c` is a camera from `camera()`; `z` is px toward the viewer before scaling. */
export function project(c, x, y, z) {
  const px = x * c.s, py = y * c.s, pz = z * c.s;
  const x1 = px * c.cy + pz * c.sy, z1 = -px * c.sy + pz * c.cy;
  const y2 = py * c.cx - z1 * c.sx, z2 = py * c.sx + z1 * c.cx;
  const k = PERSPECTIVE / (PERSPECTIVE - z2);
  return [c.ox + (c.x + x1 - c.ox) * k, c.oy + (c.y + y2 - c.oy) * k];
}

/** Where the line of sight through screen point `(px, py)` meets the plane at `z`, or null. */
export function unproject(c, px, py, z) {
  const back = (x, y, w) => {
    const y1 = y * c.cx + w * c.sx, z1 = -y * c.sx + w * c.cx;
    return [(x * c.cy - z1 * c.sy) / c.s, y1 / c.s, (x * c.sy + z1 * c.cy) / c.s];
  };
  const e = back(c.ox - c.x, c.oy - c.y, PERSPECTIVE), p = back(px - c.x, py - c.y, 0);
  const dz = p[2] - e[2];
  if (Math.abs(dz) < 1e-9) return null;
  const t = (z - e[2]) / dz;
  return t > 0 ? [e[0] + (p[0] - e[0]) * t, e[1] + (p[1] - e[1]) * t] : null;
}

/** Camera: scale `s` and rotation in degrees about `(x, y)`, seen from in front of `(ox, oy)`. */
export function camera(x, y, s, yaw, pitch, ox, oy) {
  return { x, y, s, ox, oy, cy: Math.cos(yaw * RAD), sy: Math.sin(yaw * RAD), cx: Math.cos(pitch * RAD), sx: Math.sin(pitch * RAD) };
}

export function createExplode({ doc, win, getStage, send, focusCanvas }) {
  let v = null, waitTimer = 0;
  const reduced = () => !!win.matchMedia?.("(prefers-reduced-motion: reduce)").matches;
  const el = (tag, cls, parent) => { const n = doc.createElement(tag); if (cls) n.className = cls; parent?.append(n); return n; };
  const btn = (text, parent, fn) => { const b = el("button", "bd-btn", parent); b.type = "button"; b.textContent = text; b.addEventListener("click", fn); return b; };

  function remove() {
    if (!v) return;
    const old = v; v = null;
    if (old.raf) win.cancelAnimationFrame(old.raf);
    win.clearTimeout(old.timer);
    old.root.remove();
    for (const p of old.planes) if (p.url) URL.revokeObjectURL(p.url);
  }

  function open(m) {
    win.clearTimeout(waitTimer);
    remove();
    const r = getStage()?.getBoundingClientRect();
    if (!r || r.width < 80 || r.height < 80 || !m.planes?.length) return;
    const root = el("div", "bd-explode");
    root.tabIndex = -1;
    root.setAttribute("role", "dialog");
    root.setAttribute("aria-label", `Layers of ${m.name || "frame"}`);
    Object.assign(root.style, { left: r.left + "px", top: r.top + "px", width: r.width + "px", height: r.height + "px" });
    const back = el("div", "bd-explode-back", root), scene = el("div", "bd-explode-scene", root), cam = el("div", "bd-explode-cam", scene);
    if (m.bg) back.style.background = m.bg;
    scene.style.perspective = PERSPECTIVE + "px";
    const mark = el("div", "bd-explode-mark", cam), tag = el("div", "bd-explode-tag", root), hud = el("div", "bd-explode-hud", root);
    mark.hidden = tag.hidden = true;
    tag.setAttribute("role", "status");
    // Planes are laid out at the size they have when open, so the browser rasterizes them sharp.
    const fit = Math.min((r.width * 0.68) / m.w, ((r.height - 72) * 0.76) / m.h);
    const tiers = Math.max(1, ...m.planes.map((p) => p.tier));
    const planes = m.planes.map((p, i) => ({ ...p, i, name: p.name || "Layer", url: "", img: null, shade: null, hit: null, done: false }));
    v = {
      root, back, cam, mark, tag, planes, fit, tiers, w: m.w, h: m.h, sw: r.width, sh: r.height, left: r.left, top: r.top,
      flat: { x: m.x - r.left + (m.w * m.zoom) / 2, y: m.y - r.top + (m.h * m.zoom) / 2, s: m.zoom },
      cur: { t: 0, yaw: YAW, pitch: PITCH, spread: SPREAD, zoom: 1, px: 0, py: 0 }, to: { t: 0, yaw: YAW, pitch: PITCH, spread: SPREAD, zoom: 1, px: 0, py: 0 },
      hover: null, drag: null, raf: 0, last: 0, timer: 0, ready: false, closing: false, picked: null, c: null, step: 0,
    };
    const count = el("span", "bd-explode-count", hud);
    count.textContent = `${planes.length} layers`;
    const lab = el("label", "bd-explode-spread", hud);
    el("span", "", lab).textContent = "Spread";
    v.range = el("input", "", lab);
    Object.assign(v.range, { type: "range", min: "0", max: "100", step: "1", value: String(SPREAD) });
    v.range.addEventListener("input", () => { if (v) { v.to.spread = Number(v.range.value); kick(); } });
    btn("Reset", hud, reset);
    btn("Close", hud, () => close());
    root.addEventListener("pointerdown", onDown);
    root.addEventListener("pointermove", onMove);
    root.addEventListener("pointerup", onUp);
    root.addEventListener("pointercancel", () => { if (v) v.drag = null; });
    root.addEventListener("pointerleave", () => { if (v && !v.drag) setHover(null); });
    root.addEventListener("dblclick", (e) => { if (v && !e.target.closest(".bd-explode-hud") && !pick(e)) reset(); });
    root.addEventListener("contextmenu", (e) => e.preventDefault());
    root.addEventListener("wheel", onWheel, { passive: false });
    doc.body.append(root);
    root.focus({ preventScroll: true });
    v.timer = win.setTimeout(start, LOAD_MS);
    draw();
  }

  /** Images of the frame are still decoding. Ask Blood to try again shortly. */
  function wait(m) {
    win.clearTimeout(waitTimer);
    waitTimer = win.setTimeout(() => send({ op: "explode.build", root: m.root, attempt: (m.attempt || 0) + 1 }), 100);
  }

  async function plane(req, blob) {
    const own = v, p = own?.planes.find((x) => x.req === req);
    if (!p) return;
    try {
      if (!blob) throw new Error("no image");
      p.url = URL.createObjectURL(blob);
      const img = doc.createElement("img");
      img.alt = ""; img.draggable = false; img.src = p.url;
      await img.decode();
      if (v !== own) return;
      const k = Math.min(1, HIT_SIDE / Math.max(img.naturalWidth, img.naturalHeight));
      const hw = Math.max(1, Math.round(img.naturalWidth * k)), hh = Math.max(1, Math.round(img.naturalHeight * k));
      const cv = doc.createElement("canvas"); cv.width = hw; cv.height = hh;
      const cx = cv.getContext("2d", { willReadFrequently: true });
      cx.drawImage(img, 0, 0, hw, hh);
      p.hit = { w: hw, h: hh, a: cx.getImageData(0, 0, hw, hh).data };
      p.img = img;
    } catch { /* The rest of the stack still opens. */ }
    p.done = true;
    if (v === own && own.planes.every((x) => x.done)) start();
  }

  function start() {
    if (!v || v.ready || v.closing) return;
    win.clearTimeout(v.timer);
    v.planes = v.planes.filter((p) => { if (!p.img && p.url) URL.revokeObjectURL(p.url); return p.img; });
    if (v.planes.length < 2) { remove(); focusCanvas(); return; }
    const u = v.fit;
    const put = (n, p, cls) => {
      n.className = cls;
      Object.assign(n.style, { left: (p.x - v.w / 2) * u + "px", top: (p.y - v.h / 2) * u + "px", width: p.w * u + "px", height: p.h * u + "px" });
      v.cam.insertBefore(n, v.mark);
    };
    for (const p of v.planes) {
      if (p.tier > 0) { p.shade = p.img.cloneNode(); put(p.shade, p, "bd-explode-shade"); }
      put(p.img, p, "bd-explode-plane");
    }
    v.ready = true; v.to.t = 1;
    v.root.dataset.ready = "true";
    kick();
  }

  // Tiers share a depth that suits the frame, however many there are.
  const gap = () => {
    const side = Math.sqrt(v.w * v.h) * v.fit, depth = Math.min(side * 0.95, v.tiers * side * 0.24);
    return (depth / v.tiers) * reach(v.cur.spread) * v.cur.t;
  };
  // The middle of the slider is the opening view. Past it the stack stretches far enough that a
  // layer clears the ones right in front of it.
  const reach = (n) => (n <= SPREAD ? n / SPREAD : 1 + ((n - SPREAD) / (100 - SPREAD)) * (MAX_REACH - 1));

  /** How much to shrink a stretched or turned stack so all of it stays on the stage. */
  function fitScale(yaw, pitch) {
    const c = camera(0, 0, 1, yaw, pitch, 0, 0), hw = (v.w * v.fit) / 2, hh = (v.h * v.fit) / 2, hz = (v.tiers / 2) * v.step;
    const fits = (k) => {
      c.s = k;
      let l = Infinity, r = -Infinity, t = Infinity, b = -Infinity;
      for (const x of [-hw, hw]) for (const y of [-hh, hh]) for (const z of [-hz, hz]) {
        const [px, py] = project(c, x, y, z);
        l = Math.min(l, px); r = Math.max(r, px); t = Math.min(t, py); b = Math.max(b, py);
      }
      return { ok: r - l <= v.sw * 0.94 && b - t <= (v.sh - 72) * 0.96, x: (l + r) / 2, y: (t + b) / 2 };
    };
    let lo = 0.1, hi = 1, at = fits(1);
    if (at.ok) return { k: 1, x: 0, y: 0 };
    for (let i = 0; i < 12; i++) { const m = (lo + hi) / 2, f = fits(m); if (f.ok) { lo = m; at = f; } else hi = m; }
    // Re-center only as far as the stack has outgrown its opening size, so nothing jumps.
    const w = clamp((1 - lo) / 0.25, 0, 1);
    return { k: lo, x: -at.x * w, y: -at.y * w };
  }
  const depthOf = (p) => (p.tier - v.tiers / 2) * v.step;

  function draw() {
    const { cur, flat } = v, t = cur.t, u = v.fit;
    v.step = gap();
    const f = fitScale(cur.yaw * t, cur.pitch * t);
    const s = mix(flat.s / u, cur.zoom * f.k, t), x = mix(flat.x, v.sw / 2 + cur.px + f.x * cur.zoom, t), y = mix(flat.y, (v.sh - 56) / 2 + cur.py + f.y * cur.zoom, t);
    v.c = camera(x, y, s, cur.yaw * t, cur.pitch * t, v.sw / 2, v.sh / 2);
    v.cam.style.transform = `translate3d(${x}px,${y}px,0) rotateX(${cur.pitch * t}deg) rotateY(${cur.yaw * t}deg) scale3d(${s},${s},${s})`;
    v.back.style.opacity = String(clamp(t * 5, 0, 1));
    for (const p of v.planes) {
      if (!p.img) continue;
      const z = depthOf(p);
      p.img.style.transform = `translateZ(${z}px)`;
      if (p.shade) {
        p.shade.style.transform = `translate3d(${v.step * 0.12}px,${v.step * 0.16}px,${z - v.step * 0.5}px)`;
        p.shade.style.opacity = String(0.3 * clamp(t * reach(cur.spread), 0, 1));
      }
    }
    drawHover();
  }

  function drawHover() {
    const p = v.closing ? null : v.hover;
    v.mark.hidden = v.tag.hidden = !p;
    if (!p) return;
    const u = v.fit, z = depthOf(p) + 0.5, line = 1.5 / v.c.s;
    const l = (p.bx - v.w / 2) * u, t = (p.by - v.h / 2) * u, w = p.bw * u, h = p.bh * u;
    Object.assign(v.mark.style, { left: l + "px", top: t + "px", width: w + "px", height: h + "px", transform: `translateZ(${z}px)`, boxShadow: `0 0 0 ${line}px var(--mark)` });
    v.mark.dataset.comp = v.tag.dataset.comp = String(!!p.comp);
    const text = p.more ? `${p.name} + ${p.more} more` : p.name;
    if (v.tag.textContent !== text) v.tag.textContent = text;
    const [a, b] = project(v.c, l, t, z);
    const tx = clamp(a, 8, Math.max(8, v.sw - v.tag.offsetWidth - 8)), ty = clamp(b - 24, 8, v.sh - 28);
    v.tag.style.transform = `translate(${tx}px,${ty}px)`;
  }

  function kick() {
    if (!v) return;
    if (reduced()) { Object.assign(v.cur, v.to); draw(); settle(); return; }
    if (!v.raf) { v.last = performance.now(); v.raf = win.requestAnimationFrame(frame); }
  }

  function frame(now) {
    if (!v) return;
    v.raf = 0;
    const dt = clamp((now - v.last) / 1000, 0.001, 0.05); v.last = now;
    let moving = false;
    for (const k of Object.keys(v.cur)) {
      const rate = k === "t" ? (v.closing ? 11 : 6.5) : 18, eps = k === "t" || k === "zoom" ? 0.0008 : 0.02;
      const d = v.to[k] - v.cur[k];
      if (Math.abs(d) < eps) v.cur[k] = v.to[k];
      else { v.cur[k] += d * (1 - Math.exp(-rate * dt)); moving = true; }
    }
    draw();
    if (moving) v.raf = win.requestAnimationFrame(frame); else settle();
  }

  /** Flat again. Show the picked layer over whatever covers it for a moment, then uncover the canvas. */
  function settle() {
    if (!v?.closing) return;
    const p = v.picked;
    if (!p?.img || p.tier === 0 || reduced()) return remove();
    for (const o of v.planes) if (o !== p) o.img?.remove();
    for (const o of v.planes) o.shade?.remove();
    v.back.remove();
    v.root.dataset.landing = "true";
    p.img.style.opacity = "0";
    v.timer = win.setTimeout(remove, 760);
  }

  function close(picked = null) {
    win.clearTimeout(waitTimer);
    if (!v || v.closing) return;
    if (v.root.contains(doc.activeElement) || doc.activeElement === doc.body) focusCanvas();
    if (!v.ready) return remove();
    v.closing = true; v.picked = picked; v.to.t = 0;
    v.root.dataset.closing = "true";
    kick();
  }

  function choose(p) { send({ op: "explode.pick", id: p.id }); close(p); }
  function reset() {
    if (!v) return;
    Object.assign(v.to, { yaw: YAW, pitch: PITCH, spread: SPREAD, zoom: 1, px: 0, py: 0 });
    v.range.value = String(SPREAD);
    kick();
  }
  function setHover(p) { if (v && v.hover !== p) { v.hover = p; v.root.dataset.over = String(!!p); drawHover(); } }

  /** Front-most plane with something painted under the pointer. Clear parts let the click through. */
  function pick(e) {
    if (!v?.ready) return null;
    const x = e.clientX - v.left, y = e.clientY - v.top, u = v.fit;
    const order = [...v.planes].sort((a, b) => b.tier - a.tier || b.i - a.i);
    for (const p of order) {
      const q = unproject(v.c, x, y, depthOf(p));
      if (!q) continue;
      const fx = (q[0] / u + v.w / 2 - p.x) / p.w, fy = (q[1] / u + v.h / 2 - p.y) / p.h;
      if (fx < 0 || fy < 0 || fx >= 1 || fy >= 1) continue;
      const { w, h, a } = p.hit, cx = Math.floor(fx * w), cy = Math.floor(fy * h);
      for (let j = Math.max(0, cy - 1); j <= Math.min(h - 1, cy + 1); j++) {
        for (let i = Math.max(0, cx - 1); i <= Math.min(w - 1, cx + 1); i++) if (a[(j * w + i) * 4 + 3] > HIT_ALPHA) return p;
      }
    }
    return null;
  }

  function onDown(e) {
    if (!v || v.closing || e.target.closest(".bd-explode-hud")) return;
    e.preventDefault();
    v.root.focus({ preventScroll: true });
    try { v.root.setPointerCapture(e.pointerId); } catch {}
    v.drag = { id: e.pointerId, x: e.clientX, y: e.clientY, sx: e.clientX, sy: e.clientY, pan: e.button !== 0, moved: false };
  }
  function onMove(e) {
    if (!v || v.closing) return;
    const d = v.drag;
    if (!d) return setHover(e.target.closest(".bd-explode-hud") ? null : pick(e));
    if (d.id !== e.pointerId) return;
    if (!d.moved && Math.hypot(e.clientX - d.sx, e.clientY - d.sy) < CLICK_SLOP) return;
    if (!d.moved) { d.moved = true; setHover(null); v.root.dataset.drag = "true"; }
    const dx = e.clientX - d.x, dy = e.clientY - d.y;
    d.x = e.clientX; d.y = e.clientY;
    if (d.pan) { v.to.px += dx; v.to.py += dy; } else orbit(dx * 0.32, -dy * 0.32);
    kick();
  }
  function onUp(e) {
    const d = v?.drag;
    if (!d || d.id !== e.pointerId) return;
    v.drag = null; delete v.root.dataset.drag;
    if (d.moved || d.pan || v.closing) return;
    const p = pick(e);
    if (p) choose(p);
  }
  function orbit(yaw, pitch) {
    v.to.yaw = clamp(v.to.yaw + yaw, -MAX_YAW, MAX_YAW);
    v.to.pitch = clamp(v.to.pitch + pitch, -MAX_PITCH, MAX_PITCH);
  }
  function spread(d) { v.to.spread = clamp(v.to.spread + d, 0, 100); v.range.value = String(Math.round(v.to.spread)); }
  function onWheel(e) {
    e.preventDefault(); e.stopPropagation();
    if (!v || v.closing) return;
    const dy = e.deltaY * (e.deltaMode === 1 ? 16 : 1);
    if (e.ctrlKey || e.metaKey) v.to.zoom = clamp(v.to.zoom * Math.exp(-dy * 0.006), MIN_ZOOM, MAX_ZOOM); else spread(-dy * 0.12);
    kick();
  }

  // Registered before the editor's own handlers, so no shortcut edits the document behind the view.
  function onKey(e) {
    if (!v || v.closing) return;
    const own = v.root.contains(e.target);
    if (!own && e.target?.closest?.("input, textarea, select, [contenteditable]")) return;
    e.stopImmediatePropagation();
    if (e.key === "Escape" || (e.shiftKey && !e.metaKey && !e.ctrlKey && !e.altKey && e.code === "Digit3")) { e.preventDefault(); return close(); }
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    const control = own && e.target !== v.root, step = e.shiftKey ? 15 : 5;
    if (e.key === "Tab" && !control && v.ready) {
      // Tab walks the layers front to back, then moves on to the controls.
      const order = [...v.planes].sort((a, b) => b.tier - a.tier || b.i - a.i);
      const next = order.indexOf(v.hover) + (e.shiftKey ? -1 : 1);
      if (next >= 0 && next < order.length) { e.preventDefault(); setHover(order[next]); } else setHover(null);
      return;
    }
    if (control) return;
    const go = {
      ArrowLeft: () => orbit(-step, 0), ArrowRight: () => orbit(step, 0), ArrowUp: () => orbit(0, step), ArrowDown: () => orbit(0, -step),
      "[": () => spread(-8), "]": () => spread(8), "0": reset, Enter: () => v.hover && choose(v.hover),
    }[e.key];
    if (go) { e.preventDefault(); go(); if (v) kick(); }
  }
  const onOutside = (e) => { if (v && !v.root.contains(e.target)) close(); };
  win.addEventListener("keydown", onKey, true);
  win.addEventListener("pointerdown", onOutside, true);
  win.addEventListener("resize", remove);

  return {
    open, wait, plane,
    destroy() {
      win.clearTimeout(waitTimer); remove();
      win.removeEventListener("keydown", onKey, true);
      win.removeEventListener("pointerdown", onOutside, true);
      win.removeEventListener("resize", remove);
    },
  };
}

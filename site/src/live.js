/* Live attack: reads live.json from one branch per machine (site.config.json "live") and shows every running attack as its own feed. */
(function () {
  const CFG = window.OL_CFG || {}, ROOT = window.OL_ROOT || '';
  const m = /github\.com\/([^/]+)\/([^/]+)/.exec(CFG.repo || '');
  const BASE = m ? 'https://raw.githubusercontent.com/' + m[1] + '/' + m[2].replace(/\.git$/, '') + '/' : '';
  const SOURCES = window.OL_LIVE ? [{ name: '', url: window.OL_LIVE }]
    : (CFG.live && CFG.live.length ? CFG.live : [{ branch: 'live' }]).map(function (s) { return { name: s.name || '', url: BASE ? BASE + (s.branch || 'live') + '/live.json' : '' }; }).filter(function (s) { return s.url; });
  // A live.json holds one attack, or several under "attacks" (one machine running many agents): one feed each.
  const fetchOne = function (src) {
    return fetch(src.url + (src.url.indexOf('?') < 0 ? '?' : '&') + 't=' + Math.floor(Date.now() / 60000), { cache: 'no-store' }).then(function (r) { return r.ok ? r.json() : null; }).catch(function () { return null; }).then(function (d) {
      if (d && Array.isArray(d.attacks)) return d.attacks.map(function (a, i) { return { src: { name: (src.name ? src.name + ' · ' : '') + (a.label || 'agent ' + (i + 1)), url: src.url }, d: a }; });
      return [{ src: src, d: d }];
    });
  };
  const DESK = (CFG.api || '').replace(/\/+$/, '');
  const fetchDesk = function () { return DESK ? fetch(DESK + '/status', { cache: 'no-store' }).then(function (r) { return r.ok ? r.json() : null; }).catch(function () { return null; }) : Promise.resolve(null); };
  let desk = null;
  const get = function () { return Promise.all([Promise.all(SOURCES.map(fetchOne)), fetchDesk()]).then(function (r) { desk = r[1]; return [].concat.apply([], r[0]); }); };
  const esc = function (s) { return String(s == null ? '' : s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;'); };
  const two = function (n) { return (n < 10 ? '0' : '') + n; };
  const span = function (ms) { const s = Math.max(0, Math.floor(ms / 1000)), h = Math.floor(s / 3600); return (h ? h + ':' : '') + two(Math.floor(s % 3600 / 60)) + ':' + two(s % 60); };
  const clock = function (t) { const d = new Date(t); return isNaN(d) ? '' : two(d.getHours()) + ':' + two(d.getMinutes()); };
  const ms = function (t) { const x = new Date(t).getTime(); return isNaN(x) ? 0 : x; };
  const PH = { read: 'Reading', search: 'Searching', formalize: 'Formalizing', lean: 'Proving in Lean', check: 'Checking', done: 'Done' };
  const LEAN = { none: 'Not started', compiling: 'Compiling', error: 'Does not compile yet', ok: 'Compiles' };
  const OUT = { proved: 'Proved', disproved: 'Disproved', stopped: 'Stopped' };

  // Small "Live" mark for any page that has a [data-live-mark] link.
  const mark = document.querySelector('[data-live-mark]');
  const page = document.getElementById('live-page');
  if (!mark && !page) return;
  let shown = [];
  const boxes = {};

  function elapsed(d) { return span((d.active ? Date.now() : ms(d.ended || d.updated)) - ms(d.started)); }
  function tick() {
    if (!page) return;
    shown.forEach(function (x, i) { const el = document.getElementById('lv-clock-' + i); if (el && x.d.started) el.textContent = elapsed(x.d); });
    const top = document.getElementById('lv-clock');
    if (top) top.textContent = shown.length === 1 && shown[0].d.started ? elapsed(shown[0].d) : '';
  }

  function problem(id, i) {
    const box = document.getElementById('lv-problem-' + i);
    if (!box || !id) return;
    if (boxes[id]) { box.innerHTML = boxes[id]; if (window.PK && PK.tex) PK.tex(box); return; }
    box.innerHTML = '<p class="lv-id">' + esc(id) + '</p>';
    const key = id.replace(/-\d+$/, '');
    fetch(ROOT + 'api/papers/' + encodeURIComponent(key) + '.json').then(function (r) { return r.ok ? r.json() : null; }).then(function (p) {
      if (!p) return;
      const q = (p.problems || []).filter(function (x) { return x.id === id; })[0] || (p.problems || [])[0] || {};
      boxes[id] = '<p class="lv-id">' + esc(id) + '</p><h2>' + esc(p.title || '') + '</h2><div class="statement">' + (window.OL && OL.statementHtml ? OL.statementHtml(q.statement || '') : esc(q.statement || '')) + '</div>' +
        '<p class="lv-links"><a class="btn ghost" href="' + esc(p.source === 'oeis' ? p.url : ROOT + 'p/' + key + '/') + '">Open the problem</a></p>';
      const now = document.getElementById('lv-problem-' + i);
      if (now) { now.innerHTML = boxes[id]; if (window.PK && PK.tex) PK.tex(now); }
    }).catch(function () {});
  }

  function panel(x, i, many) {
    const d = x.d, steps = d.steps || [], on = !!d.active;
    const head = many ? '<p class="lv-src"><span class="lv-pill"><i></i><span>' + esc(on ? 'Live' : (OUT[d.outcome] || 'Ended')) + '</span></span>' +
      (x.src.name ? '<span class="lv-name">' + esc(x.src.name) + '</span>' : '') + '<span class="lv-ph-now">' + esc(on ? (PH[d.phase] || 'Working') : '') + '</span><span class="lv-clock" id="lv-clock-' + i + '"></span></p>' : '';
    return '<section class="lv-run' + (on ? ' is-on' : '') + '">' + head +
      '<div class="lv-nums"><div><b>' + esc(d.count || steps.length) + '</b><span>steps</span></div><div><b>' + esc((d.tried || 0).toLocaleString('en-US')) + '</b><span>cases tried</span></div><div><b>' + esc(LEAN[d.lean] || LEAN.none) + '</b><span>Lean</span></div></div>' +
      '<div class="lv-grid"><ol class="lv-feed">' + steps.slice().reverse().map(function (s, j) {
        return '<li' + (j === 0 && on ? ' class="now"' : '') + '><time>' + clock(s.t) + '</time><span class="lv-ph">' + esc(PH[s.phase] || '') + '</span><p>' + esc(s.text) + '</p></li>';
      }).join('') + '</ol><aside class="lv-problem" id="lv-problem-' + i + '"></aside></div></section>';
  }

  function render(list) {
    const valid = list.filter(function (x) { return x.d && x.d.problem; });
    const on = valid.filter(function (x) { return x.d.active; });
    if (mark) mark.classList.toggle('is-on', on.length > 0);
    if (!page) return;
    // Every running attack; when nothing runs, the most recent one.
    shown = on.length ? on : valid.sort(function (a, b) { return ms(b.d.updated) - ms(a.d.updated); }).slice(0, 1);
    const has = shown.length > 0, many = shown.length > 1;
    page.classList.remove('is-on', 'is-over', 'is-idle'); page.classList.add(on.length ? 'is-on' : has ? 'is-over' : 'is-idle');
    document.getElementById('lv-state').textContent = on.length ? 'Live' : has ? (OUT[shown[0].d.outcome] || 'Ended') : 'Off air';
    document.getElementById('lv-title').textContent = on.length > 1 ? on.length + ' attacks running.' : on.length ? (PH[on[0].d.phase] || 'Working') + '.' : has ? 'Last attack.' : 'No attack running.';
    const body = document.getElementById('lv-body');
    body.hidden = !has; document.getElementById('lv-empty').hidden = has;
    if (!has) return;
    // From the claim desk: leases with no feed of their own, and the next problems of the shared queue (if public).
    const fed = new Set(on.map(function (x) { return x.d.problem; }));
    const others = desk && desk.attacks ? desk.attacks.filter(function (a) { return !fed.has(a.id); }) : [];
    const next = desk && desk.next ? desk.next : [];
    body.innerHTML = shown.map(function (x, i) { return panel(x, i, many); }).join('') +
      (others.length ? '<h2 class="lv-h2">Also being attacked</h2><ul class="rows lv-done">' + others.map(function (a) { return '<li><span class="r-title">' + esc(a.id) + '</span><span class="r-meta">' + esc(a.machine || '') + ' · since ' + clock(a.since) + '</span></li>'; }).join('') + '</ul>' : '') +
      (next.length ? '<h2 class="lv-h2">Up next</h2><ul class="rows lv-done">' + next.map(function (q) { return '<li><span class="r-title">' + esc(q.title || q.id) + '</span><span class="r-meta">' + esc(q.id) + '</span></li>'; }).join('') + '</ul>' : '');
    if (window.PK && PK.tex) body.querySelectorAll('.lv-feed').forEach(function (f) { PK.tex(f); });
    shown.forEach(function (x, i) { problem(x.d.problem, i); });
    tick();
  }

  const load = function () { get().then(render); };
  load(); setInterval(load, 60000); if (page) setInterval(tick, 1000);
  document.addEventListener('visibilitychange', function () { if (!document.hidden) load(); });
})();

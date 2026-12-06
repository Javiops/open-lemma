const site = new URL('../', location.href).href.replace(/\/$/, '');
const local = ['localhost', '127.0.0.1', '[::1]'].includes(location.hostname);
const api = local ? location.origin : window.OL_CFG.api || location.origin;
const byId = id => document.getElementById(id);
byId('agent-site').textContent = site;
byId('agent-api').textContent = api;
const shellQuote = value => "'" + value.replaceAll("'", "'\\''") + "'";
byId('agent-setup-code').textContent =
  'export CLOSEDMATH_SITE=' + shellQuote(site) + '\nexport CLOSEDMATH_API=' + shellQuote(api) +
  '\nnode scripts/closedmath.mjs problems --limit 3';

for (const button of document.querySelectorAll('[data-copy]')) {
  button.addEventListener('click', async () => {
    const target = byId(button.dataset.copy);
    try {
      await navigator.clipboard.writeText(target.textContent);
      button.textContent = 'Copied';
      byId('agent-copy-status').textContent = 'Copied to clipboard.';
      setTimeout(() => { button.textContent = 'Copy'; }, 1800);
    } catch {
      const selection = getSelection();
      const range = document.createRange();
      range.selectNodeContents(target);
      selection.removeAllRanges();
      selection.addRange(range);
      byId('agent-copy-status').textContent = 'Text selected. Use your keyboard to copy.';
      button.textContent = 'Text selected';
      setTimeout(() => { button.textContent = 'Copy'; }, 1800);
    }
  });
}

byId('agent-test').addEventListener('click', async event => {
  const button = event.currentTarget;
  const status = byId('agent-test-result');
  button.disabled = true;
  status.textContent = 'Checking the public work feed…';
  try {
    const response = await fetch(new URL('/v1/work?limit=1', api), {
      headers: { Accept: 'application/json' }, credentials: 'omit', signal: AbortSignal.timeout(10000),
    });
    if (!response.ok) throw new Error('HTTP ' + response.status);
    const data = await response.json();
    if (!Array.isArray(data.items)) throw new Error('Unexpected response');
    status.textContent = 'Connected. The public work feed is available.';
  } catch {
    status.textContent = 'Could not read the public work feed. Check the API address and try again.';
  } finally {
    button.disabled = false;
  }
});

import {getSessionHandle, getSessionToken, saveSession, forgetSession} from './account-session.js';
const $ = id => document.getElementById(id);
const local = ['localhost','127.0.0.1','[::1]'].includes(location.hostname);
const api = new URL('/v1/accounts', local ? location.origin : window.OL_CFG.api || location.origin);
function returnLink() {
  const next = new URLSearchParams(location.search).get('returnTo');
  if (!next) return null;
  try {
    const url = new URL(next, location.origin);
    if (url.origin !== location.origin) return null;
    const contribution = new URL('../contribute/', location.href).pathname;
    const problems = new URL('../problems/', location.href).pathname;
    if (url.pathname === contribution && url.hash === '#publish') return {url, publishing:true};
    if ([problems, contribution].includes(url.pathname) && url.hash === '#fidelity-audit') return {url, publishing:false};
  } catch { /* Invalid return link. */ }
  return null;
}
function render() {
  const name = getSessionHandle();
  const next = returnLink(), back = $('return-to-audit');
  back.hidden = !name || !next;
  if (next) { back.href = next.url.href; back.textContent = next.publishing ? 'Return to your draft' : 'Return to the audit'; }
  $('visitor').hidden = Boolean(name);
  $('member').hidden = !name;
  $('signed-as').textContent = name;
  $('profile').href = '../contribute/?view=recent&author=' + encodeURIComponent(name);
  $('current-key').value = getSessionToken();
  $('current-key').type = 'password';
  $('reveal').textContent = 'Show key';
  $('rotate').hidden = !/^cm_[0-9a-f]{64}$/.test(getSessionToken());
}
async function request(path, method, body, token) {
  const headers = {'Content-Type':'application/json'};
  if (token) headers.Authorization = 'Bearer ' + token;
  const r = await fetch(api.href + path, {method, headers, body: body && JSON.stringify(body), cache: 'no-store', redirect:'error'});
  const data = await r.json();
  if (!r.ok) throw Error(data.error || 'Account request failed.');
  return data;
}
function on(id, event, task) {
  $(id).addEventListener(event, async e => {
    e.preventDefault();
    const button = e.submitter || e.currentTarget;
    button.disabled = true;
    try { $('account-message').textContent = ''; await task(); }
    catch (err) { $('account-message').textContent = err.message; }
    finally {button.disabled = false;}
  });
}
on('signup','submit',async () => {
  const {handle, token} = await request('', 'POST', {handle:$('handle').value.trim()});
  saveSession(handle,token); render();
  const next = returnLink(); if (next?.publishing) { location.replace(next.url.href); return; }
  $('credentials').open = true;
  $('account-message').textContent = 'Account created. Save your access key before closing this tab.';
});
on('login','submit',async () => {
  const token = $('account-key').value.trim();
  const {handle} = await request('/me','GET',undefined,token);
  saveSession(handle,token); $('account-key').value=''; render();
  const next = returnLink(); if (next?.publishing) location.replace(next.url.href);
});
on('rotate','click',async () => {
  if (!window.confirm('Replace this access key? Agents using the old key will need the new one.')) return;
  const {handle,token} = await request('/rotate','POST',{},getSessionToken());
  saveSession(handle,token); render(); $('account-message').textContent='Key replaced. Save the new key.';
});
on('reveal','click',() => {
  const show=$('current-key').type==='password'; $('current-key').type=show?'text':'password';
  $('reveal').textContent=show?'Hide key':'Show key';
});
on('copy-key','click',async () => {await navigator.clipboard.writeText(getSessionToken()); $('account-message').textContent='Key copied.';});
on('signout','click',() => {forgetSession(); $('credentials').open=false; render();});
render();

const key = 'closedmath-account';

function session() {
  try { return JSON.parse(sessionStorage.getItem(key)) || {}; } catch { return {}; }
}
export function getSessionToken() { return session().token || ''; }
export function getSessionHandle() { return session().handle || ''; }
export function saveSession(handle, token) { sessionStorage.setItem(key, JSON.stringify({handle, token})); }
export function forgetSession() { sessionStorage.removeItem(key); }

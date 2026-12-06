// The signature covers reception of the public record by this instance.
export function canonicalJson(value) {
  function ordered(v) {
    if (Array.isArray(v)) return v.map(ordered);
    if (!v || typeof v !== "object") return v;
    return Object.fromEntries(
      Object.keys(v)
        .sort()
        .map((k) => [k, ordered(v[k])]),
    );
  }
  return JSON.stringify(ordered(value));
}
export async function fidelityHash(text) {
  const digest = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(text));
  return [...new Uint8Array(digest)].map((n) => n.toString(16).padStart(2, "0")).join("");
}
export const SIGNING_ALGORITHM = "ECDSA-P256-SHA256";
export function base64url(bytes) {
  return btoa(String.fromCharCode(...new Uint8Array(bytes)))
    .replace(/\//g, "_")
    .replace(/\+/g, "-")
    .replace(/=/g, "");
}
export async function verifyFidelityReceipt(receipt, key) {
  try {
    const { id, signature, ...payload } = receipt;
    if (
      key.algorithm !== SIGNING_ALGORITHM ||
      signature.algorithm !== key.algorithm ||
      signature.keyId !== key.keyId ||
      key.keyId !== (await fidelityHash(canonicalJson(key.jwk))) ||
      id !== (await fidelityHash(canonicalJson(payload)))
    )
      return false;
    const pub = await crypto.subtle.importKey("jwk", key.jwk, { name: "ECDSA", namedCurve: "P-256" }, false, [
      "verify",
    ]);
    const bytes = Uint8Array.from(atob(signature.value.replace(/_/g, "/").replace(/-/g, "+")), (c) =>
      c.charCodeAt(0),
    );
    return crypto.subtle.verify({ name: "ECDSA", hash: "SHA-256" }, pub, bytes, new TextEncoder().encode(id));
  } catch {
    return false;
  }
}

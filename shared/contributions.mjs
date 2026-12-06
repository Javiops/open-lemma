// The same JSON contract is used in the browser, the Worker and the Node CLI.
export const CONTRIBUTION_KINDS = Object.freeze([
  'problem', 'prior_work', 'attempt', 'formalization', 'equivalence', 'proof',
  'refutation', 'partial', 'lemma', 'edge', 'definition', 'review', 'challenge',
  'comment', 'vote',
]);
export const MAX_MANIFEST_BYTES = 256 * 1024;

const sourceRequired = new Set(['problem', 'prior_work', 'formalization']);
const leanRequired = new Set(['formalization', 'equivalence', 'proof', 'refutation', 'partial', 'lemma', 'edge', 'definition']);
const requiredFile = new Map([
  ['proof', 'Solution.lean'], ['refutation', 'Solution.lean'],
  ['formalization', 'Statement.lean'], ['equivalence', 'Equivalence.lean'],
]);
const encoder = new TextEncoder();
const controlCharacters = /[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f]/;

function checkObject(value, fields, label, errors) {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) {
    errors.push(label + ' must be a JSON object.');
    return false;
  }
  for (const key of Object.keys(value)) {
    if (!fields.includes(key)) errors.push(label + ' has an unsupported field: ' + key);
  }
  return true;
}

function checkText(value, label, limit, required, errors) {
  if (typeof value !== 'string') {
    errors.push(label + ' must be a string.');
  } else if (value.length > limit || (required && !value.trim()) || controlCharacters.test(value)) {
    errors.push(label + ' must contain ' + (required ? '1' : '0') + ' to ' + limit + ' characters of text.');
  }
}

// Input is a parsed JSON document. An empty error array certifies only its structure.
export function validateManifest(manifest) {
  const errors = [];
  if (!checkObject(manifest, ['schemaVersion', 'kind', 'title', 'summary', 'source', 'target', 'files', 'origin'], 'manifest', errors)) return errors;
  if (manifest.schemaVersion !== 1) errors.push('schemaVersion must be 1.');
  const kind = manifest.kind;
  if (Object.hasOwn(manifest, 'origin') && (kind !== 'problem' || !['source', 'original'].includes(manifest.origin))) {
    errors.push('origin is only valid for a problem and must be "source" or "original".');
  }
  if (!CONTRIBUTION_KINDS.includes(kind)) errors.push('Unknown contribution kind.');
  checkText(manifest.title, 'title', 160, true, errors);
  checkText(manifest.summary, 'summary', 8000, true, errors);
  checkText(manifest.target, 'target', 128, kind !== 'problem', errors);
  if (typeof manifest.target === 'string' && manifest.target && !/^[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}$/.test(manifest.target)) {
    errors.push('target must be a problem or contribution ID.');
  }

  if (checkObject(manifest.source, ['url', 'quote'], 'source', errors)) {
    const { url, quote } = manifest.source;
    const needsCitation = sourceRequired.has(kind) && !(kind === 'problem' && manifest.origin === 'original');
    checkText(url, 'source.url', 2048, needsCitation, errors);
    checkText(quote, 'source.quote', 8000, needsCitation, errors);
    if (typeof url === 'string' && url.length) {
      try {
        const parsed = new URL(url);
        if (!['https:', 'http:'].includes(parsed.protocol) || parsed.username || parsed.password || /\s/.test(url)) {
          errors.push('source.url must be an HTTP(S) URL without credentials or spaces.');
        }
      } catch {
        errors.push('source.url must be an absolute HTTP(S) URL.');
      }
    }
  }

  if (!Array.isArray(manifest.files) || manifest.files.length > 16) {
    errors.push('files must be an array of up to 16 Lean source files.');
  } else {
    const names = new Set();
    for (const [index, file] of manifest.files.entries()) {
      const field = 'files[' + index + ']';
      if (!checkObject(file, ['name', 'content'], field, errors)) continue;
      if (typeof file.name !== 'string' || !/^[A-Za-z][A-Za-z0-9_]{0,63}\.lean$/.test(file.name) || /[\r\n]/.test(file.name)) {
        errors.push(field + '.name must be a plain Lean module filename such as Solution.lean.');
      } else {
        const key = file.name.toLowerCase();
        if (names.has(key)) errors.push(field + '.name duplicates another filename.');
        names.add(key);
      }
      checkText(file.content, field + '.content', MAX_MANIFEST_BYTES, true, errors);
    }
    const filename = requiredFile.get(kind);
    if (filename && !manifest.files.some(file => file?.name === filename)) {
      errors.push(kind + ' requires ' + filename + '.');
    } else if (leanRequired.has(kind) && !manifest.files.length) {
      errors.push(kind + ' requires a Lean source file.');
    }
  }
  if (!errors.length && encoder.encode(JSON.stringify(manifest)).length > MAX_MANIFEST_BYTES) {
    errors.push('Manifest exceeds 256 KiB when encoded as UTF-8 JSON.');
  }
  return errors;
}

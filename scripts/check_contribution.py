#!/usr/bin/env python3
"""Check a contribution using the pinned Lean release on unprivileged Linux with bwrap.

python3 scripts/check_contribution.py manifest.json
python3 scripts/check_contribution.py manifest.json --prepare-only /tmp/new-directory

Print a JSON verdict. Exit 0 for a checked proof, 1 for an invalid submission,
and 2 for an infrastructure issue (retry later). Preparation alone never certifies a proof.
The pinned toolchain must be selected by lake. Mathlib cases need network access
for the trusted dependency setup and enough disk for the pinned Mathlib cache.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile

from ci_guard import BANNED_RE, module_of, strip_comments

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
SAFE_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]{0,63}\.lean")
PROBLEM_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,127}")
MODULE = re.compile(r"A[A-Za-z0-9_]{1,128}")
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
KERNELS = {"Lean default", "Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"}


class InvalidSubmission(Exception):
    pass


class InfrastructureError(Exception):
    pass


def verify_record(record, expected):
    # The Worker hashes JSON.stringify([author, recursivelySortedManifest]).
    # All schema keys are ASCII and the only number is integer schemaVersion.
    if not isinstance(record, dict) or not re.fullmatch(r"[a-f0-9]{64}", expected) or record.get("id") != expected:
        raise InfrastructureError("The Worker returned a different contribution ID.")
    if not isinstance(record.get("author"), str) or not isinstance(record.get("manifest"), dict):
        raise InfrastructureError("Missing authenticated author or immutable manifest.")
    try:
        payload = json.dumps([record["author"], record["manifest"]], sort_keys=True,
                             ensure_ascii=False, separators=(",", ":"), allow_nan=False).encode("utf-8")
    except (ValueError, UnicodeError) as exc:
        raise InfrastructureError("Unable to authenticate this record's encoding.") from exc
    if hashlib.sha256(payload).hexdigest() != expected:
        raise InfrastructureError("Manifest content and author do not match the dispatched ID.")


def load_submission(path, expected_id=None):
    if path.stat().st_size > 512 * 1024:
        error = InfrastructureError if expected_id else InvalidSubmission
        raise error("Contribution exceeds the checker size limit.")
    try:
        obj = json.loads(path.read_bytes())
    except (ValueError, UnicodeError) as exc:
        error = InfrastructureError if expected_id else InvalidSubmission
        raise error("Invalid submission JSON.") from exc
    if expected_id is not None:
        verify_record(obj, expected_id)
    data = obj.get("manifest", obj) if isinstance(obj, dict) else None
    if not isinstance(data, dict) or data.get("schemaVersion") != 1 or data.get("kind") not in ("proof", "refutation"):
        raise InvalidSubmission("Expected a version 1 proof or refutation.")
    target = data.get("target")
    if not isinstance(target, str) or not PROBLEM_ID.fullmatch(target):
        raise InvalidSubmission("Invalid canonical problem target.")
    module = next((name for name in (module_of(target), target)
                   if MODULE.fullmatch(name) and (LEAN / "Problems" / name / "Statement.lean").is_file()), None)
    if module is None:
        raise InvalidSubmission("No canonical Statement.lean exists for this target.")
    files = data.get("files")
    if not isinstance(files, list) or not 1 <= len(files) <= 16:
        raise InvalidSubmission("Expected one to sixteen Lean files.")
    sources = {}
    seen = set()
    for entry in files:
        if not isinstance(entry, dict):
            raise InvalidSubmission("Invalid file entry.")
        name, content = entry.get("name"), entry.get("content")
        if not isinstance(name, str) or not SAFE_NAME.fullmatch(name) or not isinstance(content, str) or not content.strip():
            raise InvalidSubmission("Invalid Lean filename or empty source.")
        if name.lower() in seen or name.lower() in {"statement.lean", "challenge.lean"}:
            raise InvalidSubmission("The package duplicates a filename or supplies a reserved module.")
        try:
            content.encode("utf-8")
        except UnicodeEncodeError as error:
            raise InvalidSubmission("Source must be valid UTF-8.") from error
        sources[name] = content
        seen.add(name.lower())
    if "Solution.lean" not in sources:
        raise InvalidSubmission("The package must contain Solution.lean.")
    return module, data["kind"], sources


def imports(source, path, permitted):
    clean = strip_comments(source)
    if BANNED_RE.search(clean):
        raise InvalidSubmission(f"{path} contains a command forbidden by ci_guard.")
    result = []
    # The pilot accepts one-line ordinary module imports. Reject other header
    # forms, including continued module lists, before any user code is built.
    in_header = True
    for line in clean.splitlines():
        stripped = line.strip()
        if not stripped or stripped == "module":
            continue
        if in_header and re.match(r"^(?:public[ \t]+)?import[ \t]+", stripped):
            modules = re.sub(r"^(?:public[ \t]+)?import[ \t]+", "", stripped).split()
            for dep in modules:
                if dep not in permitted and not re.fullmatch(r"Mathlib(?:\.[A-Za-z0-9_']+)*", dep):
                    raise InvalidSubmission(f"{path} imports a module outside this submission.")
            result.extend(modules)
            continue
        if re.search(r"\bimport\b", stripped) or (in_header and re.fullmatch(r"[A-Z][\w'.]*(?:\s+[A-Z][\w'.]*)*", stripped)):
            raise InvalidSubmission(f"Use one ordinary import line per group of modules in {path}.")
        in_header = False
    return result


def prepare(project, module, kind, sources):
    """Create the trusted base of a fresh project. The caller stages user code last."""
    if project.exists() and any(project.iterdir()):
        raise InfrastructureError("The checker requires an empty working directory.")
    project.mkdir(parents=True, exist_ok=True)
    prefix = f"Problems.{module}"
    canonical = LEAN / "Problems" / module / "Statement.lean"
    statement = canonical.read_bytes()
    allowed = {f"{prefix}.{Path(name).stem}" for name in sources} | {prefix + ".Statement"}
    deps = []
    for name, content in sources.items():
        deps.extend(imports(content, name, allowed))
    for header in re.findall(r"^\s*(?:public\s+)?import[ \t]+([^\r\n]+)", strip_comments(statement.decode("utf-8")), re.M):
        deps.extend(header.split())
    mathlib_roots = sorted({dep for dep in deps if dep == "Mathlib" or dep.startswith("Mathlib.")})
    if "Mathlib" in mathlib_roots:
        mathlib_roots = ["Mathlib"]
    package = project / "Problems" / module
    package.mkdir(parents=True)
    (package / "Statement.lean").write_bytes(statement)
    signature = "¬ statement" if kind == "refutation" else "statement"
    (package / "Challenge.lean").write_text(
        f"import {prefix}.Statement\nnamespace {prefix}\ntheorem solution : {signature} := by sorry\nend {prefix}\n",
        encoding="utf-8",
    )
    shutil.copyfile(LEAN / "lean-toolchain", project / "lean-toolchain")
    if mathlib_roots:
        for name in ("lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(LEAN / name, project / name)
    else:
        (project / "lakefile.toml").write_text('name = "problems"\n[[lean_lib]]\nname = "Problems"\nglobs = ["Problems.+"]\n')
        lock = json.loads((LEAN / "lake-manifest.json").read_bytes())
        lock["packages"] = []
        (project / "lake-manifest.json").write_text(json.dumps(lock))
    config = {"challenge_module": prefix + ".Challenge", "solution_module": prefix + ".Solution",
              "theorem_names": [prefix + ".solution"], "permitted_axioms": AXIOMS}
    (project / "comparator.json").write_text(json.dumps(config))
    return package, mathlib_roots, hashlib.sha256(statement).hexdigest()


def stage_sources(package, sources):
    for name, content in sources.items():
        (package / name).write_text(content, encoding="utf-8")


def judge(returncode, doc):
    if not isinstance(doc, dict) or doc.get("sandboxed") is not True:
        raise InfrastructureError("Comparator produced no sandboxed report.")
    report = doc.get("report", {})
    steps = ["resolve_dependencies", "build_challenge", "export_challenge", "build_solution",
             "export_solution", "compare_statements", "check_axioms"]
    def judgement(step):
        return report.get(step, {}).get("judgement")
    if returncode == 0 and doc.get("judgement") == "accepted":
        kernels = report.get("kernel_reports", {})
        if all(judgement(step) == "success" for step in steps) and set(kernels) == KERNELS and all(
            item.get("judgement") == "success" for item in kernels.values()
        ):
            return
        raise InfrastructureError("Comparator did not confirm every required check.")
    if returncode != 1 or doc.get("judgement") != "failure" or any(judgement(step) != "success" for step in steps[:3]):
        raise InfrastructureError("Could not build or export the trusted challenge.")
    for step in steps[3:]:
        if judgement(step) != "failure":
            continue
        detail = json.dumps(report[step].get("output", {}), ensure_ascii=False)
        if step == "build_solution" and re.search(r"(?:error: [^\n]*?\.lean:\d+:\d+:|\.lean:\d+:\d+: error:)", detail):
            raise InvalidSubmission("Lean rejected the submitted source. Reproduce with closedmath check --lean.")
        if step == "export_solution" and "not found in environment" in detail:
            raise InvalidSubmission("The submitted module does not export the expected solution theorem.")
        if step == "compare_statements" and re.search(r"do(?:es)? not match|don't match|not found in solution", detail, re.I):
            raise InvalidSubmission("The submitted theorem does not match the canonical goal.")
        if step == "check_axioms":
            raise InvalidSubmission("The submitted theorem uses an unapproved axiom.")
        raise InfrastructureError("The checker could not complete " + step + ".")
    # An external kernel can also fail because its binary, memory or disk is
    # unavailable. Never record a mathematical rejection from a generic exit.
    raise InfrastructureError("A kernel failed to confirm the export. Retry on a healthy runner.")


def limit_child():
    import resource
    # Bound CPU and single-file growth. CI caps real memory for the whole
    # process tree using a cgroup: some kernels reserve large virtual arenas.
    for key, maximum in ((resource.RLIMIT_CPU, 2400), (resource.RLIMIT_FSIZE, 2 << 30)):
        soft, hard = resource.getrlimit(key)
        limits = [n for n in (soft, hard, maximum) if n != resource.RLIM_INFINITY]
        bound = min(limits)
        resource.setrlimit(key, (bound, bound))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])


def run_command(args, project, env, seconds, stdout, stderr):
    process = subprocess.Popen(args, cwd=project, env=env, stdout=stdout, stderr=stderr, start_new_session=True,
                               preexec_fn=limit_child)
    try:
        return process.wait(timeout=seconds)
    except subprocess.TimeoutExpired as exc:
        os.killpg(process.pid, signal.SIGKILL)
        process.wait()
        raise InfrastructureError("Checker resource budget exceeded.") from exc


def check(project, module, kind, sources, prepare_only=False):
    package, mathlib, statement_hash = prepare(project, module, kind, sources)
    if prepare_only:
        stage_sources(package, sources)
        return "prepared", "Prepared an isolated comparator project."
    if sys.platform != "linux" or os.geteuid() == 0 or not shutil.which("bwrap"):
        raise InfrastructureError("Use unprivileged Linux with bubblewrap and enabled user namespaces.")
    env = {k: os.environ[k] for k in ("PATH", "HOME", "LANG", "ELAN_HOME") if k in os.environ}
    env["LEAN_NUM_THREADS"] = "2"
    lake = shutil.which("lake", path=env.get("PATH"))
    if not lake:
        raise InfrastructureError("The pinned Lean toolchain and Lake are required.")
    version = subprocess.run([lake, "--version"], cwd=project, env=env, capture_output=True, timeout=120)
    expected = (project / "lean-toolchain").read_text().strip().split(":v")[-1]
    if version.returncode or f"Lean version {expected})".encode() not in version.stdout:
        raise InfrastructureError("Lake must run with the pinned lean-toolchain release.")
    if mathlib:
        # The explicit get below only needs the modules this package imports.
        # Suppress the upstream post-update hook that otherwise fetches all of Mathlib.
        env["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
        # Only trusted metadata and canonical Lean exist here; client modules
        # are materialized after the cache tool has finished.
        if run_command([lake, "exe", "cache", "get", *mathlib], project, env, 1800, sys.stderr, sys.stderr):
            raise InfrastructureError("Failed to prepare pinned Mathlib dependencies.")
    stage_sources(package, sources)
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        code = run_command([lake, "comparator", "--paranoid", "--json"], project, env, 2700, output, errors)
        output.seek(0)
        raw = output.read(12 * 1024 * 1024 + 1)
        if len(raw) > 12 * 1024 * 1024:
            raise InfrastructureError("Comparator report exceeds the diagnostic budget.")
        try:
            report = json.loads(raw)
        except (ValueError, UnicodeError) as exc:
            raise InfrastructureError("Comparator failed to produce a complete JSON report.") from exc
    judge(code, report)
    return "checked", f"All kernels verified {kind} of {module}.statement. Statement SHA-256 {statement_hash}."


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--expected-id", help="Verify the Worker record against the dispatched content ID.")
    parser.add_argument("--prepare-only", type=Path, metavar="EMPTY_DIR")
    args = parser.parse_args()
    try:
        module, kind, sources = load_submission(args.manifest, args.expected_id)
        with tempfile.TemporaryDirectory(prefix="closedmath-check-") as tmp:
            status, message = check(args.prepare_only or Path(tmp), module, kind, sources,
                                    prepare_only=args.prepare_only is not None)
        code = 0
    except InvalidSubmission as exc:
        status, message, code = "failed", str(exc), 1
    except (InfrastructureError, OSError, subprocess.SubprocessError) as exc:
        status, message, code = "unavailable", str(exc), 2
    print(json.dumps({"status": status, "message": message}))
    return code


if __name__ == "__main__":
    sys.exit(main())

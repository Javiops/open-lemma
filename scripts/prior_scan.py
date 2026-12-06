#!/usr/bin/env python3
"""Records of prior work on catalogue papers, from other public repositories.

  python3 scripts/prior_scan.py [--clone | <path to a trureturing checkout>]

Writes prior-records.json at the repository root: for each arXiv id or OEIS A-number that the
Omega Institute repository (the-omega-institute/trureturing) has a problem file on, the title of
that file, its triage and its URL. Entries of prior-extra.json (kept by hand) are merged in.

A record means "someone published work on this paper". It does not say which problem of the
paper it covers, or that the work is correct. The site shows it as a warning on open problems,
and ci_guard.py refuses a solution to such a problem until a maintainer has compared the two.
With --clone the script fetches only the Problems/ folder. If that fails it keeps the file as is.
"""
import json, re, subprocess, sys, tempfile
from datetime import date
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "prior-records.json"
REPO = "https://github.com/the-omega-institute/trureturing"
ARXIV = re.compile(r"(?:arXiv[.:/ ]*|arxiv\.org/(?:abs|html|pdf)/)(\d{4}\.\d{4,5})", re.I)
OEIS = re.compile(r"\bA\d{6}\b")


def scan(repo: Path) -> dict:
    papers = {}
    for f in sorted((repo / "Problems").glob("*.md")):
        text = f.read_text(encoding="utf-8", errors="ignore")
        # the front matter names the paper; the first lines of the body name it again
        end = text.find("\n---", 4)
        head = text[: (end if end > 0 else 0) + 2500]
        triage = re.search(r"^triage:\s*(\S+)", head, re.M)
        title = re.search(r"^#\s+(.+)$", text, re.M)
        rec = {"source": "Omega Institute (trureturing)", "title": (title.group(1).strip() if title else f.stem)[:160],
               "triage": triage.group(1) if triage else "", "url": f"{REPO}/blob/main/Problems/{f.name}"}
        keys = set(ARXIV.findall(head)) | {"oeis-" + a for a in OEIS.findall(head)}
        for k in keys:
            papers.setdefault(k, []).append(rec)
    return papers


def main() -> int:
    arg = sys.argv[1] if len(sys.argv) > 1 else "--clone"
    try:
        if arg == "--clone":
            with tempfile.TemporaryDirectory() as tmp:
                run = lambda *a: subprocess.run(a, cwd=tmp, check=True, capture_output=True, timeout=600)
                run("git", "clone", "--depth", "1", "--filter=blob:none", "--sparse", REPO, "r")
                subprocess.run(["git", "sparse-checkout", "set", "Problems"], cwd=Path(tmp) / "r", check=True, capture_output=True, timeout=600)
                papers = scan(Path(tmp) / "r")
        else:
            papers = scan(Path(arg))
    except Exception as e:  # network or layout change: keep the last snapshot
        print(f"prior_scan: could not scan ({e}); keeping {OUT.name}", file=sys.stderr)
        return 0
    if len(papers) < 100:
        print("prior_scan: too few records, the layout may have changed; keeping the old file", file=sys.stderr)
        return 0
    extra = ROOT / "prior-extra.json"
    if extra.exists():
        for k, recs in json.loads(extra.read_text(encoding="utf-8")).get("papers", {}).items():
            papers.setdefault(k, []).extend(recs)
    old = json.loads(OUT.read_text(encoding="utf-8")) if OUT.exists() else {}
    data = {"generated": date.today().isoformat(), "cleared": old.get("cleared", []),
            "papers": {k: papers[k] for k in sorted(papers)}}
    OUT.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(f"prior_scan: {len(papers)} papers with a record")
    return 0


if __name__ == "__main__":
    sys.exit(main())

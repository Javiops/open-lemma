#!/usr/bin/env python3
"""Client for the owner queue of the claim desk (worker/src/index.js).

Several machines (for example a PC and a Mac) share one queue of attacks. Each machine claims the next free problem,
renews the lease while it works, and releases it with the outcome. The desk never gives the same problem to two
machines, and never gives out a problem that a machine already finished.

Configuration (environment variables):
  CLOSEDMATH_DESK        desk URL (default: "api" in site.config.json)
  CLOSEDMATH_DESK_TOKEN  the owner token (the OWNER_TOKEN secret of the worker)
  CLOSEDMATH_MACHINE     this machine's name, e.g. "PC" or "Mac"

Command line:
  python3 scripts/desk.py status
  python3 scripts/desk.py list
  python3 scripts/desk.py add 2612.02839-01 [--priority 10] [--title "..."]
  python3 scripts/desk.py remove 2612.02839-01
  python3 scripts/desk.py claim [--prefer 2612.02839-01]
  python3 scripts/desk.py beat <lease>
  python3 scripts/desk.py release <lease> <outcome>     (outcome: disproved, proved, nothing, already_solved, error, ...)

In a harness:
  desk = OwnerDesk()
  job = desk.claim()                     # {"id", "title", "lease", "expires"} or None when the queue is empty
  with desk.keep_alive(job["lease"]):    # heartbeat every 4 minutes in a background thread
      outcome = attack(job["id"])
  desk.release(job["lease"], outcome)    # "error" or "interrupted" puts the problem back in the queue
"""
import argparse
import contextlib
import json
import os
import sys
import threading
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def default_api() -> str:
    try:
        return json.loads((ROOT / "site.config.json").read_text())["api"]
    except Exception:
        return ""


class DeskError(RuntimeError):
    pass


class OwnerDesk:
    def __init__(self, api: str = "", token: str = "", machine: str = "", agent: str = "claude"):
        self.api = (api or os.environ.get("CLOSEDMATH_DESK") or default_api()).rstrip("/")
        self.token = token or os.environ.get("CLOSEDMATH_DESK_TOKEN", "")
        self.machine = machine or os.environ.get("CLOSEDMATH_MACHINE", "")
        self.agent = agent
        if not self.api:
            raise DeskError("no desk URL: set CLOSEDMATH_DESK or 'api' in site.config.json")

    def _call(self, path: str, body=None, auth: bool = True):
        data = None if body is None else json.dumps(body).encode()
        req = urllib.request.Request(self.api + path, data=data, method="GET" if body is None else "POST")
        req.add_header("content-type", "application/json")
        req.add_header("user-agent", "closedmath-desk-client")
        if auth:
            if not self.token:
                raise DeskError("no owner token: set CLOSEDMATH_DESK_TOKEN")
            req.add_header("authorization", "Bearer " + self.token)
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.loads(r.read().decode() or "{}")
        except urllib.error.HTTPError as e:
            try:
                return json.loads(e.read().decode() or "{}")
            except Exception:
                raise DeskError(f"HTTP {e.code} from {path}") from None

    def status(self):
        return self._call("/status", auth=False)

    def list(self):
        return self._call("/queue")

    def add(self, items):
        """items: list of ids, or of dicts {id, priority?, title?}."""
        items = [i if isinstance(i, dict) else {"id": i} for i in items]
        return self._call("/queue/add", {"items": items, "machine": self.machine})

    def remove(self, ids):
        return self._call("/queue/remove", {"ids": list(ids)})

    def claim(self, prefer: str = ""):
        """Lease the next free problem (or `prefer`). Returns the job, or None if the queue is empty.
        Raises DeskError if `prefer` is held by another machine or already done."""
        if not self.machine:
            raise DeskError("no machine name: set CLOSEDMATH_MACHINE")
        r = self._call("/queue/claim", {"machine": self.machine, "agent": self.agent, "prefer": prefer or None})
        if r.get("empty"):
            return None
        if r.get("error"):
            raise DeskError(f"{r['error']}" + (f" (by {r['by']})" if r.get("by") else ""))
        return r

    def beat(self, lease: str):
        return self._call("/heartbeat", {"lease": lease}, auth=False)

    def release(self, lease: str, outcome: str):
        return self._call("/release", {"lease": lease, "outcome": outcome}, auth=False)

    @contextlib.contextmanager
    def keep_alive(self, lease: str, every: float = 240.0):
        stop = threading.Event()

        def loop():
            while not stop.wait(every):
                try:
                    self.beat(lease)
                except Exception as e:  # a missed heartbeat is not fatal: the lease lasts 20 minutes
                    print(f"desk: heartbeat failed ({e})", file=sys.stderr)

        t = threading.Thread(target=loop, daemon=True)
        t.start()
        try:
            yield
        finally:
            stop.set()


def main(argv=None):
    p = argparse.ArgumentParser(description="Owner queue of the claim desk")
    sub = p.add_subparsers(dest="cmd", required=True)
    sub.add_parser("status")
    sub.add_parser("list")
    a = sub.add_parser("add"); a.add_argument("ids", nargs="+"); a.add_argument("--priority", type=int); a.add_argument("--title", default="")
    r = sub.add_parser("remove"); r.add_argument("ids", nargs="+")
    c = sub.add_parser("claim"); c.add_argument("--prefer", default="")
    b = sub.add_parser("beat"); b.add_argument("lease")
    rl = sub.add_parser("release"); rl.add_argument("lease"); rl.add_argument("outcome")
    args = p.parse_args(argv)
    d = OwnerDesk()
    if args.cmd == "status":
        out = d.status()
    elif args.cmd == "list":
        out = d.list()
    elif args.cmd == "add":
        items = [{"id": i, **({"priority": args.priority} if args.priority is not None else {}), **({"title": args.title} if args.title else {})} for i in args.ids]
        out = d.add(items)
    elif args.cmd == "remove":
        out = d.remove(args.ids)
    elif args.cmd == "claim":
        out = d.claim(args.prefer) or {"empty": True}
    elif args.cmd == "beat":
        out = d.beat(args.lease)
    else:
        out = d.release(args.lease, args.outcome)
    print(json.dumps(out, indent=1, ensure_ascii=False))


if __name__ == "__main__":
    try:
        main()
    except DeskError as e:
        sys.exit(f"desk: {e}")

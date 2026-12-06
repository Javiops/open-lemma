"""Serve the built site and its local contribution API on one loopback origin."""
import argparse
import http.client
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
from urllib.parse import urlsplit


DIST = Path(__file__).resolve().parent / "dist"
IDENTIFIER = r"[a-zA-Z0-9][a-zA-Z0-9._-]{0,127}"
AUDIT_JOB = r"[a-f0-9]{8}(?:-[a-f0-9]{4}){3}-[a-f0-9]{12}"
READ = re.compile(rf"/v1/(?:fidelity/(?:key|jobs/{AUDIT_JOB}|receipts(?:/[a-f0-9]{{64}})?)|library(?:/lean-[a-f0-9]{{64}})?|matches(?:/[a-f0-9-]{{36}})?|match-entities(?:/[a-zA-Z0-9][a-zA-Z0-9._-]{{0,159}})?|contributions(?:/[a-f0-9]{{64}})?|problems(?:/{IDENTIFIER}(?:/activity)?)?|work|graph|accounts/me)")
WRITE = re.compile(rf"/v1/(?:fidelity/jobs(?:/{AUDIT_JOB}/receipt)?|matches|contributions|accounts(?:/rotate)?|problems/{IDENTIFIER}/(?:vote|follow|participation|relations))")
MAX_BODY = 256 * 1024


class PilotHandler(SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(DIST), **kwargs)

    def json_error(self, status, message):
        body = json.dumps({"error": message}).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def proxy(self):
        parts = urlsplit(self.path)
        routes = WRITE if self.command == "POST" else READ
        if parts.netloc or not routes.fullmatch(parts.path):
            return self.json_error(404, "Unknown local API route")
        body = None
        headers = {name: self.headers[name] for name in ("Authorization",) if name in self.headers}
        if self.command == "POST":
            try:
                size = int(self.headers["Content-Length"])
            except (TypeError, ValueError):
                return self.json_error(411, "Content-Length is required")
            if size < 0 or size > MAX_BODY:
                return self.json_error(413, "Submission exceeds the size limit")
            body = self.rfile.read(size)
            for name in ("Content-Type", "Idempotency-Key"):
                if name in self.headers:
                    headers[name] = self.headers[name]
        conn = http.client.HTTPConnection("127.0.0.1", self.server.worker_port, timeout=30)
        try:
            conn.request(self.command, self.path, body, headers)
            upstream = conn.getresponse()
            data = upstream.read()
        except (OSError, http.client.HTTPException):
            return self.json_error(502, "The local ClosedMath Worker is unavailable")
        finally:
            conn.close()
        self.send_response(upstream.status)
        self.send_header("Content-Type", upstream.getheader("Content-Type", "application/json"))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        if urlsplit(self.path).path.startswith("/v1/"):
            return self.proxy()
        return super().do_GET()

    do_POST = proxy


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=4173)
    parser.add_argument("--worker-port", type=int, default=8892)
    args = parser.parse_args()
    if not (DIST / "contribute" / "index.html").is_file():
        parser.exit(1, "Build the site first with npm run build in site/.\n")
    with ThreadingHTTPServer(("127.0.0.1", args.port), PilotHandler) as server:
        server.worker_port = args.worker_port
        print(f"ClosedMath local platform: http://127.0.0.1:{server.server_port}/", flush=True)
        server.serve_forever()

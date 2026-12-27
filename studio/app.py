"""Loopback-only desktop launcher. One random capability per launch."""

import json
import os
import secrets
import sqlite3
import subprocess
import sys
import threading
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from service import connect, execute

PRODUCT = "MiniMarket"
HOME = Path(os.getenv("STUDIO_HOME") or Path.home() / "BusinessStudio")
ASSETS = Path(__file__).resolve().parent
BIN = Path(sys.executable).parent if getattr(sys, "frozen", False) else ASSETS.parent
TOKEN = secrets.token_urlsafe(32)
SESSION = {}
LOCK = threading.Lock()
EXPIRES = 0


def run_console():
    exe = BIN / (PRODUCT + (".exe" if os.name == "nt" else ""))
    if not exe.is_file():
        raise ValueError("Build the C console first or place it next to Studio.")
    subprocess.Popen(
        [str(exe)], cwd=BIN, creationflags=getattr(subprocess, "CREATE_NEW_CONSOLE", 0)
    ) if os.name == "nt" else subprocess.Popen(
        ["x-terminal-emulator", "-e", str(exe)], cwd=BIN
    )


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self, data, status=200, kind="application/json"):
        if not isinstance(data, bytes):
            data = json.dumps(data).encode()
        self.send_response(status)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; img-src data: 'self'; style-src 'self' 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
        )
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        files = {
            "/": ("index.html", "text/html"),
            "/app.js": ("app.js", "application/javascript"),
            "/style.css": ("style.css", "text/css"),
        }
        if self.path not in files:
            return self.reply({}, 404)
        f, mime = files[self.path]
        self.reply(
            (ASSETS / f).read_bytes().replace(b"__PRODUCT__", PRODUCT.encode()),
            kind=mime,
        )

    def do_POST(self):
        with LOCK:
            self.process()

    def process(self):
        global EXPIRES
        if (
            self.path != "/api"
            or self.headers.get("Host") != self.server.host
            or self.headers.get("Origin") != "http://" + self.server.host
            or not secrets.compare_digest(self.headers.get("X-Studio", ""), TOKEN)
        ):
            return self.reply({"error": "Reopen Studio from the launcher."}, 403)
        try:
            n = int(self.headers["Content-Length"])
            if not 0 < n <= 200000:
                raise ValueError("Invalid request size")
            p = json.loads(self.rfile.read(n))
            if time.monotonic() > EXPIRES:
                SESSION.clear()
            if p["op"] == "revision":
                # Background activity must never extend an idle session.
                return self.reply(execute(self.server.db, SESSION, p))
            EXPIRES = time.monotonic() + 1800
            if p["op"] == "close":
                self.reply({})
                threading.Thread(target=self.server.shutdown, daemon=True).start()
                return
            if p["op"] == "console":
                run_console()
                return self.reply({})
            state = SESSION.copy()
            with self.server.db:
                self.server.db.execute("BEGIN IMMEDIATE")
                out = execute(self.server.db, state, p)
            SESSION.clear()
            SESSION.update(state)
            self.reply(out)
        except (
            ValueError,
            KeyError,
            TypeError,
            IndexError,
            AttributeError,
            OverflowError,
        ) as e:
            self.reply(
                {
                    "error": str(e)
                    if type(e) == ValueError
                    else "Check the form or refresh the window."
                },
                400,
            )
        except (sqlite3.Error, OSError):
            self.reply(
                {"error": "Unable to access the local files or application."}, 500
            )


def main():
    HOME.mkdir(mode=0o700, parents=True, exist_ok=True)
    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as http:
        http.host = "127.0.0.1:" + str(http.server_port)
        http.db = connect(HOME / "business.sqlite")
        url = "http://" + http.host + "/#" + TOKEN
        print(
            "Business Studio   /   Keep this window open while working.\n" + url,
            flush=True,
        )
        if "--test" not in sys.argv:
            webbrowser.open(url)
        try:
            http.serve_forever()
        finally:
            http.db.close()


if __name__ == "__main__":
    main()

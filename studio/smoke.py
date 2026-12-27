"""Test the packaged launcher without opening a browser or touching real records."""

import json
import os
import subprocess
import sys
import tempfile
import urllib.request


def main():
    with tempfile.TemporaryDirectory() as root:
        proc = subprocess.Popen(
            [sys.argv[1], "--test"],
            env=dict(os.environ, STUDIO_HOME=root),
            stdout=subprocess.PIPE,
            text=True,
        )
        try:
            proc.stdout.readline()
            url, key = proc.stdout.readline().strip().split("/#")

            def send(op, **p):
                req = urllib.request.Request(
                    url + "/api",
                    json.dumps(dict(op=op, **p)).encode(),
                    headers={
                        "X-Studio": key,
                        "Origin": url,
                        "Content-Type": "application/json",
                    },
                )
                return json.load(urllib.request.urlopen(req, timeout=10))

            assert b"Business Studio" in urllib.request.urlopen(url).read()
            send("register", user="test", password="ephemeral account")
            d = send("sample")
            assert len(d["data"]["items"]) == 8
            sale = send(
                "checkout",
                firm=d["firm"],
                version=d["version"],
                cart={"1001": 1},
                paid="10",
            )
            assert send("revision")["version"] == d["version"] + 1
            assert sale["data"]["ledger"][-1]["receipt"] == sale["data"]["receipts"][-1]["id"]
            send("close")
            assert proc.wait(timeout=15) == 0
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


if __name__ == "__main__":
    main()

"""Opt-in encrypted snapshots. Only a public Supabase client key ships."""

import base64
import hashlib
import json
import os
import urllib.error
import urllib.request

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

URL = "https://zyylhixqzjibvlnpjije.supabase.co"
KEY = "sb_publishable_HIC7p08wB11wlmfFiH4-Jw__y9iUQUV"


def request(path, method, body=None, token=None):
    headers = {
        "apikey": KEY,
        "Content-Type": "application/json",
        "Prefer": "return=representation",
    }
    if token:
        headers["Authorization"] = "Bearer " + token
    req = urllib.request.Request(
        URL + path,
        None if body is None else json.dumps(body).encode(),
        headers,
        method=method,
    )
    try:
        with urllib.request.urlopen(req, timeout=15) as f:
            return json.loads(f.read() or "null")
    except urllib.error.HTTPError as ex:
        raise ValueError(
            {
                409: "This slot already exists. Restore it first or use a new slot.",
                429: "Rate limit. Wait before retrying.",
                400: "Check email, password and email verification.",
                401: "Sign in to the cloud again.",
            }.get(ex.code, "Cloud access failed. Local records retained.")
        ) from None
    except OSError:
        raise ValueError("Cloud unavailable. Local records retained.") from None


def login(p, create=False):
    data = {"email": p["email"].strip(), "password": p["password"]}
    if len(data["password"]) < 12:
        raise ValueError("Use at least 12 password characters")
    return request(
        "/auth/v1/" + ("signup" if create else "token?grant_type=password"),
        "POST",
        data,
    )


def key(secret, salt):
    if len(secret) < 12:
        raise ValueError("Use a separate passphrase of 12 or more characters")
    return hashlib.pbkdf2_hmac("sha256", secret.encode(), salt, 600000, 32)


def seal(doc, secret, aad):
    salt = os.urandom(16)
    iv = os.urandom(12)
    ct = AESGCM(key(secret, salt)).encrypt(
        iv, json.dumps(doc, ensure_ascii=False, separators=(",", ":")).encode(), aad
    )
    payload = base64.b64encode(salt + iv + ct).decode()
    if len(payload) > 2500000:
        raise ValueError("Snapshot too large. Limit is 2.5 MB after encryption.")
    return payload


def unseal(payload, secret, aad):
    raw = base64.b64decode(payload)
    try:
        return json.loads(
            AESGCM(key(secret, raw[:16])).decrypt(raw[16:28], raw[28:], aad)
        )
    except InvalidTag:
        raise ValueError("Wrong passphrase or damaged snapshot") from None


def vault(login, slot, secret, doc=None, revision=0):
    token, uid = login
    path = "/rest/v1/studio_vault"
    query = f"?slot=eq.{slot}"

    def context(v):
        return f"studio1/{uid}/{slot}/{v}".encode()

    if doc is None:
        rows = request(path + query, "GET", token=token)
        if not rows:
            raise ValueError("No snapshot in this slot")
        row = rows[0]
        return unseal(row["payload"], secret, context(row["version"])), row["version"]
    payload = seal(doc, secret, context(revision + 1))
    if revision:
        result = request(
            path + query + f"&version=eq.{revision}",
            "PATCH",
            dict(payload=payload, version=revision + 1),
            token,
        )
    else:
        result = request(path, "POST", dict(slot=slot, payload=payload), token)
    if not result:
        raise ValueError(
            "Another device synced first. Restore as a new copy to review changes."
        )
    return revision + 1

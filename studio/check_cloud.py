"""Read-only smoke check. No registrations or business data."""

import json
import urllib.error
import urllib.request

import cloud


def get(path):
    return urllib.request.urlopen(
        urllib.request.Request(cloud.URL + path, headers={"apikey": cloud.KEY}),
        timeout=15,
    )


settings = json.load(get("/auth/v1/settings"))
assert settings["external"]["email"] and not settings["disable_signup"]
print("Email signup enabled. Auto confirm:", settings.get("mailer_autoconfirm"))
try:
    get("/rest/v1/studio_vault?select=slot&limit=0")
except urllib.error.HTTPError as e:
    assert e.code in [401, 403], e.code
    print("Anonymous reads denied.")
else:
    raise AssertionError("Unexpected anonymous access")

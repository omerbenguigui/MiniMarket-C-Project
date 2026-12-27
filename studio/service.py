import hashlib
import json
import os
import secrets
import sqlite3
from datetime import date, datetime, timedelta, timezone

import cloud
from domain import empty, month_shift, num, perform, require, text
from native import trend


def connect(path):
    db = sqlite3.connect(path, timeout=8, check_same_thread=False)
    db.execute("PRAGMA foreign_keys=ON")
    db.executescript("""
 CREATE TABLE IF NOT EXISTS users(name TEXT PRIMARY KEY,salt BLOB NOT NULL,digest BLOB NOT NULL);
 CREATE TABLE IF NOT EXISTS firms(id INTEGER PRIMARY KEY,name TEXT NOT NULL,doc TEXT NOT NULL,version INTEGER DEFAULT 0);
 CREATE TABLE IF NOT EXISTS roles(firm INTEGER REFERENCES firms, user TEXT REFERENCES users,role TEXT NOT NULL,PRIMARY KEY(firm,user));
 CREATE TABLE IF NOT EXISTS sync(firm INTEGER REFERENCES firms,uid TEXT,slot INTEGER,version INTEGER,PRIMARY KEY(firm,uid,slot));
 """)
    return db


def create(db, user, name, doc):
    i = db.execute(
        "INSERT INTO firms(name,doc) VALUES(?,?)", (text(name), json.dumps(doc))
    ).lastrowid
    db.execute("INSERT INTO roles VALUES(?,?,?)", (i, user, "Owner"))
    return i


def log(s, user, op, detail):
    s["audit"].append(
        dict(
            time=datetime.now(timezone.utc).isoformat(timespec="seconds"),
            user=user,
            action=op,
            details=detail,
        )
    )


def populate(today):
    s = empty()

    def add(a, **p):
        perform(s, a, p, today)

    add("branch", name="Riverside")
    for i, (name, icon, price, cost) in enumerate(
        [
            ("Whole milk", "Milk", 8, 6),
            ("Country loaf", "Bread", 9, 5),
            ("Strawberries", "Fruit", 28, 20),
            ("Earl Grey", "Tea", 14, 7),
            ("Espresso roast", "Coffee", 42, 26),
            ("Garden greens", "Vegetables", 12, 6),
            ("Olive oil", "Pantry", 35, 23),
            ("Iced coffee", "Coffee", 16, 7),
        ]
    ):
        add(
            "item",
            code=str(1001 + i),
            name=name,
            icon=icon,
            price=price,
            cost=cost,
            qty=200,
            expiry=(date.fromisoformat(today) + timedelta(days=2)).isoformat()
            if i == 2
            else "",
        )
    add("member", name="Jamie")
    add("supplier", name="West Farm")
    add("supplier", name="Hill Foods")
    for supplier, cost, days in [("West Farm", 18, 3), ("Hill Foods", 19, 1)]:
        add("quote", supplier=supplier, code="1003", cost=cost, days=days)
    add("promo", code="1002", price=9, threshold=1, percent=0, pair=True)
    add("coupon", name="WELCOME", percent=10, until="2099-12-31")
    for i in range(34, 0, -1):
        dt = (date.fromisoformat(today) - timedelta(days=i)).isoformat()
        perform(
            s,
            "checkout",
            dict(cart={"1001": i % 4 + 1, "1004": 1, "1003": i % 3 + 1}, paid=500),
            dt,
        )
    for i in range(6):
        m = month_shift(today[:7], -i)
        add(
            "entry",
            date=m + "-01",
            kind="Income",
            name="Catering",
            amount=[9200, 8400, 7600, 8300, 6800, 7000][i],
        )
        add(
            "entry",
            date=m + "-01",
            kind="Expense",
            name="Utilities",
            amount=1100 + i * 43,
        )
        add(
            "shift",
            date=m + "-01",
            name="Alex",
            role="Barista",
            hours=8,
            extra=2,
            premium=150,
            rate=35,
            bonus=50,
        )
    add("fixed", name="Lease", month=month_shift(today[:7], -5), amount=2700, months=6)
    add("goal", month=today[:7], goal=6500, limit=5500)
    add(
        "entry", kind="Receivable", name="Oak Studio", amount=660, date=today, due=today
    )
    log(s, "Demo", "Created", "Sample entries and receipts")
    return s


finance = {"entry", "settle", "goal", "shift", "fixed"}
staff = {"checkout", "quote_sale", "member", "stocktake"}


def analytics(s, m, today):
    require(month_shift(m, 0) == m and 1901 <= int(m[:4]) <= 2198, "Invalid month")

    def totals(k):
        rows = [r for r in s["ledger"] if r["date"].startswith(k)]
        income = sum(
            r["net"]
            for r in rows
            if r["kind"] in ("Sale", "Income", "Receivable", "Refund")
        )
        net = sum(r["net"] for r in rows)
        return dict(
            period=k,
            income=income,
            cost=income - net,
            net=net,
            cash=sum(r["cash"] for r in rows),
        )

    periods = [totals(month_shift(m, -i)) for i in range(5, -1, -1)]
    nextmonth = {
        f: trend(*(p[f] for p in periods[-3:][::-1])) for f in ("income", "cost")
    }
    return dict(
        series=periods,
        prior=totals(month_shift(m, -12)),
        annual=totals(m[:4]),
        previousYear=totals(str(int(m[:4]) - 1)),
        forecast=nextmonth,
    )


def predict(s, today):
    base = date.fromisoformat(today)
    # Missing sale days count as zero within observed history.
    observations = {}
    for r in s["receipts"]:
        dt = date.fromisoformat(r["date"])
        for l in r["lines"]:
            daily = observations.setdefault(l["code"], {})
            daily[dt] = daily.get(dt, 0) + l["qty"] - l["returned"]
    result = []
    for code, item in s["items"].items():
        sales = observations.get(code, {})
        if not sales:
            continue
        span = min(364, max(1, (base - min(sales)).days + 1))
        dates = [base - timedelta(days=i) for i in range(span)]

        def avg(ds):
            return sum(sales.get(d, 0) for d in ds) / len(ds) if ds else 0

        mean = avg(dates)
        tomorrow = []
        for i in range(1, 8):
            future = base + timedelta(days=i)
            weekdays = [d for d in dates if d.weekday() == future.weekday()]
            season = [d for d in dates if (d.month - 1) // 3 == (future.month - 1) // 3]
            estimate = (
                0.45 * avg(dates[:28])
                + 0.35 * (avg(weekdays) if weekdays else mean)
                + 0.2 * (avg(season) if season else mean)
            )
            tomorrow.append(
                round(estimate * s["holidays"].get(future.isoformat(), 100) / 100, 1)
            )
        stock = sum(
            l["qty"]
            for l in s["lots"]
            if l["code"] == code and (not l["expiry"] or l["expiry"] >= today)
        )
        result.append(
            dict(
                product=item["name"],
                observed=span,
                stock=stock,
                week=tomorrow,
                total=round(sum(tomorrow), 1),
            )
        )
    return result


def execute(db, session, p, today=None):
    today = today or date.today().isoformat()
    op = p["op"]
    if op == "logout":
        session.clear()
        return {}
    if op in ("register", "login"):
        user = text(p["user"], 40).casefold()
        password = p["password"]
        require(10 <= len(password) <= 256, "Password must contain 10–256 characters")
        row = db.execute(
            "SELECT salt,digest FROM users WHERE name=?", (user,)
        ).fetchone()
        salt = row[0] if row else os.urandom(16)
        digest = hashlib.pbkdf2_hmac("sha256", password.encode(), salt, 600000)
        if op == "register":
            require(not row, "Username already taken")
            db.execute("INSERT INTO users VALUES(?,?,?)", (user, salt, digest))
        else:
            require(
                row and secrets.compare_digest(row[1], digest),
                "Incorrect username or password",
            )
        session.clear()
        session["user"] = user
    user = session.get("user")
    if not user:
        return {}
    if op == "revision":
        row = db.execute(
            "SELECT f.version,r.role FROM roles r JOIN firms f ON f.id=r.firm WHERE r.user=? AND f.id=?",
            (user, session.get("firm")),
        ).fetchone()
        return (
            dict(user=user, firm=session.get("firm"), version=row[0], role=row[1])
            if row
            else {}
        )
    if op == "cloudLogin" or op == "cloudRegister":
        r = cloud.login(p, op == "cloudRegister")
        if not r.get("access_token"):
            return {"notice": "Check your email to verify the address, then sign in."}
        session["cloud"] = (r["access_token"], r["user"]["id"])
    if op == "cloudLogout":
        session.pop("cloud", None)
    if op in ("create", "sample"):
        s = populate(today) if op == "sample" else empty()
        log(s, user, op, "New business")
        session["firm"] = create(
            db, user, "Cedar Market" if op == "sample" else p["name"], s
        )
    if op == "restore":
        require(session.get("cloud"), "Sign in online first")
        slot = num(p["slot"], 1, 20)
        bundle, v = cloud.vault(session["cloud"], slot, p["secret"])
        s = bundle["data"]
        require(set(s) == set(empty()), "Incompatible snapshot")
        log(s, user, op, f"Slot {slot}, version {v}")
        session["firm"] = create(db, user, bundle["name"][:49] + " (restored)", s)
        db.execute(
            "INSERT INTO sync VALUES(?,?,?,?)",
            (session["firm"], session["cloud"][1], slot, v),
        )
    firms = [
        dict(id=r[0], name=r[1], role=r[2])
        for r in db.execute(
            "SELECT f.id,f.name,r.role FROM firms f JOIN roles r ON f.id=r.firm WHERE r.user=? ORDER BY f.id",
            (user,),
        )
    ]
    base = dict(user=user, firms=firms, today=today, cloud=bool(session.get("cloud")))
    if not firms:
        return base
    if op == "switch":
        session["firm"] = num(p["id"], 1)
    firm = session.get("firm", firms[0]["id"])
    meta = next((x for x in firms if x["id"] == firm), None)
    if not meta:
        session.pop("firm", None)
        raise ValueError("Access changed. Refresh.")
    session["firm"] = firm
    role = meta["role"]
    raw, v = db.execute("SELECT doc,version FROM firms WHERE id=?", (firm,)).fetchone()
    s = json.loads(raw)
    if op not in (
        "create",
        "sample",
        "switch",
        "login",
        "register",
        "view",
        "cloudLogin",
        "cloudLogout",
        "cloudRegister",
        "restore",
    ):
        require(
            p.get("firm") == firm and p.get("version") == v,
            "Records changed. Refresh before continuing.",
        )
        require(
            role == "Owner"
            or (role == "Accountant" and op in finance)
            or (role == "Employee" and op in staff),
            "Owner permission required",
        )
        detail = {
            k: val
            for k, val in p.items()
            if k
            not in (
                "op",
                "version",
                "firm",
                "picture",
                "secret",
                "password",
                "email",
                "monthView",
            )
        }
        if op == "access":
            target = text(p["name"], 40).casefold()
            new = p["role"]
            require(
                target != user and new in ("Employee", "Accountant", "Remove"),
                "Invalid role",
            )
            require(
                db.execute("SELECT 1 FROM users WHERE name=?", (target,)).fetchone(),
                "Register that user locally first",
            )
            db.execute("DELETE FROM roles WHERE firm=? AND user=?", (firm, target))
            if new != "Remove":
                db.execute("INSERT INTO roles VALUES(?,?,?)", (firm, target, new))
        elif op == "sync":
            require(session.get("cloud"), "Sign in online first")
            uid = session["cloud"][1]
            slot = num(p["slot"], 1, 20)
            rev = db.execute(
                "SELECT version FROM sync WHERE firm=? AND uid=? AND slot=?",
                (firm, uid, slot),
            ).fetchone()
            new = cloud.vault(
                session["cloud"],
                slot,
                p["secret"],
                dict(name=meta["name"], data=s),
                rev[0] if rev else 0,
            )
            db.execute(
                "INSERT OR REPLACE INTO sync VALUES(?,?,?,?)", (firm, uid, slot, new)
            )
        else:
            result = perform(s, op, p, today)
            if op == "quote_sale":
                return result
        log(s, user, op, json.dumps(detail, ensure_ascii=False))
        v += 1
        db.execute(
            "UPDATE firms SET doc=?,version=? WHERE id=?",
            (json.dumps(s, ensure_ascii=False), v, firm),
        )
    base.update(firm=firm, version=v, title=meta["name"], role=role)
    if role != "Employee":
        link_receipts(s)
        base["metrics"] = analytics(s, p.get("monthView") or today[:7], today)
        base["demand"] = predict(s, today)
    if role == "Owner":
        base["team"] = [
            dict(user=u, role=r)
            for u, r in db.execute("SELECT user,role FROM roles WHERE firm=?", (firm,))
        ]
        if session.get("cloud"):
            base["slots"] = [
                dict(slot=i, version=j)
                for i, j in db.execute(
                    "SELECT slot,version FROM sync WHERE firm=? AND uid=?",
                    (firm, session["cloud"][1]),
                )
            ]
    else:
        s.pop("audit")
    if role == "Employee":
        last = public_receipt(s["receipts"][-1]) if op == "checkout" else None
        s = {k: s[k] for k in ("items", "branches", "lots", "members")}
        s["lots"] = [{k: v for k, v in l.items() if k != "cost"} for l in s["lots"]]
        if last:
            s["last"] = last
    base["data"] = s
    return base


def link_receipts(s):
    """Enrich the response without rewriting legacy business documents."""
    sales = {f"{r['branch']} #{r['id']}": r["id"] for r in s["receipts"]}
    refunds = {f"#{r['receipt']} {r['code']}": r["receipt"] for r in s["returns"]}
    rows = s["ledger"]
    for i, row in enumerate(rows):
        if row["kind"] in ("Sale", "Cost of sales") and row["name"] in sales:
            row["receipt"] = sales[row["name"]]
        elif row["kind"] == "Refund" and row["name"] in refunds:
            row["receipt"] = refunds[row["name"]]
            if i + 1 < len(rows):
                following = rows[i + 1]
                if (
                    following["kind"] == "Restocked"
                    and following["date"] == row["date"]
                    and row["name"] == f"#{row['receipt']} {following['name']}"
                ):
                    following["receipt"] = row["receipt"]


def public_receipt(r):
    return {
        **r,
        "lines": [{k: v for k, v in l.items() if k != "lots"} for l in r["lines"]],
    }

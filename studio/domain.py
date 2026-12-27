"""One transaction modifies one business. Persist only on success."""

import re
from datetime import date, timedelta
from decimal import Decimal

from native import line_price, payroll, portion


def require(test, msg="Invalid entry"):
    if not test:
        raise ValueError(msg)


def text(v, limit=64):
    require(
        isinstance(v, str) and 0 < len(v.strip()) <= limit and v.isprintable(),
        "Check required text fields",
    )
    return v.strip()


def num(v, low=0, high=100000):
    require(
        type(v) in (str, int)
        and re.fullmatch("[0-9]{1,9}", str(v))
        and low <= int(v) <= high,
        f"Enter a whole number from {low} to {high}",
    )
    return int(v)


def cents(v, low=0):
    require(
        re.fullmatch(r"[0-9]{1,7}(\.[0-9]{1,2})?", str(v)),
        "Amounts need at most two decimal places",
    )
    n = int(Decimal(str(v)) * 100)
    require(n >= low, "Amount is too small")
    return n


def day(v):
    return date.fromisoformat(text(v, 10)).isoformat()


def month_shift(m, k):
    d = date.fromisoformat(m + "-01")
    y, i = divmod(d.year * 12 + d.month - 1 + k, 12)
    return date(y, i + 1, 1).isoformat()[:7]


def empty():
    return dict(
        branches=["Main"],
        items={},
        lots=[],
        suppliers=[],
        quotes=[],
        orders=[],
        members={},
        coupons={},
        receipts=[],
        returns=[],
        ledger=[],
        loans=[],
        shifts=[],
        targets={},
        holidays={},
        alerts=[],
        audit=[],
        fixed=[],
    )


def consume(s, b, code, n, today, sell=True):
    out = []
    for lot in sorted(s["lots"], key=lambda l: l["expiry"] or "9999-12-31"):
        if (
            lot["branch"] != b
            or lot["code"] != code
            or (sell and lot["expiry"] and lot["expiry"] < today)
        ):
            continue
        take = min(n, lot["qty"])
        if take:
            out.append({**lot, "qty": take})
            n -= take
            lot["qty"] -= take
        if not n:
            break
    require(n == 0, "Insufficient eligible stock. Check branch and expiry.")
    s["lots"] = [l for l in s["lots"] if l["qty"]]
    return out


def value(lots):
    return sum(l["qty"] * l["cost"] for l in lots)


def post(s, dt, kind, name, cash=0, net=0, due=0):
    s["ledger"].append(dict(date=dt, kind=kind, name=name, cash=cash, net=net, due=due))


def perform(s, a, p, today):
    def field(k):
        return text(p.get(k, ""))

    def qty():
        return num(p["qty"], 1, 10000)

    def money(k="amount"):
        return cents(p[k], 1)

    def expiry():
        d = day(p["expiry"]) if p.get("expiry") else ""
        require(not d or d >= today, "Expiry is in the past")
        return d

    def lot(n, cost):
        s["lots"].append(dict(branch=b, code=code, qty=n, cost=cost, expiry=expiry()))

    def debt(kind, name, v, due):
        s["loans"].append(dict(kind=kind, name=name, original=v, left=v, due=day(due)))

    def product():
        require(code in s["items"], "Unknown barcode")
        return s["items"][code]

    b = p.get("branch", "Main")
    require(b in s["branches"], "Unknown branch")
    code = p.get("code", "")
    if a == "branch":
        name = field("name")
        require(name not in s["branches"], "Branch already exists")
        s["branches"].append(name)
    elif a == "item":
        code = field("code")
        require(
            re.fullmatch(r"[A-Za-z0-9._-]{1,40}", code)
            and code not in s["items"]
            and code not in ("__proto__", "constructor", "prototype"),
            "Use a unique barcode",
        )
        icon = field("icon")
        require(
            icon
            in [
                "Milk",
                "Bread",
                "Fruit",
                "Tea",
                "Coffee",
                "Vegetables",
                "Pantry",
                "Other",
            ]
        )
        pic = p.get("picture", "")
        require(
            not pic
            or (
                len(pic) < 70000
                and re.fullmatch("data:image/jpeg;base64,[A-Za-z0-9+/=]+", pic)
            ),
            "Use a smaller photo",
        )
        s["items"][code] = dict(
            name=field("name"),
            price=money("price"),
            icon=icon,
            picture=pic,
            pair=False,
            threshold=1,
            discount=0,
        )
        n = num(p["qty"], 0, 10000)
        if n:
            lot(n, cents(p["cost"]))
    elif a == "promo":
        product().update(
            price=money("price"),
            pair=p.get("pair") == True,
            threshold=num(p["threshold"], 1, 10000),
            discount=num(p["percent"], 0, 99),
        )
    elif a == "coupon":
        k = field("name").upper()
        require(k not in s["coupons"], "Coupon exists")
        s["coupons"][k] = dict(percent=num(p["percent"], 1, 99), until=day(p["until"]))
    elif a == "member":
        k = field("name")
        require(
            k not in s["members"]
            and k not in ("__proto__", "constructor", "prototype"),
            "Use a unique member name",
        )
        s["members"][k] = 0
    elif a == "supplier":
        k = field("name")
        require(k not in s["suppliers"], "Supplier already exists")
        s["suppliers"].append(k)
    elif a == "quote":
        product()
        supplier = field("supplier")
        require(supplier in s["suppliers"])
        s["quotes"].append(
            dict(
                supplier=supplier,
                code=code,
                cost=money("cost"),
                days=num(p["days"], 0, 365),
            )
        )
    elif a == "order":
        q = s["quotes"][num(p["index"])]
        n = qty()
        eta = (date.fromisoformat(today) + timedelta(days=q["days"])).isoformat()
        s["orders"].append(dict(**q, branch=b, qty=n, eta=eta, status="Ordered"))
        post(s, today, "Commitment", q["supplier"], due=n * q["cost"])
    elif a == "receive":
        o = s["orders"][num(p["index"])]
        require(o["status"] == "Ordered", "Already received")
        code = o["code"]
        b = o["branch"]
        lot(o["qty"], o["cost"])
        o["status"] = "Received"
        v = o["qty"] * o["cost"]
        if p.get("due"):
            debt("Payable", o["supplier"], v, p["due"])
        post(s, today, "Purchase", o["supplier"], 0 if p.get("due") else -v, due=-v)
    elif a == "transfer":
        product()
        to = field("to")
        require(to in s["branches"] and b != to, "Choose another branch")
        for l in consume(s, b, code, qty(), today):
            s["lots"].append({**l, "branch": to})
    elif a == "stocktake":
        product()
        actual = num(p["actual"], 0, 100000)
        old = sum(l["qty"] for l in s["lots"] if l["branch"] == b and l["code"] == code)
        delta = actual - old
        require(delta, "Count matches stock")
        movement = 0
        if delta < 0:
            movement = -value(consume(s, b, code, -delta, today, False))
        else:
            cost = cents(p["cost"])
            lot(delta, cost)
            movement = delta * cost
        s["alerts"].append(
            dict(date=today, branch=b, code=code, delta=delta, reason=field("reason"))
        )
        post(s, today, "Count adjustment", code, net=movement)
    elif a == "expire":
        lost = [
            l
            for l in s["lots"]
            if l["branch"] == b and l["expiry"] and l["expiry"] < today
        ]
        require(lost, "No expired lots here")
        s["lots"] = [l for l in s["lots"] if l not in lost]
        post(s, today, "Expiry", b, net=-value(lost))
    elif a in ("quote_sale", "checkout"):
        cart = p["cart"]
        require(
            isinstance(cart, dict) and 1 <= len(cart) <= 100, "Add up to 100 products"
        )
        lines = []
        for code, count in cart.items():
            item = product()
            n = num(count, 1, 10000)
            lots = consume(s, b, code, n, today)
            total = line_price(
                item["price"], n, item["pair"], item["threshold"], item["discount"]
            )
            lines.append(
                dict(
                    code=code,
                    name=item["name"],
                    qty=n,
                    total=total,
                    lots=lots,
                    returned=0,
                )
            )
        gross = sum(l["total"] for l in lines)
        coupon = p.get("coupon", "").strip().upper()
        pct = 0
        if coupon:
            c = s["coupons"].get(coupon)
            require(c and c["until"] >= today, "Coupon unavailable")
            pct = c["percent"]
        customer = p.get("member", "")
        require(not customer or customer in s["members"], "Unknown member")
        points = num(p.get("points", 0), 0, 99999999)
        require(
            points <= s["members"].get(customer, 0) or points == 0, "Not enough points"
        )
        net = gross - (gross * pct + 50) // 100 - points
        require(net > 0, "Keep a positive amount due")
        # Python integers for large cart-wide allocation products.
        pos = 0
        for l in lines:
            end = pos + l["total"]
            l["paid"] = net * end // gross - net * pos // gross
            l["redeemed"] = points * end // gross - points * pos // gross
            pos = end
        if a == "quote_sale":
            return dict(
                total=net,
                lines=[
                    {k: l[k] for k in ["code", "name", "qty", "paid"]} for l in lines
                ],
            )
        paid = money("paid")
        require(paid >= net, "Insufficient cash")
        earned = net // 100 if customer else 0
        if customer:
            s["members"][customer] += earned - points
        ref = len(s["receipts"]) + 1
        s["receipts"].append(
            dict(
                id=ref,
                date=today,
                branch=b,
                lines=lines,
                member=customer,
                total=net,
                tender=paid,
                change=paid - net,
                points=points,
                earned=earned,
                coupon=coupon,
                refunded=0,
            )
        )
        post(s, today, "Sale", f"{b} #{ref}", net, net)
        post(
            s,
            today,
            "Cost of sales",
            f"{b} #{ref}",
            net=-sum(value(l["lots"]) for l in lines),
        )
    elif a == "return":
        receipt = s["receipts"][num(p["id"], 1) - 1]
        l = next((l for l in receipt["lines"] if l["code"] == code), None)
        n = qty()
        require(
            l and n + l["returned"] <= l["qty"], "Quantity exceeds remaining purchase"
        )
        start = l["returned"]
        l["returned"] += n
        refund = portion(l["paid"], start, n, l["qty"])
        restore = portion(l["redeemed"], start, n, l["qty"])
        old = receipt["refunded"]
        receipt["refunded"] += refund
        if receipt["member"]:
            s["members"][receipt["member"]] += restore - (
                receipt["refunded"] // 100 - old // 100
            )
        keep = 0
        for part in l["lots"]:
            take = min(part["qty"], n)
            n -= take
            part["qty"] -= take
            if (
                take
                and not p.get("discard")
                and (not part["expiry"] or part["expiry"] >= today)
            ):
                s["lots"].append({**part, "qty": take})
                keep += take * part["cost"]
        s["returns"].append(
            dict(date=today, receipt=receipt["id"], code=code, qty=qty(), refund=refund)
        )
        post(s, today, "Refund", f"#{receipt['id']} {code}", -refund, -refund)
        post(s, today, "Restocked", code, net=keep)
    elif a == "entry":
        dt = day(p["date"])
        kind = field("kind")
        require(kind in ["Income", "Expense", "Payable", "Receivable"])
        v = money() * (1 if kind in ("Income", "Receivable") else -1)
        deferred = kind in ("Receivable", "Payable")
        if deferred:
            debt(kind, field("name"), abs(v), p["due"])
        post(s, dt, kind, field("name"), 0 if deferred else v, v)
    elif a == "settle":
        d = s["loans"][num(p["index"])]
        v = money()
        require(v <= d["left"], "Payment exceeds balance")
        d["left"] -= v
        post(s, today, "Settlement", d["name"], v if d["kind"] == "Receivable" else -v)
    elif a == "shift":
        dt = day(p["date"])
        hours = cents(p["hours"])
        extra = cents(p["extra"])
        name = field("name")
        require(
            hours
            + extra
            + sum(
                x["hours"] + x["extra"]
                for x in s["shifts"]
                if x["date"] == dt and x["name"] == name
            )
            <= 2400,
            "Daily hours exceed 24",
        )
        rate = money("rate")
        premium = num(p["premium"], 100, 300)
        bonus = cents(p["bonus"])
        pay = payroll(rate, hours, extra, premium, bonus)
        s["shifts"].append(
            dict(
                date=dt,
                name=name,
                role=field("role"),
                hours=hours,
                extra=extra,
                rate=rate,
                premium=premium,
                bonus=bonus,
                pay=pay,
            )
        )
        post(s, dt, "Payroll", name, -pay, -pay)
    elif a == "goal":
        m = field("month")
        month_shift(m, 0)
        s["targets"][m] = dict(goal=money("goal"), limit=money("limit"))
    elif a == "fixed":
        m = field("month")
        v = money()
        count = num(p["months"], 1, 120)
        for i in range(count):
            post(s, month_shift(m, i) + "-01", "Recurring", field("name"), -v, -v)
    elif a == "holiday":
        s["holidays"][day(p["date"])] = num(p["factor"], 0, 500)
    else:
        raise ValueError("Unknown operation")

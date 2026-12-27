import unittest
from unittest.mock import patch

import cloud
from native import portion, trend
from service import connect, execute


class Studio(unittest.TestCase):
    def setUp(self):
        self.db = connect(":memory:")
        self.addCleanup(self.db.close)
        self.s = {}
        self.view = {}
        self.go("register", user="Owner", password="local registration")
        self.go("create", name="Bookshop")

    def go(self, op, **fields):
        with self.db:
            p = {
                "op": op,
                "firm": self.view.get("firm"),
                "version": self.view.get("version"),
                **fields,
            }
            out = execute(self.db, self.s, p, "2026-04-02")
            if op != "quote_sale":
                self.view = out
            return out.get("data", out)

    def item(self, n=10):
        return self.go(
            "item", code="003", name="Loaf", icon="Bread", qty=n, cost="2", price="5.55"
        )

    def test_stock_sale_cash(self):
        self.item()
        r = self.go("checkout", cart={"003": 2}, paid="20")
        self.assertEqual(r["receipts"][0]["change"], 890)
        self.assertEqual(r["lots"][0]["qty"], 8)
        m = self.view["metrics"]["series"][-1]
        self.assertEqual((m["cash"], m["net"]), (1110, 710))

    def test_receipt_history(self):
        self.item()
        for _ in range(2):
            self.go("checkout", cart={"003": 2}, paid="20")
        data = self.go("return", id=1, code="003", qty=1)
        rows = [r for r in data["ledger"] if r.get("receipt") == 1]
        self.assertEqual(
            [r["kind"] for r in rows], ["Sale", "Cost of sales", "Refund", "Restocked"]
        )
        self.assertEqual(sum(r["net"] for r in rows), 355)
        self.assertEqual(sum(r["cash"] for r in rows), 555)

    def test_revision_scope(self):
        before = execute(self.db, self.s, {"op": "revision", "firm": 999})
        self.assertEqual(set(before), {"user", "firm", "role", "version"})
        self.item()
        self.assertEqual(
            execute(self.db, self.s, {"op": "revision"})["version"],
            before["version"] + 1,
        )
        self.assertEqual(execute(self.db, {}, {"op": "revision"}), {})

    def test_combo_and_refunds(self):
        self.item()
        self.go("member", name="Pat")
        self.go("promo", code="003", price="5.55", pair=True, threshold=3, percent=10)
        self.go("coupon", name="Test", percent=20, until="2026-05-01")
        cart = {"003": 3}
        args = dict(cart=cart, coupon="test", member="Pat")
        self.assertEqual(self.go("quote_sale", **args)["total"], 799)
        self.go("checkout", **args, paid=8)
        self.go("checkout", cart={"003": 1}, member="Pat", points=7, paid=6)
        self.go("return", id=2, code="003", qty=1)
        for q in [1, 1, 1]:
            d = self.go("return", id=1, code="003", qty=q)
        self.assertEqual(d["members"]["Pat"], 0)
        self.assertEqual(sum(x["net"] for x in d["ledger"]), 0)
        self.assertEqual(sum(x["qty"] for x in d["lots"]), 10)
        with self.assertRaises(ValueError):
            self.go("return", id=1, code="003", qty=1)

    def test_failed_sale_atomic(self):
        self.item()
        for args in [
            dict(paid=1),
            dict(paid=20, points=1),
            dict(paid=20, coupon="Bad"),
        ]:
            with self.assertRaises(ValueError):
                self.go("checkout", cart={"003": 1}, **args)
        self.assertEqual(self.go("view")["lots"][0]["qty"], 10)

    def test_branch_and_count(self):
        self.item()
        self.go("branch", name="West")
        self.go("transfer", code="003", qty=4, to="West")
        d = self.go("stocktake", branch="West", code="003", actual=2, reason="Broken")
        self.assertEqual(d["alerts"][0]["delta"], -2)
        self.assertEqual(d["ledger"][-1]["net"], -400)

    def test_expiry(self):
        self.item()
        self.go("supplier", name="Orchard")
        self.go("quote", supplier="Orchard", code="003", days=1, cost=1)
        self.go("order", index=0, qty=3)
        self.go("receive", index=0, expiry="2026-04-02")
        with self.db:
            d = execute(
                self.db,
                self.s,
                dict(op="expire", firm=1, version=self.view["version"]),
                "2026-04-03",
            )["data"]
        self.assertEqual(d["ledger"][-1]["net"], -300)

    def test_payable(self):
        self.item(0)
        self.go("supplier", name="Supplier")
        self.go("quote", supplier="Supplier", code="003", cost=2, days=3)
        self.go("order", index=0, qty=10)
        self.go("receive", index=0, due="2026-04-18")
        with self.assertRaises(ValueError):
            self.go("receive", index=0)
        d = self.go("settle", index=0, amount=15)
        self.assertEqual(d["loans"][0]["left"], 500)
        self.assertEqual(sum(x["net"] for x in d["ledger"]), 0)
        self.assertEqual(sum(x["cash"] for x in d["ledger"]), -1500)
        self.assertEqual(sum(x["due"] for x in d["ledger"]), 0)

    def test_receivable(self):
        self.go(
            "entry",
            kind="Receivable",
            name="Client",
            amount=10,
            date="2026-04-02",
            due="2026-05-01",
        )
        d = self.go("settle", index=0, amount=6)
        self.assertEqual(d["loans"][0]["left"], 400)
        self.assertEqual(sum(x["net"] for x in d["ledger"]), 1000)

    def test_shifts(self):
        args = dict(
            name="Lee",
            role="Clerk",
            date="2026-04-01",
            rate=20,
            hours=8,
            extra=2,
            premium=150,
            bonus=30,
        )
        self.assertEqual(self.go("shift", **args)["shifts"][0]["pay"], 25000)
        self.go("shift", **args)
        with self.assertRaises(ValueError):
            self.go("shift", **args)

    def test_months(self):
        self.go("fixed", name="Rent", amount=200, months=6, month="2025-12")
        self.go("goal", month="2026-04", goal=500, limit=100)
        self.assertEqual(self.view["metrics"]["forecast"]["cost"], 20000)
        self.assertEqual(self.view["metrics"]["annual"]["net"], -100000)
        self.assertEqual(trend(6, 3, 0), 4)
        self.assertEqual(trend(-6, -3, 0), -4)

    def test_forecast(self):
        self.item()
        self.go("checkout", cart={"003": 3}, paid=20)
        self.go("holiday", date="2026-04-03", factor=200)
        self.assertEqual(self.view["demand"][0]["week"][0], 6)

    def test_business_isolation(self):
        self.item()
        self.assertFalse(self.go("create", name="Cafe")["items"])
        self.assertIn("003", self.go("switch", id=1)["items"])

    def test_permissions(self):
        self.item()
        original = self.s.copy()
        self.go("register", user="Pat", password="local registration")
        self.assertFalse(self.view["firms"])
        self.s = original
        self.go("view")
        self.go("access", name="Pat", role="Employee")
        self.go("login", user="Pat", password="local registration")
        self.assertNotIn("ledger", self.view["data"])
        with self.assertRaises(ValueError):
            self.go("goal", month="2026-04", limit=1, goal=2)
        d = self.go("checkout", cart={"003": 1}, paid=6)
        self.assertNotIn("lots", d["last"]["lines"][0])

    def test_stale(self):
        self.item()
        with self.assertRaises(ValueError):
            self.go("checkout", cart={"003": 1}, paid=20, version=0)

    def test_restore(self):
        self.item()
        self.s["cloud"] = ("session", "account")
        rows = []

        def remote(path, method, body=None, token=None):
            if method == "POST":
                rows.append({**body, "version": 1})
            if method == "PATCH":
                if not path.endswith(str(rows[0]["version"])):
                    return []
                rows[0].update(body)
            return rows

        p = dict(secret="vault passphrase", slot=1)
        with patch.object(cloud, "request", remote):
            self.go("sync", **p)
            self.assertNotIn("Loaf", rows[0]["payload"])
            with self.assertRaises(ValueError):
                self.go("restore", secret="wrong passphrase", slot=1)
            d = self.go("restore", **p)
            self.assertIn("003", d["items"])
            self.go("sync", **p)
            self.go("switch", id=1)
            with self.assertRaises(ValueError):
                self.go("sync", **p)

    def test_partial_cents(self):
        for n in range(1, 21):
            self.assertEqual(sum(portion(12345, i, 1, n) for i in range(n)), 12345)


if __name__ == "__main__":
    unittest.main()

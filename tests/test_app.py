import csv
import pathlib
import subprocess
import sys
import tempfile
import unittest

root = pathlib.Path(__file__).resolve().parents[1]
app = root / ("out/MiniMarket.exe" if sys.platform == "win32" else "MiniMarket")


class ConsoleTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = pathlib.Path(work.name)

    def play(self, commands, *args, status=0):
        proc = subprocess.run([str(app), *args], input=commands, text=True,
                              cwd=self.path, capture_output=True, timeout=15)
        self.assertEqual(proc.returncode, status, proc.stderr + proc.stdout[-500:])
        self.assertNotIn("runtime error", proc.stderr)
        return proc.stdout

    def rows(self):
        with (self.path / "sim_all.v2.csv").open(newline="") as f:
            return list(csv.DictReader(f))

    def custom(self, rows, settings=""):
        (self.path / "inventory.csv").write_text(
            "id,name,baseCost,price,stock,flags,life\n" + rows)
        (self.path / "config.txt").write_text(settings)

    def test_step_and_resume(self):
        self.play("2\n")
        self.play("1\n29\n")
        expected = self.rows()
        self.play("r\ny\n\n1\n30\n")
        self.assertEqual(self.rows(), expected)

    def test_stock_conservation_and_costs(self):
        from decimal import Decimal as D
        self.play("1\n365\n")
        stock = {"101": 50, "102": 40, "204": 20, "305": 15}
        incoming = {}
        for r in self.rows():
            sku, day = r["ID"], int(r["Day"])
            self.assertEqual(incoming.pop((sku,day),0), int(r["Received"]))
            if int(r["Ordered"]):
                k = (sku,int(r["DueDay"]))
                incoming[k] = incoming.get(k,0) + int(r["Ordered"])
            stock[sku] += int(r["Received"]) - int(r["Sold"]) - int(r["Expired"])
            self.assertEqual(stock[sku], int(r["Closing"]))
            self.assertGreaterEqual(stock[sku], 0)
            self.assertEqual(int(r["Requested"]),int(r["Sold"])+int(r["Lost"]))
            self.assertEqual(D(r["Revenue"])-D(r["COGS"])-D(r["Fees"])-D(r["WasteCost"]),D(r["Profit"]))

    def test_week_projection(self):
        out=self.play("w\n\n1\n7\n")
        waste=out.split("Projected waste cost ")[1].split()[0]
        self.assertIn("/ "+waste+" ",out.split("SIMULATION RESULTS")[1])

    def test_order_limit_and_lots(self):
        self.custom("1,Produce,1,50,10,PERISHABLE,90\n",
                    "s=10000\nq=15\nleadtimemin=30\nleadtimemax=30\n")
        self.play("1\n365\n")
        self.assertEqual(len(self.rows()),365)
        self.assertIn("DAY 365",self.play("e\n"))

    def test_expiry_end_of_day(self):
        self.custom("1,Fruit,2.50,3,100,PERISHABLE,1\n")
        self.play("2\n")
        row=self.rows()[0]
        self.assertEqual(int(row["Sold"])+int(row["Expired"]),100)
        self.assertEqual(float(row["WasteCost"]),2.5*int(row["Expired"]))

    def test_no_double_order(self):
        self.custom("1,Soap,1,2,0,0\n","s=0\nq=40\nleadtimemin=3\nleadtimemax=3\n")
        self.play("1\n4\n")
        rows=self.rows()
        self.assertEqual([r["Ordered"] for r in rows[:3]],["40","0","0"])
        self.assertEqual(rows[3]["Received"],"40")

    def test_comparison_no_mutation(self):
        self.play("2\n")
        state=self.path/"market.v2"
        before=state.read_bytes()
        out=self.play("8\n30\n10\n15\n2\n4\n15\nn\n")
        self.assertIn("Current day 1 unchanged",out)
        self.assertEqual(state.read_bytes(),before)

    def test_planner_forecast_equals_actual(self):
        out=self.play("6\n204\nf\n90\ny\n\n1\n30\n")
        self.assertIn("BEST TESTED",out)
        rows=[r for r in self.rows() if r["ID"]=="204"]
        self.assertEqual(len(rows),30)
        sold=sum(int(r["Sold"]) for r in rows)
        need=sum(int(r["Requested"]) for r in rows)
        self.assertIn(f"Sold {sold} of {need}",out.split("BEST TESTED")[1])
        self.assertGreaterEqual(sold/need,.90)

    def test_bad_catalog(self):
        self.custom("1,Soap,1,2,0,0\n1,Rice,1,4,10,0\n")
        self.play("e\n",status=1)
        self.assertFalse((self.path/"market.v2").exists())

    def test_header_required(self):
        (self.path / "inventory.csv").write_text("1,Milk,1,2,3,0\n2,Tea,1,3,4,0\n")
        self.play("e\n",status=1)
        self.assertFalse((self.path/"market.v2").exists())

    def test_utf8_bom_and_comments(self):
        (self.path / "inventory.csv").write_bytes(
            b"\xef\xbb\xbf# Export from spreadsheet\r\nID,name,cost,price,stock,flags\r\n1,Tea,2,4,10,0\r\n")
        out=self.play("5\n")
        self.assertIn("Tea",out)

    def test_invalid_lead(self):
        self.custom("1,Soap,1,2,0,0\n","leadtimemin=8\nleadtimemax=2\n")
        self.play("e\n",status=1)

    def test_add_and_exempt(self):
        self.play("2\n\na\n123\nTea\n2\n3\n100\n0\ny\ny\n\n1\n8\n")
        tea=[r for r in self.rows() if r["ID"]=="123"]
        self.assertEqual(len(tea),8)
        self.assertTrue(all(r["Tax"]=="0.00" for r in tea))

    def test_undo_and_recovery(self):
        self.play("2\n\n2\n")
        self.play("u\ny\n")
        self.assertEqual(len(self.rows()),4)
        (self.path/"market.v2").write_bytes(b"invalid")
        self.play("n\n",status=1)
        self.play("y\ne\n")
        self.assertEqual(len(self.rows()),8)

    def test_spreadsheet_and_html(self):
        self.custom("1,=A1,1,2,30,0\n2,<tag>,2,3,10,ON_SALE|TAX_EXEMPT\n")
        self.play("2\n\n9\n")
        self.assertEqual(self.rows()[0]["Name"],"'=A1")
        self.assertIn("&lt;tag&gt;",(self.path/"market.html").read_text())

    def test_demo_isolated(self):
        self.play("1\n1095\n\n9\n","--demo")
        self.assertFalse((self.path/"market.v2").exists())
        self.assertTrue((self.path/"sample-market.csv").exists())

    def test_price_change_is_forward_only(self):
        self.play("2\n\n6\n101\np\n11\ny\n\n1\n10\n")
        milk=[r for r in self.rows() if r["ID"]=="101"]
        for i,row in enumerate(milk):
            self.assertEqual(float(row["Revenue"]),int(row["Sold"])*(11 if i else 8))


if __name__ == "__main__":
    unittest.main()

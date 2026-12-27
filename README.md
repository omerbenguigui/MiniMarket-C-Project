# MiniMarket 3.2

[Portfolio](https://omer-benguigui.impressiveoak17.chatgpt.site/#minimarket) · [עברית](https://omer-benguigui.impressiveoak17.chatgpt.site/he.html#minimarket) · [Full video · 2:44](https://omer-benguigui.impressiveoak17.chatgpt.site/minimarket.html) · [Direct MP4](https://raw.githubusercontent.com/omerbenguigui/MiniMarket-C-Project/main/docs/studio-tour.mp4) · [LinkedIn](https://www.linkedin.com/in/omer-benguigui-04296835a/)

Scan a basket, apply promotions, record payment and issue a partial refund. Compare supplier quotes, receive orders, transfer stock and plan for weekday and holiday demand.

**Business Studio** pairs a graphical checkout and inventory interface with the original C pricing engine. Run either Business Studio app independently or open the same local business in both. MiniMarket and Budget Manager share a local SQLite database. To move a business to another computer, create an encrypted backup and restore it manually on the destination.

[Download Windows x64 ZIP](https://github.com/omerbenguigui/MiniMarket-C-Project/releases/download/v3.2.0/MiniMarket-3.2.0-win64.zip) · [Watch Studio · 2:44](https://omer-benguigui.impressiveoak17.chatgpt.site/minimarket.html) · [Chapters](docs/studio-tour.md) · [Hebrew subtitles](docs/studio-tour.he.srt) · [Setup and backup](studio/README.md)

[![Full MiniMarket tour · 2:44](https://raw.githubusercontent.com/omerbenguigui/omerbenguigui/main/previews/MiniMarket-C-Project.png?v=full164)](https://omer-benguigui.impressiveoak17.chatgpt.site/minimarket.html)

Extract the entire ZIP and run **MiniMarketStudio.exe**. Leave the terminal open while using the local browser window. Register locally and try the sample business. No cloud account or Python installation is required for offline use.

Budget Manager and MiniMarket open different views of the same Studio database under your operating system account. Use the same local login and business in both. Refresh after changes. Each business has its own ledger, inventory, staff permissions and activity log. Cloud backup is optional and manual.

## From receipt to ledger

Run this app alone or open it alongside [the companion app](https://github.com/omerbenguigui/Budget-System). In the sample business, sell an item at Checkout, then open **Sales & loyalty → Ledger** next to the receipt. Review the original sale, cost, refund and value returned to stock together. Select **View receipt** to check the original payment.

When both apps are open, a banner flags new records in the same business. Choose **Review changes** when ready. [Read the two-window guide](studio/README.md#two-windows-one-business).

## Reports and data

[Sample PDF](docs/sample-report.pdf) · [Inventory](docs/inventory.png) · [Receipt breakdown](docs/trace.png) · [Cloud dialog](docs/cloud.png)

![Performance drill-down](docs/performance.png)

In **Performance**, select a metric, then select a month to inspect the ledger. Use **Print / PDF** and choose Save as PDF. In **Inventory**, choose a branch and download its CSV. The sample PDF contains fictional records.

```mermaid
erDiagram
 USERS ||--o{ ROLES : holds
 FIRMS ||--o{ ROLES : grants
 FIRMS ||--o{ SYNC : tracks
 FIRMS {
   integer id PK
   text name
   text doc
   integer version
 }
 SYNC {
   integer firm FK
   text uid
   integer slot
   integer version
 }
```

Each firm stores a versioned JSON document containing stock lots, receipts and ledger entries. For a transfer, open **Cloud** on the source computer, upload the selected business, then choose **Cloud restore** under a local login on the destination. Compare the latest receipt and balances before editing. [Detailed instructions](studio/README.md#moving-to-another-computer).

## Classic C console

The original **MiniMarket.exe** and Visual Studio solution use separate files. Studio does not import those saves. The guide below covers the console edition.

[![Build and test](https://github.com/omerbenguigui/MiniMarket-C-Project/actions/workflows/ci.yml/badge.svg)](https://github.com/omerbenguigui/MiniMarket-C-Project/actions/workflows/ci.yml)

A C11 store simulation for exploring a practical question. How much should you order when products expire before the next delivery?

**[Windows x64 download](https://github.com/omerbenguigui/MiniMarket-C-Project/releases/latest)** · [Visual Studio source](https://github.com/omerbenguigui/MiniMarket-C-Project/archive/refs/heads/main.zip) · [Classic console demo · 2:44 with music](https://raw.githubusercontent.com/omerbenguigui/MiniMarket-C-Project/main/docs/walkthrough.mp4) · [Transcript](docs/walkthrough.md) · [Hebrew subtitles](docs/walkthrough.he.srt)

[![MiniMarket simulation highlights](docs/walkthrough.gif)](https://raw.githubusercontent.com/omerbenguigui/MiniMarket-C-Project/main/docs/walkthrough.mp4)

Download the MP4 to use chapter navigation and optional Hebrew subtitles. Jump to **00:32** for the planner, **01:20** for profitability, **01:36** for a policy comparison and **02:08** for the dashboard.

## Try the strawberry experiment

Extract the Windows ZIP in a writable folder. Start **Demo.cmd** or run `MiniMarket --demo`. Demo mode ignores local inputs and saves. For a persistent experiment run **MiniMarket.exe** normally.

1. On day zero press **W** to preview the next week. Watch the projected cost of expired strawberries.
2. Press **6**, choose **204**, then **F**. Set the minimum fill rate to **90**.
3. Compare the original plan with the best tested plan. Choose **Y**, then **1** and **30** to run the month.
4. Open **3** to check the result against the forecast. The table below uses the sample catalog, seed 2026 and unchanged prices.

| Strawberry policy | Sold / requested | Fill | Expired | Order fees | Profit |
|---|---:|---:|---:|---:|---:|
| Order 40 at 15 | 54 / 79 | 68.4% | 128 | 75.00 | -2,203.00 |
| Order 6 at 12 | 76 / 79 | 96.2% | 22 | 240.00 | -72.00 |

Smaller orders preserve more fruit but incur more fees. Here the product still loses money. Try a different seed or price before drawing a broader conclusion.

## Controls

| Key | Action |
|---|---|
| 1 / 2 | Run a chosen number of days or advance one day. |
| 3 / 4 | Rank products by profit or inspect outstanding deliveries in due-date order. |
| 5 / 6 | Check stock, view lots and expiry, adjust a price, toggle promotion, test a plan or restore the global rule. |
| 7 / 8 | Set a global policy or simulate an alternative against identical demand. Item overrides keep their own reorder points and quantities. |
| 9 | Export a searchable offline HTML dashboard with print support and a CSV journal. |
| A / H / W | Add a product, review 14 days of history or forecast seven days of exceptions. |
| U / R / E | Undo one saved action, reset with confirmation or exit. A batch counts as one action. |

## How the model works

- At the start of each day, due orders arrive. Customers request units according to a Poisson model. Product type, price and promotion affect the mean. Promotions multiply expected demand by 1.25 before clamping it to 0.2–18 units. Set the selling price separately.
- Earlier-expiring lots sell first. Unfilled requests are lost. Unsold perishable units expire after sales on their last day. A four-day lot received on day one can sell through day four.
- At close, if available stock plus pending deliveries is at or below the reorder point, place one fixed-size order. Lead times range from 1 to 30 days. A bounded queue per product keeps pending deliveries sorted. Existing orders retain their original terms.
- Profit equals revenue less cost of sold units, expired stock at cost and ordering fees. Prices exclude tax. Tax is reported separately. Amounts use integer cents. Fill is sold units divided by requested units, displayed as 100% when demand is zero.
- The planner tests eight thresholds and ten batch sizes against the current plan for up to 30 days. Among plans meeting the target it favors profit. If none qualify it favors fill, then profit. All candidates replay one deterministic demand path. This is a teaching simulation with no storage charges, customer substitution or supplier capacity limits.

## Custom runs and recovery

Copy [inventory.csv](examples/inventory.csv) and [config.txt](examples/config.txt) into the working directory before a new run. They are optional. A saved run takes priority. Reset reloads the inputs and replaces the current journal, so copy important results first.

- Use a header row starting with id, unique positive IDs up to 999999 and names up to 63 bytes without commas. Simple unquoted CSV only. Prices and costs support two decimals up to 99999.99. Starting stock can reach 100000 units.
- Combine PERISHABLE, ON_SALE and TAX_EXEMPT with a vertical bar, or use a numeric mask from 0 to 7. Shelf life is 1–90 days for perishables and zero otherwise. Original six-column inputs default to seven days for perishables.
- Use a seed from 1 to 999999999. The days setting is a suggestion. The run limit is 1,095 days and 128 products. Reorder points range from 0 to 10000 and order quantities from 1 to 10000.
- Keep the working folder consistent. Version 2 uses market.v2 and market.bak with an integrity check and a single-writer lock. Allow about 50 MB for snapshots and extra space for CSV. Native snapshots depend on the build. Keep the original sim_state.bin with the old program. Version 2 leaves that file and the original sim_all.csv untouched.
- sim_all.v2.csv is rebuilt from saved history. A row records one product on one simulated day. DueDay is zero when no order was placed. Close open spreadsheets and press **9** to retry an export. Demo exports use separate sample filenames.

## Build and test

Open **MiniMarket.sln** in Visual Studio 2022 with Desktop development with C++ installed. Select x64 and press Ctrl+F5. On Linux run these commands from the repository root.

```sh
gcc -std=c11 -Wall -Wextra -pedantic Source.c -o MiniMarket -lm
./MiniMarket --demo
python3 tests/test_app.py
```

The [integration tests](tests/test_app.py) check inventory conservation, arrival dates, expiry costs, forecast accuracy, replay after restart, input validation, recovery and exports. Windows tests use the MSBuild output in `out/`. See the [build workflow](.github/workflows/ci.yml).

[More projects by Omer Benguigui](https://github.com/omerbenguigui)

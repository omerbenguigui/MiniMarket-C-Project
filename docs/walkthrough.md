# MiniMarket-C-Project walkthrough

[Return to the project](../README.md) · [Video](walkthrough.mp4) · [Hebrew subtitles](walkthrough.he.srt)

## 00:00 · Start on day zero

Four products share one ordering rule. The seed fixes the simulation path so you can repeat this experiment with the same settings.

## 00:08 · Read the shelves

Stock is available now. Due units are still in transit. Strawberries can sell through day four. Bread has no expiry in this example.

## 00:16 · Look ahead

Press W before advancing. The model projects 354 in waste costs over seven days. Strawberries alone account for 300.

## 00:24 · Inspect one item

Choose 6 and enter 204. Each unit costs 20 and sells for 28. With four days to sell, a large shipment can erase that margin.

## 00:32 · Try 80 plans

Press F and target 90% fill. The planner replays 30 days of demand for each plan. The original policy serves just 54 of 79 requests.

## 00:40 · Weigh the result

Ordering six at a threshold of twelve serves 76 requests. Waste falls from 128 to 22 units. Frequent orders still leave a loss of 72.

## 00:48 · Run one day

Accept the berry plan and press 2. Read demand, units sold, unmet requests and closing stock across all four products.

## 00:56 · Follow an order

Olive oil ends day one with 14 units. The store orders 40. They count toward its stock position but arrive on day five.

## 01:04 · Spot expiry risk

On day two the original berries have two selling days left. The oldest batch sells first. Unsold units expire after sales on day four.

## 01:12 · Finish the month

Advance another 28 days. The upper figures summarize the whole batch. The table below shows the final day only.

## 01:20 · Rank by profit

Olive oil leads with 309. The berries match the projected loss of 72. Total profit includes the cost of expired goods and order fees.

## 01:28 · Trace a bad day

History covers the latest 14 days. Day 24 shows lost sales and a negative result. Use the CSV to inspect individual products.

## 01:36 · Test a new rule

Both plans face 399 requests over the next month. The alternative cuts profit by 112 and lowers fill. Decline it to keep day 30 unchanged.

## 01:44 · Test a promotion

Turn on the promotion flag to raise expected demand. Change the selling price separately. Prior sales keep their original values.

## 01:52 · Add green tea

Add product 510 with 25 units and no expiry. Set its tax treatment. The new product joins the simulation on the next day.

## 02:00 · Change deliveries

Set a store rule of 24 units at a threshold of 12. Shorten lead times to one through three days. The berry override stays in place.

## 02:08 · Review day 37

Run one more week and export. Open the HTML snapshot to compare current stock, incoming units, service and cumulative profit.

## 02:16 · Check one item

Search for tea. The product table narrows to one row. The daily totals still cover the entire shop. Print the view or save a PDF.

## 02:24 · Protect a run

Undo restores the previous saved action. Reset starts over from the input files. Copy the journal first if you need the full experiment.

static int journal(void) {
  FILE *f = fopen("sim_all.v2.csv.tmp", "wb");
  if (!f)
    return 0;
  fputs("Day,ID,Name,Requested,Sold,Lost,Expired,Received,Ordered,DueDay,"
        "Closing,Revenue,COGS,WasteCost,Fees,Tax,Profit\r\n",
        f);
  for (int d = 1; d <= shop.day; d++)
    for (int i = 0; i < shop.count; i++) {
      if (d <= shop.goods[i].added)
        continue;
      Flow a = shop.history[d - 1][i];
      fprintf(f, "%d,%d,", d, shop.goods[i].id);
      csv(f, shop.goods[i].name);
      fprintf(f, ",%d,%d,%d,%d,%d,%d,%d,%d,%s,%s,%s,%s,%s,%s\r\n", a.requested,
              a.sold, a.requested - a.sold, a.waste, a.received, a.ordered,
              a.eta, a.remaining, cash(a.revenue), cash(a.cogs), cash(a.loss),
              cash(a.fees), cash(a.tax), cash(profit(&a)));
    }
  return finish_file(f, "sim_all.v2.csv.tmp",
                     demo ? "sample-market.csv" : "sim_all.v2.csv");
}
static void export_report(void) {
  if (journal())
    puts(demo ? "  Spreadsheet: sample-market.csv"
              : "  Spreadsheet: sim_all.v2.csv");
  else
    puts("  Spreadsheet export failed.");
  FILE *f = fopen("market.html.tmp", "wb");
  if (!f) {
    perror("HTML");
    return;
  }
  char title[80];
  snprintf(title, sizeof title, "Store review / Day %d", shop.day);
  page(f, title);
  Flow t = aggregate(&shop);
  fprintf(f,
          "<h2>Profit %s &nbsp; / &nbsp; Fill %.1f%% &nbsp; / &nbsp; Expired "
          "%d units</h2><p>Seed %u &middot; Order %d at %d or below &middot; "
          "Lead time %d to %d days</p>",
          cash(profit(&t)), fill(&t), t.waste, (unsigned)shop.policy.seed,
          shop.policy.quantity, shop.policy.point, shop.policy.low,
          shop.policy.high);
  fputs("<h2>Product performance</h2>", f);
  search_box(f);
  fputs("<thead><tr><th>Product<th>Stock<th>Incoming<th>Status<th>Lost<th>"
        "Expired<th>Fill<th>Profit</thead><tbody>",
        f);
  for (int i = 0; i < shop.count; i++) {
    Product *p = &shop.goods[i];
    Flow a = p->totals;
    fprintf(f, "<tr><td>%d / ", p->id);
    html(f, p->name);
    fprintf(f,
            "<td>%d<td>%d<td class=%s>%s<td>%d<td>%d<td><meter max=100 "
            "value='%.2f'></meter> %.1f%%<td class=%s>%s",
            p->stock, incoming(p), !strcmp(warning(p), "OK") ? "good" : "bad",
            warning(p), a.requested - a.sold, a.waste, fill(&a), fill(&a),
            profit(&a) < 0 ? "bad" : "good", cash(profit(&a)));
  }
  fputs("</table></section><h2>Last 30 "
        "days</h2><section><table><tr><th>Day<th>Revenue<th>Cost of "
        "sales<th>Waste cost<th>Fees<th>Profit<th>Fill",
        f);
  for (int d = shop.day; d > 0 && d > shop.day - 30; d--) {
    Flow a = day_total(d);
    fprintf(f, "<tr><td>%d<td>%s<td>%s<td>%s<td>%s<td class=%s>%s<td>%.1f%%", d,
            cash(a.revenue), cash(a.cogs), cash(a.loss), cash(a.fees),
            profit(&a) < 0 ? "bad" : "good", cash(profit(&a)), fill(&a));
  }
  end_page(f);
  const char *dest = demo ? "sample-market.html" : "market.html";
  if (finish_file(f, "market.html.tmp", dest))
    printf("  Open %s in your browser.\n", dest);
  else
    puts("  HTML export failed.");
}

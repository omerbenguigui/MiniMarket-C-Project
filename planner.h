/* Run one SKU on exactly the same demand stream as the full shop. Trial
   history is scratch space and cannot reach the persistent state. */
static Flow forecast(const Product *p, int days) {
  trial.day = shop.day;
  trial.count = 1;
  trial.policy = shop.policy;
  trial.goods[0] = *p;
  Flow result = {0};
  for (int d = 0; d < days; d++) {
    Flow a = step(&trial);
    sum(&result, &a);
  }
  return result;
}
static int better(const Flow *a, const Flow *b, int goal) {
  double x = fill(a), y = fill(b);
  if ((x >= goal) != (y >= goal))
    return x >= goal;
  if (x < goal && x != y)
    return x > y;
  return profit(a) > profit(b);
}
static void plan(int i) {
  int days = DAYS - shop.day;
  if (days > 30)
    days = 30;
  if (!days) {
    puts("  Run complete.");
    return;
  }
  int goal = integer("Minimum fill percent (0-100)", 0, 100);
  if (goal < 0)
    return;
  Product best = shop.goods[i], candidate = best;
  Flow base = forecast(&best, days), top = base;
  int points[] = {0, 3, 7, 12, 18, 25, 40, 60};
  int sizes[] = {2, 4, 6, 8, 12, 16, 24, 32, 40, 64};
  for (size_t a = 0; a < sizeof points / sizeof *points; a++)
    for (size_t b = 0; b < sizeof sizes / sizeof *sizes; b++) {
      candidate.custom_point = points[a];
      candidate.custom_qty = sizes[b];
      Flow score = forecast(&candidate, days);
      if (better(&score, &top, goal)) {
        top = score;
        best = candidate;
      }
    }
  heading("PRODUCT PLANNER");
  printf("  %s    Next %d days    Target %d%%    80 alternatives\n", best.name,
         days, goal);
  puts("  CURRENT");
  show_flow(base);
  printf("\n  BEST TESTED    Reorder at %d   Batch %d\n",
         threshold(&best, &shop.policy),
         best.custom_qty ? best.custom_qty : shop.policy.quantity);
  show_flow(top);
  if (fill(&top) < goal)
    puts("  No plan met the target. Showing highest fill, then profit.");
  puts("  One simulated demand path. Existing orders stay in place.");
  if (!better(&top, &base, goal)) {
    puts("  Keep the current plan.");
    return;
  }
  if (key("Use this product plan? [y/N]") == 'Y') {
    trial = shop;
    trial.goods[i] = best;
    apply();
  }
}
static void risks(void) {
  heading("WEEK AHEAD");
  int days = DAYS - shop.day;
  if (days > 7)
    days = 7;
  if (!days) {
    puts("  Run complete. Export before resetting.");
    return;
  }
  printf("  Next %d days under the current plan. Simulated exceptions only.\n",
         days);
  puts("  ID       Product              Unfilled   Expiring    Waste cost");
  Money stock = 0, on_order = 0, waste = 0;
  int count = 0;
  for (int i = 0; i < shop.count; i++) {
    Product *p = &shop.goods[i];
    Flow a = forecast(p, days);
    stock += p->stock * p->cost;
    on_order += incoming(p) * p->cost;
    waste += a.loss;
    if (a.waste || a.requested != a.sold) {
      printf("  %-7d  %-20.20s %8d  %9d    %10s\n", p->id, p->name,
             a.requested - a.sold, a.waste, cash(a.loss));
      count++;
    }
  }
  if (!count)
    puts("  No lost sales or expiry projected.");
  printf("  %s\n  On hand at cost %s    Ordered at cost %s\n  Projected waste "
         "cost %s\n  Use 6 then F to test an item-specific plan.\n",
         line, cash(stock), cash(on_order), cash(waste));
}

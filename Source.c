#define MAGIC "MARK0200"
#define APP "MINIMARKET  /  2.0"
#define STORE "market.v2"
#define BACKUP "market.bak"
#include "catalog.h"
#include "console.h"
#include "report.h"
#include "simulation.h"
/* The OS releases the lock even after an unexpected exit. */
static int exclusive(void) {
#ifdef _WIN32
  return CreateFileA(STORE ".lock", GENERIC_READ | GENERIC_WRITE, 0, NULL,
                     OPEN_ALWAYS, FILE_ATTRIBUTE_NORMAL,
                     NULL) != INVALID_HANDLE_VALUE;
#else
  int fd = open(STORE ".lock", O_CREAT | O_RDWR, 0600);
  return fd >= 0 && flock(fd, LOCK_EX | LOCK_NB) == 0;
#endif
}
static const char *warning(const Product *p) {
  if (!p->stock)
    return "OUT";
  if (p->life && p->lots[0].expires <= shop.day + 2)
    return "EXPIRING";
  if (p->stock <= threshold(p, &shop.policy))
    return "LOW";
  return "OK";
}
static void inventory(void) {
  heading("STOCK ROOM");
  puts("     ID    Product               Stock    Due   Expires    Status");
  for (int i = 0; i < shop.count; i++) {
    Product *p = &shop.goods[i];
    char exp[24] = "-";
    if (p->life && p->batches)
      snprintf(exp, sizeof exp, "day %d", p->lots[0].expires);
    printf("  %5d    %-19.19s %6d %6d %9s    %s\n", p->id, p->name, p->stock,
           incoming(p), exp, warning(p));
  }
}
static void show_flow(Flow a) {
  printf("  Revenue %s     Cost of sales %s     Profit %s\n", cash(a.revenue),
         cash(a.cogs), cash(profit(&a)));
  printf("  Waste %d units / %s     Order fees %s   Tax %s\n", a.waste,
         cash(a.loss), cash(a.fees), cash(a.tax));
  printf("  Sold %d of %d   Lost %d   Fill %.1f%%\n", a.sold, a.requested,
         a.requested - a.sold, fill(&a));
}
static void home(void) {
  heading("CONTROL ROOM");
  int low = 0, out = 0, exp = 0, orders = 0;
  for (int i = 0; i < shop.count; i++) {
    Product *p = &shop.goods[i];
    if (!p->stock)
      out++;
    else if (p->stock <= threshold(p, &shop.policy))
      low++;
    if (p->life && p->batches && p->lots[0].expires <= shop.day + 2)
      exp++;
    orders += p->pending;
  }
  printf("  DAY %d   /   %d products   /   %d open orders   /   Seed %u\n\n",
         shop.day, shop.count, orders, (unsigned)shop.policy.seed);
  show_flow(aggregate(&shop));
  printf("\n  OUT %d     LOW %d     EXPIRING IN 2 DAYS %d\n", out, low, exp);
  Policy r = shop.policy;
  printf("  Reorder at %d   Batch %d   Delivery %d-%d days   Fee %s\n  %s\n",
         r.point, r.quantity, r.low, r.high, cash(r.fee), line);
  puts("  [1] Run days       [2] Step one day   [3] Profit & service\n  [4] "
       "Open orders    [5] Stock room     [6] Product details\n  [7] Policy    "
       "     [8] Compare plans  [9] Export HTML + CSV\n  [A] Add product    "
       "[H] History        [U] Undo last save\n  [W] Week ahead     [R] Reset "
       "run      [E] Exit");
}
static void orders(void) {
  heading("INBOUND DELIVERIES");
  puts("  Due day    Product               Units    Placed on");
  int n = 0;
  for (int d = shop.day + 1; d <= shop.day + LEAD; d++)
    for (int i = 0; i < shop.count; i++) {
      Product *p = &shop.goods[i];
      for (int j = 0; j < p->pending; j++) {
        Order o = p->orders[j];
        if (o.due != d)
          continue;
        printf("  %7d    %-20.20s %6d    Day %d\n", d, p->name, o.qty,
               o.placed);
        n++;
      }
    }
  if (!n)
    puts("  No deliveries pending.");
}
static int ranking(const void *left, const void *right) {
  const Product *a = *(const Product *const *)left,
                *b = *(const Product *const *)right;
  Money x = profit(&a->totals), y = profit(&b->totals);
  return x == y ? (a->id > b->id) - (a->id < b->id) : x < y ? 1 : -1;
}
static void rank_report(void) {
  const Product *items[PRODUCTS];
  for (int i = 0; i < shop.count; i++)
    items[i] = &shop.goods[i];
  qsort(items, (size_t)shop.count, sizeof *items, ranking);
  heading("PROFIT & SERVICE");
  puts("  Product                Profit     Sold    Lost    Waste     Fill");
  for (int i = 0; i < shop.count; i++) {
    const Flow *a = &items[i]->totals;
    printf("  %-19.19s %10s %8d %7d %8d %7.1f%%\n", items[i]->name,
           cash(profit(a)), a->sold, a->requested - a->sold, a->waste, fill(a));
  }
  printf("  %s\n", line);
  show_flow(aggregate(&shop));
}
static Flow day_total(int day) {
  Flow a = {0};
  for (int i = 0; i < shop.count; i++)
    sum(&a, &shop.history[day - 1][i]);
  return a;
}
static void history(void) {
  heading("LAST 14 DAYS");
  puts("   Day   Sold   Lost   Waste   Received   Ordered      Profit");
  for (int d = shop.day > 14 ? shop.day - 13 : 1; d <= shop.day; d++) {
    Flow a = day_total(d);
    printf("  %4d %6d %6d %7d %10d %9d %11s\n", d, a.sold, a.requested - a.sold,
           a.waste, a.received, a.ordered, cash(profit(&a)));
  }
  if (!shop.day)
    puts("  Step one day to begin.");
}
#include "exports.h"
static int apply(void) {
  if (!valid_shop(&trial)) {
    puts("  Invalid settings. No changes made.");
    return 0;
  }
  if (!demo && (!write_state(BACKUP, &shop, sizeof shop) ||
                !write_state(STORE, &trial, sizeof trial))) {
    puts("  Save failed. Previous run retained.");
    return 0;
  }
  shop = trial;
  if (!demo && !journal())
    puts("  CSV unavailable. Close the spreadsheet and use Export to retry.");
  return 1;
}
static void advance(int n) {
  if (n < 1)
    return;
  if (n > DAYS - shop.day) {
    puts("  Run exceeds 1095 days. Export before resetting.");
    return;
  }
  trial = shop;
  Flow batch = {0};
  for (int i = 0; i < n; i++) {
    Flow a = step(&trial);
    sum(&batch, &a);
  }
  if (!apply())
    return;
  heading("SIMULATION RESULTS");
  printf("  Days %d to %d\n", shop.day - n + 1, shop.day);
  show_flow(batch);
  printf("  Arrivals %d units   Ordered %d units\n\n", batch.received,
         batch.ordered);
  printf("  Final day %d\n", shop.day);
  puts("  Product                Need  Sold  Lost  Waste  Stock  Ordered");
  for (int i = 0; i < shop.count; i++) {
    Flow a = shop.history[shop.day - 1][i];
    printf("  %-20.20s %5d %5d %5d %6d %6d %7d\n", shop.goods[i].name,
           a.requested, a.sold, a.requested - a.sold, a.waste, a.remaining,
           a.ordered);
  }
}
static int pick(int *v, const char *label, int low, int high) {
  int n = integer(label, low, high);
  if (n < 0)
    return 0;
  *v = n;
  return 1;
}
static int price(Money *v, const char *prompt, int zero) {
  Money n = amount(prompt, zero);
  if (n < 0)
    return 0;
  if (n > MAX_COST) {
    puts("  Maximum 99999.99.");
    return 0;
  }
  *v = n;
  return 1;
}
#include "planner.h"
static void product(void) {
  inventory();
  int i = find_product(&shop, integer("Product ID", 1, 999999));
  if (i < 0) {
    puts("  Product not found.");
    return;
  }
  Product *p = &shop.goods[i];
  heading(p->name);
  printf("  Cost %s   Price %s    Expected demand %.2f / day\n", cash(p->cost),
         cash(p->price), demand(p));
  printf("  Promotion %s   Tax %s   Shelf life %d days (0 = stable)\n",
         p->flags & ON_SALE ? "on" : "off",
         p->flags & TAX_EXEMPT ? "exempt" : "standard", p->life);
  show_flow(p->totals);
  for (int j = 0; j < p->batches; j++)
    printf("  Lot %d    %d units    Last sale day %d (0 = none)\n", j + 1,
           p->lots[j].qty, p->lots[j].expires);
  int gap = threshold(p, &shop.policy) - p->stock - incoming(p);
  printf("  Stock position %d   Reorder point %d   %s\n",
         p->stock + incoming(p), threshold(p, &shop.policy),
         gap >= 0 ? "At threshold" : "Above threshold");
  if (p->custom_qty)
    printf("  Custom plan   Order %d at %d or below\n", p->custom_qty,
           p->custom_point);
  char op = key("[P] Price   [T] Promotion   [F] Find plan   [G] Global plan");
  if (op == 'F') {
    plan(i);
    return;
  }
  if (op == 'G') {
    trial = shop;
    trial.goods[i].custom_qty = 0;
    if (confirm())
      apply();
    return;
  }
  trial = shop;
  Product *q = &trial.goods[i];
  if (op == 'T')
    q->flags ^= ON_SALE;
  else if (op != 'P' || !price(&q->price, "New price", 0))
    return;
  printf("  Expected demand %.2f per day from next day\n", demand(q));
  if (confirm())
    apply();
}
static void add_product(void) {
  if (shop.count == PRODUCTS) {
    puts("  Catalog full.");
    return;
  }
  Product p = {0};
  int qty;
  if (shop.day == DAYS) {
    puts("  Reset before adding a product.");
    return;
  }
  if (!pick(&p.id, "Unique ID", 1, 999999))
    return;
  if (find_product(&shop, p.id) >= 0) {
    puts("  Duplicate product ID.");
    return;
  }
  ask("Product name", p.name, sizeof p.name);
  if (!*p.name || !price(&p.cost, "Base cost", 1) ||
      !price(&p.price, "Price", 0) || !pick(&qty, "Opening units", 0, 100000) ||
      !pick(&p.life, "Shelf life in days (0 = stable)", 0, LIFE))
    return;
  if (p.life)
    p.flags |= PERISHABLE;
  if (key("Tax exempt? [y/N]") == 'Y')
    p.flags |= TAX_EXEMPT;
  p.added = shop.day;
  receive(&p, qty, shop.day + 1);
  trial = shop;
  trial.goods[trial.count++] = p;
  if (confirm())
    apply();
}
static int policy(Policy *r) {
  return pick(&r->point, "Reorder at or below", 0, 10000) &&
         pick(&r->quantity, "Units per order", 1, 10000) &&
         pick(&r->low, "Minimum lead days", 1, LEAD) &&
         pick(&r->high, "Maximum lead days", r->low, LEAD) &&
         price(&r->fee, "Fee per order", 1);
}
static void compare(void) {
  if (shop.day == DAYS) {
    puts("  Run complete. Export before resetting.");
    return;
  }
  int n = integer("Compare over how many days", 1, DAYS - shop.day);
  if (n < 1)
    return;
  puts("  Global settings only. Product overrides remain active.");
  Policy other = shop.policy;
  if (!policy(&other))
    return;
  Flow scores[2] = {{0}};
  for (int i = 0; i < 2; i++) {
    trial = shop;
    if (i)
      trial.policy = other;
    for (int d = 0; d < n; d++) {
      Flow a = step(&trial);
      sum(&scores[i], &a);
    }
  }
  heading("SAME DEMAND / TWO PLANS");
  printf("  Next %d days   Demand %d units   Current day %d unchanged\n\n", n,
         scores[0].requested, shop.day);
  puts("  CURRENT");
  show_flow(scores[0]);
  puts("\n  ALTERNATIVE");
  show_flow(scores[1]);
  printf("\n  Profit difference %s     Fill change %+.1f points\n",
         cash(profit(&scores[1]) - profit(&scores[0])),
         fill(&scores[1]) - fill(&scores[0]));
  if (key("Apply alternative policy only? [y/N]") == 'Y') {
    trial = shop;
    trial.policy = other;
    apply();
  }
}
int main(int argc, char **argv) {
  setup();
  if (argc == 2 && !strcmp(argv[1], "--demo"))
    demo = 1;
  else if (argc != 1) {
    puts("Usage: MiniMarket [--demo]");
    return 1;
  }
  if (!demo && !exclusive()) {
    puts("Store already open or folder is read-only.");
    return 1;
  }
  int state = demo ? 0 : read_state(STORE, &shop, sizeof shop);
  if (state < 0 || (state && !valid_shop(&shop))) {
    puts("  Damaged or incompatible state. Restore market.bak?");
    if (read_state(BACKUP, &trial, sizeof trial) != 1 || !valid_shop(&trial) ||
        !confirm() || !write_state(STORE, &trial, sizeof trial))
      return 1;
    shop = trial;
  } else if (!state) {
    if (!start(&shop)) {
      puts("  Check inventory.csv and config.txt. No state created.");
      return 1;
    }
    if (!demo && !write_state(STORE, &shop, sizeof shop)) {
      perror("Cannot create state");
      return 1;
    }
  }
  if (!demo && !journal())
    puts("  Log unavailable. Use export to retry.");
  for (;;) {
    home();
    char op = key("Choose");
    switch (op) {
    case '1': {
      char msg[90];
      snprintf(msg, sizeof msg, "Days to run (suggested %d)", shop.policy.days);
      advance(integer(msg, 1, DAYS));
      break;
    }
    case '2':
      advance(1);
      break;
    case '3':
      rank_report();
      break;
    case '4':
      orders();
      break;
    case '5':
      inventory();
      break;
    case '6':
      product();
      break;
    case '7':
      trial = shop;
      if (policy(&trial.policy) && confirm())
        apply();
      break;
    case '8':
      compare();
      break;
    case '9':
      export_report();
      break;
    case 'A':
      add_product();
      break;
    case 'W':
      risks();
      break;
    case 'H':
      history();
      break;
    case 'U':
      if (demo || read_state(BACKUP, &trial, sizeof trial) != 1 ||
          !valid_shop(&trial))
        puts("  No valid backup.");
      else {
        puts("  Replace store with previous save?");
        if (confirm())
          apply();
      }
      break;
    case 'R':
      puts("  Reset to input files or sample stock. This replaces the current "
           "run and log.");
      if (confirm()) {
        if (start(&trial))
          apply();
        else
          puts("  Invalid inputs. Current run retained.");
      }
      break;
    case 'E':
      return 0;
    default:
      puts("  Choose a listed key.");
    }
    pause_view();
  }
}

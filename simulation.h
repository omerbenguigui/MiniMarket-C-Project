#include "console.h"
#ifndef SIMULATION_H
#define SIMULATION_H
#include <math.h>
#define PRODUCTS 128
#define DAYS 1095
#define LIFE 90
#define LEAD 30
#define MAX_COST 9999999
enum { PERISHABLE = 1, ON_SALE = 2, TAX_EXEMPT = 4 };
typedef struct {
  int point, quantity, low, high, days, tax;
  Money fee;
  uint32_t seed;
} Policy;
typedef struct {
  int qty, expires;
} Batch;
typedef struct {
  int placed, due, qty;
} Order;
typedef struct {
  int requested, sold, waste, received, ordered, eta, remaining;
  Money revenue, cogs, fees, loss, tax;
} Flow;
typedef struct {
  int id, stock, flags, life, batches, pending;
  int added, custom_point, custom_qty;
  char name[64];
  Money cost, price;
  Batch lots[LIFE + 1];
  Order orders[LEAD];
  Flow totals;
} Product;
typedef struct {
  int day, count;
  Policy policy;
  Product goods[PRODUCTS];
  Flow history[DAYS][PRODUCTS];
} Shop;
static Shop shop, trial;
static Money profit(const Flow *a) {
  return a->revenue - a->cogs - a->loss - a->fees;
}
static double fill(const Flow *a) {
  return a->requested ? 100.0 * a->sold / a->requested : 100.0;
}
static void sum(Flow *a, const Flow *b) {
  a->requested += b->requested;
  a->sold += b->sold;
  a->waste += b->waste;
  a->received += b->received;
  a->ordered += b->ordered;
  a->revenue += b->revenue;
  a->cogs += b->cogs;
  a->fees += b->fees;
  a->loss += b->loss;
  a->tax += b->tax;
}
static Flow aggregate(const Shop *s) {
  Flow a = {0};
  for (int i = 0; i < s->count; i++)
    sum(&a, &s->goods[i].totals);
  return a;
}
static int incoming(const Product *p) {
  int n = 0;
  for (int i = 0; i < p->pending; i++)
    n += p->orders[i].qty;
  return n;
}
/* Each SKU/day draws from independent deterministic streams. Changing
   the order policy must not change the comparison's customer demand. */
static uint32_t draw(uint32_t *x) {
  *x += 0x9e3779b9u;
  uint32_t v = *x;
  v = (v ^ (v >> 16)) * 0x7feb352du;
  v = (v ^ (v >> 15)) * 0x846ca68bu;
  return v ^ (v >> 16);
}
static uint32_t stream(const Shop *s, const Product *p) {
  uint32_t x = s->policy.seed + 0x45d9f3bu * (uint32_t)p->id;
  return draw(&x) ^ ((uint32_t)s->day * 0x85ebca6bu);
}
static double demand(const Product *p) {
  double rate = (p->life ? 6.0 : 3.5) * 1200.0 / ((double)p->price + 400.0);
  if (p->flags & ON_SALE)
    rate *= 1.25;
  return fmin(18.0, fmax(.2, rate));
}
static int sample(const Product *p, uint32_t x) {
  double bound = exp(-demand(p)), v = 1;
  int n = 0;
  while ((v *= (draw(&x) + 0.5) / 4294967296.0) > bound && n < 1000)
    n++;
  return n;
}
/* Every lot of a given product has the same shelf life. Arrival order
   therefore also sorts the last sellable day. */
static void receive(Product *p, int qty, int day) {
  if (!qty)
    return;
  int expiry = p->life ? day + p->life - 1 : 0;
  if (p->batches && p->lots[p->batches - 1].expires == expiry)
    p->lots[p->batches - 1].qty += qty;
  else
    p->lots[p->batches++] = (Batch){qty, expiry};
  p->stock += qty;
}
static void take(Product *p, int qty) {
  while (qty > 0) {
    Batch *first = p->lots;
    int n = qty < first->qty ? qty : first->qty;
    qty -= n;
    p->stock -= n;
    first->qty -= n;
    if (!first->qty) {
      p->batches--;
      memmove(first, first + 1, (size_t)p->batches * sizeof *first);
    }
  }
}
static int threshold(const Product *p, const Policy *c) {
  return p->custom_qty ? p->custom_point : c->point;
}
static Flow step(Shop *s) {
  int day = ++s->day;
  Flow daily = {0};
  Policy rule = s->policy;
  for (int i = 0; i < s->count; i++) {
    Product *p = &s->goods[i];
    Flow a = {0};
    while (p->pending && p->orders[0].due == day) {
      a.received += p->orders[0].qty;
      p->pending--;
      memmove(p->orders, p->orders + 1, (size_t)p->pending * sizeof(Order));
    }
    receive(p, a.received, day);
    uint32_t random = stream(s, p);
    a.requested = sample(p, random);
    a.sold = a.requested < p->stock ? a.requested : p->stock;
    take(p, a.sold);
    if (p->life && p->batches && p->lots[0].expires == day) {
      a.waste = p->lots[0].qty;
      take(p, a.waste);
    }
    a.revenue = p->price * a.sold;
    a.cogs = p->cost * a.sold;
    a.loss = p->cost * a.waste;
    a.tax = (p->flags & TAX_EXEMPT) ? 0 : (a.revenue * rule.tax + 5000) / 10000;
    if (p->stock + incoming(p) <= threshold(p, &rule)) {
      random ^= 0x32ce61d7u;
      int lead = rule.low +
                 (int)(draw(&random) % (unsigned)(rule.high - rule.low + 1));
      a.ordered = p->custom_qty ? p->custom_qty : rule.quantity;
      a.eta = day + lead;
      a.fees = rule.fee;
      int j = p->pending++;
      while (j > 0 && p->orders[j - 1].due > a.eta) {
        p->orders[j] = p->orders[j - 1];
        j--;
      }
      p->orders[j] = (Order){day, a.eta, a.ordered};
    }
    a.remaining = p->stock;
    sum(&daily, &a);
    sum(&p->totals, &a);
    s->history[day - 1][i] = a;
  }
  return daily;
}
static int find_product(const Shop *s, int id) {
  for (int i = 0; i < s->count; i++)
    if (s->goods[i].id == id)
      return i;
  return -1;
}
static int valid_shop(const Shop *s) {
  Policy c = s->policy;
  if (c.point < 0 || c.point > 10000 || c.quantity < 1 || c.quantity > 10000 ||
      c.low < 1 || c.high < c.low || c.high > LEAD || c.fee < 0 ||
      c.fee > MAX_COST || c.tax < 0 || c.tax > 10000 || c.days < 1 ||
      c.days > DAYS || !c.seed || s->count < 1 || s->count > PRODUCTS ||
      s->day < 0 || s->day > DAYS)
    return 0;
  for (int i = 0; i < s->count; i++) {
    const Product *p = &s->goods[i];
    if (p->added < 0 || p->added > s->day || p->custom_point < 0 ||
        p->custom_point > 10000 || p->custom_qty < 0 || p->custom_qty > 10000 ||
        p->id < 1 || find_product(s, p->id) != i ||
        !valid_text(p->name, sizeof p->name) || p->price < 1 ||
        p->price > MAX_COST || p->cost < 0 || p->cost > MAX_COST ||
        p->flags < 0 || p->flags > 7 || p->life < 0 || p->life > LIFE ||
        !!p->life != !!(p->flags & PERISHABLE) || p->batches < 0 ||
        p->batches > (p->life ? p->life : 1) || p->pending < 0 ||
        p->pending > LEAD)
      return 0;
    int n = 0, prior = 0;
    for (int j = 0; j < p->batches; j++) {
      Batch b = p->lots[j];
      if (b.qty < 1 || b.qty > 100000 ||
          (p->life ? (b.expires <= prior || b.expires <= s->day ||
                      b.expires > s->day + p->life)
                   : b.expires != 0))
        return 0;
      n += b.qty;
      prior = b.expires;
    }
    if (n != p->stock || n > 100000)
      return 0;
    int due = s->day + 1;
    for (int j = 0; j < p->pending; j++) {
      Order o = p->orders[j];
      if (o.qty < 1 || o.qty > 10000 || o.due < due || o.due > s->day + LEAD)
        return 0;
      due = o.due;
    }
    Flow totals = {0};
    for (int d = 0; d < s->day; d++) {
      const Flow *a = &s->history[d][i];
      if (a->requested < 0 || a->requested > 1000 || a->sold < 0 ||
          a->sold > a->requested || a->waste < 0 || a->waste > 100000 ||
          a->received < 0 || a->received > 100000 || a->ordered < 0 ||
          a->ordered > 10000 || a->remaining < 0 || a->remaining > 100000 ||
          a->revenue < 0 || a->revenue > MAX_COST * 1000LL || a->tax < 0 ||
          a->tax > a->revenue || a->fees < 0 || a->fees > MAX_COST ||
          a->loss != p->cost * a->waste || a->cogs != p->cost * a->sold)
        return 0;
      sum(&totals, a);
    }
    const Flow *b = &p->totals;
    if (b->requested != totals.requested || b->sold != totals.sold ||
        b->waste != totals.waste || b->revenue != totals.revenue ||
        b->loss != totals.loss || b->tax != totals.tax ||
        b->fees != totals.fees || b->cogs != totals.cogs ||
        b->ordered != totals.ordered || b->received != totals.received)
      return 0;
  }
  return 1;
}
#endif

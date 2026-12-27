#include "simulation.h"
static char *trim(char *s) {
  while (isspace((unsigned char)*s))
    s++;
  size_t n = strlen(s);
  while (n && isspace((unsigned char)s[n - 1]))
    s[--n] = 0;
  return s;
}
static int parse_config(Policy *c, char *s) {
  char *val = strchr(s, '=');
  if (!val)
    return 0;
  *val++ = 0;
  val = trim(val);
  s = trim(s);
  for (char *p = s; *p; p++)
    *p = (char)tolower((unsigned char)*p);
  if (!strcmp(s, "days"))
    return number(val, 1, DAYS, &c->days);
  if (!strcmp(s, "s") || !strcmp(s, "reorder_point"))
    return number(val, 0, 10000, &c->point);
  if (!strcmp(s, "q") || !strcmp(s, "order_quantity"))
    return number(val, 1, 10000, &c->quantity);
  if (!strcmp(s, "leadtimemin"))
    return number(val, 1, LEAD, &c->low);
  if (!strcmp(s, "leadtimemax"))
    return number(val, 1, LEAD, &c->high);
  if (!strcmp(s, "ordercostfixed"))
    return decimal(val, &c->fee) && c->fee <= MAX_COST;
  if (!strcmp(s, "taxrate")) {
    Money v;
    if (!decimal(val, &v) || v > 100)
      return 0;
    c->tax = (int)v * 100;
    return 1;
  }
  if (!strcmp(s, "seed")) {
    int v;
    if (!number(val, 1, 999999999, &v))
      return 0;
    c->seed = (uint32_t)v;
    return 1;
  }
  return 0;
}
static int parse_flags(char *s, int *bits) {
  if (number(s, 0, 7, bits))
    return 1;
  for (char *p = s; *p; p++)
    *p = (char)toupper((unsigned char)*p);
  *bits = 0;
  for (;;) {
    char *next = strchr(s, '|');
    if (next)
      *next++ = 0;
    s = trim(s);
    if (!strcmp(s, "PERISHABLE"))
      *bits |= PERISHABLE;
    else if (!strcmp(s, "ON_SALE"))
      *bits |= ON_SALE;
    else if (!strcmp(s, "TAX_EXEMPT"))
      *bits |= TAX_EXEMPT;
    else
      return 0;
    if (!next)
      return 1;
    s = next;
  }
}
static int parse_row(Shop *s, char *row) {
  char *cols[7];
  int n = 0;
  while (row) {
    if (n == 7)
      return 0;
    char *next = strchr(row, ',');
    if (next)
      *next++ = 0;
    cols[n++] = trim(row);
    row = next;
  }
  Product p = {0};
  int qty;
  if (s->count == PRODUCTS || n < 6 || !number(cols[0], 1, 999999, &p.id) ||
      find_product(s, p.id) >= 0 || !clean(cols[1]) ||
      strlen(cols[1]) >= sizeof p.name || !decimal(cols[2], &p.cost) ||
      !decimal(cols[3], &p.price) || p.price == 0 || p.price > MAX_COST ||
      p.cost > MAX_COST || !number(cols[4], 0, 100000, &qty) ||
      !parse_flags(cols[5], &p.flags))
    return 0;
  strcpy(p.name, cols[1]);
  p.life = p.flags & PERISHABLE ? 7 : 0;
  if (n == 7 && (!number(cols[6], 0, LIFE, &p.life) ||
                 !!p.life != !!(p.flags & PERISHABLE)))
    return 0;
  receive(&p, qty, 1);
  s->goods[s->count++] = p;
  return 1;
}
static int read_input(Shop *s, const char *path, int config) {
  FILE *f = fopen(path, "r");
  if (!f)
    return errno == ENOENT ? 0 : -1;
  char buf[512];
  int n = 0, ok = 1, header = !config;
  while (fgets(buf, sizeof buf, f)) {
    n++;
    if (!strchr(buf, '\n') && !feof(f)) {
      ok = 0;
      break;
    }
    char *row = trim(buf);
    if (n == 1 && !strncmp(row, "\xef\xbb\xbf", 3))
      row = trim(row + 3);
    if (!*row || *row == '#')
      continue;
    if (header) {
      // Never silently discard a product when the header is missing.
      char *comma = strchr(row, ',');
      if (comma)
        *comma = 0;
      char *key = trim(row);
      if (!comma || strlen(key) != 2 || tolower((unsigned char)key[0]) != 'i' ||
          tolower((unsigned char)key[1]) != 'd') {
        ok = 0;
        break;
      }
      header = 0;
      continue;
    }
    if (!(config ? parse_config(&s->policy, row) : parse_row(s, row))) {
      ok = 0;
      break;
    }
  }
  if (ferror(f))
    ok = 0;
  fclose(f);
  if (!ok)
    printf("  Invalid %s at line %d.\n", path, n);
  return ok ? 1 : -1;
}
static int start(Shop *s) {
  memset(s, 0, sizeof *s);
  s->policy = (Policy){15, 40, 2, 4, 30, 1700, 1500, 2026};
  if (!demo && read_input(s, "config.txt", 1) < 0)
    return 0;
  int loaded = demo ? 0 : read_input(s, "inventory.csv", 0);
  if (loaded < 0)
    return 0;
  if (!loaded) {
    char rows[][80] = {
        "101,Milk 1L,6,8,50,PERISHABLE,7", "102,Bread,5,7.50,40,0,0",
        "204,Strawberries,20,28,20,PERISHABLE,4", "305,Olive Oil,23,35,15,0,0"};
    for (int i = 0; i < 4; i++)
      if (!parse_row(s, rows[i]))
        return 0;
  }
  return valid_shop(s);
}

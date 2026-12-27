"use strict";
const $ = (s) => document.querySelector(s),
  app = $("#app"),
  dlg = $("#modal"),
  title = document.body.dataset.product;
const token = location.hash.slice(1) || sessionStorage.getItem("studio");
sessionStorage.setItem("studio", token);
history.replaceState(null, "", "/");
let S = {},
  D = {},
  V = "home",
  branch = "Main",
  month = "",
  cart = Object.create(null),
  reg = false,
  timer,
  busy = false;
const money = (v) =>
  new Intl.NumberFormat("en-US", {
    minimumFractionDigits: 2,
    maximumFractionDigits: 2,
  }).format(v / 100);
const h = (v) =>
  String(v ?? "").replace(
    /[&<>"']/g,
    (x) =>
      ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[
        x
      ],
  );
const fmt = (d) => money(d),
  opt = (arr, sel) =>
    arr
      .map((v) => {
        const [k, n] = Array.isArray(v) ? v : [v, v];
        return (
          '<option value="' +
          h(k) +
          '" ' +
          (String(sel) === String(k) ? "selected" : "") +
          ">" +
          h(n) +
          "</option>"
        );
      })
      .join("");
const icons = {
  home: "M3 11 12 3l9 8v10H3Z M9 21v-7h6v7",
  ledger: "M4 3h16v18H4zM8 9h8m-8 5h8",
  cash: "M3 5h18v14H3ZM6 12h1m10 0h1M12 9a3 3 0 1 0 .1 0",
  team: "M8 4a4 4 0 1 0 .1 0M2 21v-3q6-7 12 0v3M16 5q7 4 0 8m1 3q5 0 5 5",
  stock: "M3 7l9-4 9 4v10l-9 4-9-4ZM3 7l9 4 9-4m-9 4v10",
  scan: "M3 9V4h5m8 0h5v5m0 6v5h-5M8 20H3v-5M7 9v6m5-6v6m5-6v6",
  cloud: "M6 18a5 5 0 0 1 0-10 7 7 0 0 1 13 2 4 4 0 0 1-1 8Z",
  graph: "M3 3v18h18M7 16l4-6 4 2 6-8",
  exit: "M11 3H4v18h7m5-14 5 5-5 5M8 12h13",
};
const icon = (k) =>
  '<svg width="19" height="19" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="' +
  icons[k] +
  '"/></svg>';
const btn = (label, act, cl = "", arg = "") =>
  '<button type="button" class="' +
  cl +
  '" data-act="' +
  act +
  '" data-arg="' +
  h(arg) +
  '">' +
  label +
  "</button>";
const logo =
  '<div class="logo"><i>' +
  icon(title === "MiniMarket" ? "stock" : "graph") +
  "</i>" +
  (title === "MiniMarket" ? "MiniMarket" : "Budget Manager") +
  "</div>";
const row = (...xs) => '<div class="row">' + xs.join("") + "</div>",
  panel = (label, html, cl = "") =>
    '<section class="panel ' +
    cl +
    '"><h2>' +
    label +
    "</h2>" +
    html +
    "</section>";
const metric = (t, x, sub = "") =>
  '<div class="metric"><small>' +
  t +
  "</small><strong>" +
  x +
  "</strong><small>" +
  sub +
  "</small></div>";
const metrics = (...a) => '<div class="metrics">' + a.join("") + "</div>";
const table = (head, rows) =>
  rows.length
    ? '<div class="table"><table><thead><tr>' +
      head
        .split("|")
        .map((x) => "<th>" + x + "</th>")
        .join("") +
      "</tr></thead><tbody>" +
      rows
        .map(
          (r) => "<tr>" + r.map((x) => "<td>" + x + "</td>").join("") + "</tr>",
        )
        .join("") +
      "</tbody></table></div>"
    : '<div class="empty">No records yet.</div>';
const line = (a, b) =>
  '<div class="line"><span>' + a + "</span><b>" + b + "</b></div>";
const tag = (s, w = false) =>
  '<span class="badge ' + (w ? "warn" : "") + '">' + h(s) + "</span>";
const heading = (label, tools = "") =>
  '<div class="heading"><div><span class="kicker">' +
  h(S.title) +
  " / " +
  h(branch) +
  "</span><h1>" +
  label +
  "</h1></div>" +
  tools +
  "</div>";
const select = (id, a, v) =>
  '<select id="' + id + '" aria-label="' + id + '">' + opt(a, v) + "</select>";
function notice(s) {
  const el = $("#toast");
  clearTimeout(timer);
  el.textContent = s;
  timer = setTimeout(() => (el.textContent = ""), 4300);
}
function error(e) {
  const box = dlg.open
    ? dlg.querySelector(".error")
    : app.querySelector(".error");
  if (box) box.textContent = e.message;
  else notice(e.message);
}
async function api(op, p = {}) {
  const r = await fetch("/api", {
    method: "POST",
    headers: { "Content-Type": "application/json", "X-Studio": token },
    body: JSON.stringify({
      op,
      firm: S.firm,
      version: S.version,
      monthView: month,
      branch,
      ...p,
    }),
  });
  const d = await r.json();
  if (!r.ok) throw Error(d.error);
  return d;
}
async function update(op = "view", p = {}) {
  const old = S.firm,
    d = await api(op, p);
  if (op === "close") {
    app.innerHTML = "<main><h1>Studio closed</h1></main>";
    return;
  }
  if (op === "console") return;
  if (d.notice) {
    dlg.close();
    notice(d.notice);
    return;
  }
  S = d;
  if (!d.user) {
    reg = false;
    month = "";
    basket = {};
    dlg.innerHTML = "";
  }
  D = S.data || {};
  if (
    old !== S.firm ||
    !S.user ||
    (V === "team" && S.role !== "Owner") ||
    (S.role === "Employee" && !["pos", "items"].includes(V)) ||
    (S.role === "Accountant" && V === "pos")
  ) {
    cart = Object.create(null);
    branch = "Main";
    V =
      S.role === "Employee" || (title === "MiniMarket" && S.role === "Owner")
        ? "pos"
        : "home";
  }
  if (!month && S.today) month = S.today.slice(0, 7);
  if (op === "checkout") cart = Object.create(null);
  if (dlg.open) dlg.close();
  render();
  if (!S.user) return;
  if (op === "checkout") receipt(D.last || D.receipts.at(-1));
  else if (op === "return")
    notice("Refund recorded • " + money(D.returns.at(-1).refund));
  else if (!["view", "login", "register", "switch", "logout"].includes(op))
    notice(op === "sync" ? "Encrypted snapshot uploaded." : "Done");
}
const owner = () => S.role === "Owner",
  finance = () => S.role !== "Employee";
function login() {
  return (
    '<div class="login"><section class="intro">' +
    logo +
    '<h1>One store.<br>One balance.</h1><p>Follow each sale from the shelf to your monthly results.</p><div class="chart">' +
    [25, 37, 31, 55, 47, 62, 52, 76, 71, 94]
      .map((x) => '<div class="bar"><i style="height:' + x + '%"></i></div>')
      .join("") +
    '</div></section><section class="signin"><div><span class="kicker">Business Studio / Local access</span><h1>' +
    (reg ? "Create an account" : "Welcome back") +
    '</h1><p class="muted">Local accounts stay on this computer. For a new device, create a local account first and open Cloud.</p><form data-op="' +
    (reg ? "register" : "login") +
    '"><label>Username<input name="user" autocomplete="username" maxlength="40" required></label><label>Password · 10+ characters<input type="password" minlength="10" name="password" autocomplete="' +
    (reg ? "new-password" : "current-password") +
    '" required></label><div class="error"></div><button class="primary">' +
    (reg ? "Create local account" : "Sign in") +
    "</button></form>" +
    btn(reg ? "Sign in instead" : "Create local account", "toggle", "text") +
    btn("C console", "console", "text") +
    btn("Exit", "close", "text") +
    "</div></section></div>"
  );
}
function render() {
  if (!S.user) {
    app.innerHTML = login();
    return;
  }
  let nav = (k, t, i) => btn(icon(i) + t, "nav", V === k ? "active" : "", k);
  let links =
    (finance()
      ? "<small>Finance</small>" +
        nav("home", "Overview", "home") +
        nav("books", "Ledger & debts", "ledger") +
        nav("pay", "Payroll", "team") +
        nav("reports", "Performance", "graph")
      : "") +
    "<small>Retail</small>" +
    (S.role !== "Accountant" ? nav("pos", "Checkout", "scan") : "") +
    nav("items", "Inventory", "stock") +
    (finance()
      ? nav("supply", "Purchasing", "ledger") +
        nav("customers", "Sales & loyalty", "cash") +
        nav("demand", "Forecast", "graph")
      : "") +
    (owner()
      ? "<small>Administration</small>" + nav("team", "Team & audit", "team")
      : "");
  let top =
    "<header>" +
    row(
      S.firms.length
        ? select(
            "business",
            S.firms.map((f) => [f.id, f.name]),
            S.firm,
          )
        : "",
      btn("+ Business", "create"),
      btn("Cloud", "cloud"),
    ) +
    row(
      S.firm ? select("branch", D.branches, branch) : "",
      btn("Refresh", "view"),
      '<div class="profile"><b>' +
        h(S.user) +
        "</b><small>" +
        h(S.role) +
        "</small></div>",
    ) +
    "</header>";
  let views = {
    home,
    books,
    pay,
    reports,
    pos,
    items,
    supply,
    customers,
    demand,
    team,
  };
  let view = S.firm
    ? views[V]()
    : panel(
        "Set up your workspace",
        "<p>Start with an empty business, explore a sample store or restore a cloud snapshot.</p>" +
          row(
            btn("New business", "create", "primary"),
            btn("Explore sample store", "sample"),
            btn("Cloud restore", "cloud"),
          ),
      );
  app.innerHTML =
    '<div class="shell"><aside>' +
    logo +
    (S.firm ? links : "") +
    '<div class="bottom"></div>' +
    btn(icon("ledger") + "C console", "console") +
    btn(icon("exit") + "Sign out", "logout") +
    btn("Close Studio", "close") +
    "</aside><main>" +
    top +
    '<div class="print-title">' +
    h(S.title) +
    " · " +
    h(V === "items" ? branch : month) +
    " · " +
    h(V === "reports" ? seriesKey : "") +
    "</div>" +
    '<div id="changed" role="status" hidden>New activity in this business. ' +
    btn("Review changes", "view", "primary") +
    "</div>" +
    view +
    "</main></div>";
  if (V === "pos" && $("#scan")) $("#scan").focus();
}
const period = () =>
  '<input id="period" aria-label="Month" type="month" min="1901-01" max="2198-12" value="' +
  h(month) +
  '">';
function chart(series) {
  const max = Math.max(...series.flatMap((p) => [p.income, p.cost]), 1);
  return (
    row(
      '<small><i class="dot ink"></i>Income</small>',
      '<small><i class="dot sand"></i>Costs</small>',
    ) +
    '<div class="chart">' +
    series
      .map(
        (p) =>
          '<div class="bar" title="' +
          p.period +
          " / " +
          fmt(p.income) +
          " vs " +
          fmt(p.cost) +
          '"><i style="height:' +
          (p.income / max) * 100 +
          '%"></i><i style="height:' +
          (p.cost / max) * 100 +
          '%"></i><small>' +
          new Date(p.period + "-01T12:00").toLocaleString("en", {
            month: "short",
          }) +
          "</small></div>",
      )
      .join("") +
    "</div>"
  );
}
let probing = false;
async function checkRevision() {
  if (probing || busy || !S.firm || document.hidden) return;
  const current = S;
  probing = true;
  try {
    const r = await api("revision");
    if (current !== S || busy) return;
    if (r.user !== S.user || r.firm !== S.firm || r.role !== S.role) {
      dlg.close();
      dlg.innerHTML = "";
      S = {};
      D = {};
      cart = Object.create(null);
      basket = {};
      reg = false;
      month = "";
      render();
      notice("Session or access changed. Sign in again.");
      return;
    }
    if (r.version !== S.version && $("#changed")) $("#changed").hidden = false;
  } catch {
    /* Keep drafts intact during a temporary connection failure. */
  } finally {
    probing = false;
  }
}
setInterval(checkRevision, 5000);
document.addEventListener("visibilitychange", checkRevision);
window.addEventListener("focus", checkRevision);
function trace(id) {
  const sale = D.receipts.find((r) => r.id === Number(id));
  const entries = D.ledger.filter((r) => r.receipt === sale.id);
  const total = (k) => entries.reduce((sum, r) => sum + r[k], 0);
  modal(
    "Receipt #" + sale.id + " · Ledger",
    line(h(sale.branch), h(sale.date)) +
      line("Sale less refunds", fmt(sale.total - sale.refunded)) +
      line("Cash flow", fmt(total("cash"))) +
      line("Gross profit", fmt(total("net"))) +
      ledger(entries, false) +
      btn("View receipt", "receipt", "primary", sale.id),
  );
}
const ledger = (rows, links = true) =>
  table(
    "Date|Category|Details|Cash flow|Profit impact",
    rows.map((r) => [
      h(r.date),
      h(r.kind),
      links && r.receipt ? btn(h(r.name), "trace", "", r.receipt) : h(r.name),
      fmt(r.cash),
      fmt(r.net),
    ]),
  );
function home() {
  const m = S.metrics,
    s = m.series.at(-1),
    g = D.targets[month],
    prev = m.series.at(-2);
  const target = (t, v, max) =>
    line(t, fmt(v) + " / " + fmt(max)) +
    '<progress max="' +
    max +
    '" value="' +
    Math.max(0, v) +
    '"></progress>';
  return (
    heading("Overview", row(period(), btn("+ Entry", "entry", "primary"))) +
    metrics(
      metric(
        "Net result",
        fmt(s.net),
        "vs last month  " + fmt(s.net - prev.net),
      ),
      metric("Income", fmt(s.income), "Before costs"),
      metric("Costs", fmt(s.cost), "Includes waste and payroll"),
      metric("Cash movement", fmt(s.cash), "Receipts less payments"),
    ) +
    '<div class="grid">' +
    panel("Six-month performance", chart(m.series)) +
    panel(
      "Monthly targets",
      (g
        ? target("Profit", s.net, g.goal) +
          target("Costs", s.cost, g.limit) +
          "<p>" +
          tag(
            s.cost > g.limit ? "Over limit" : "Within limit",
            s.cost > g.limit,
          ) +
          "</p>"
        : "<p>Set a profit goal and spending limit for this month.</p>") +
        btn("Set targets", "goal") +
        line("Next month estimate", fmt(m.forecast.income - m.forecast.cost)),
    ) +
    "</div>" +
    panel(
      "Latest activity",
      ledger(
        D.ledger
          .filter((r) => r.date.startsWith(month))
          .reverse()
          .slice(0, 7),
      ),
    )
  );
}
function books() {
  return (
    heading(
      "Ledger & debts",
      row(
        period(),
        btn("+ Entry", "entry", "primary"),
        btn("Recurring cost", "fixed"),
      ),
    ) +
    panel(
      "Open balances",
      table(
        "Party|Type|Due|Original|Outstanding|Payment",
        D.loans.map((l, i) => [
          h(l.name),
          l.kind,
          tag(l.due, l.left && l.due < S.today),
          fmt(l.original),
          fmt(l.left),
          l.left ? btn("Settle", "settle", "", i) : "Paid",
        ]),
      ),
    ) +
    panel(
      "Selected month",
      btn("Download CSV", "csv") +
        ledger(D.ledger.filter((x) => x.date.startsWith(month)).reverse()),
    )
  );
}
function pay() {
  let rows = D.shifts.filter((x) => x.date.startsWith(month)),
    totals = new Map();
  for (const r of rows) totals.set(r.name, (totals.get(r.name) || 0) + r.pay);
  return (
    heading(
      "Payroll",
      row(period(), btn("Print", "print"), btn("+ Shift", "shift", "primary")),
    ) +
    metrics(
      metric(
        "Gross payroll",
        fmt(rows.reduce((a, x) => a + x.pay, 0)),
        rows.length + " shifts",
      ),
      metric("Employees", totals.size),
      metric("Overtime hours", fmt(rows.reduce((a, x) => a + x.extra, 0))),
    ) +
    panel(
      "Employee totals",
      [...totals].map(([n, v]) => line(h(n), fmt(v))).join(""),
    ) +
    panel(
      "Shift register",
      table(
        "Date|Employee|Role|Rate|Hours|Overtime|Premium|Bonus|Pay",
        rows.map((r) => [
          r.date,
          h(r.name),
          h(r.role),
          fmt(r.rate),
          fmt(r.hours),
          fmt(r.extra),
          r.premium + "%",
          fmt(r.bonus),
          fmt(r.pay),
        ]),
      ),
    )
  );
}
function change(v, base) {
  return (
    fmt(v - base) +
    (base ? " (" + (((v - base) * 100) / Math.abs(base)).toFixed(1) + "%)" : "")
  );
}
let seriesKey = "net";
function trendPanel(series) {
  const choices = {
    net: "Profit",
    income: "Income",
    cost: "Costs",
    cash: "Cash flow",
  };
  const max = Math.max(1, ...series.map((r) => Math.abs(r[seriesKey])));
  return panel(
    "Six-month trend",
    row(
      ...Object.entries(choices).map(([key, title]) =>
        btn(title, "series", seriesKey === key ? "primary" : "", key),
      ),
    ) +
      '<div class="trend-list">' +
      series
        .map(
          (r) =>
            '<button class="trend-month" data-act="drill" data-arg="' +
            h(r.period) +
            '"><span>' +
            h(r.period) +
            '</span><span class="track"><span class="' +
            (r[seriesKey] < 0 ? "negative" : "positive") +
            '" style="width:' +
            Math.round((100 * Math.abs(r[seriesKey])) / max) +
            '%"></span></span><b>' +
            fmt(r[seriesKey]) +
            "</b></button>",
        )
        .join("") +
      "</div><small>Bar length shows magnitude. Select a month to review its ledger.</small>",
  );
}
function reports() {
  const m = S.metrics,
    f = m.forecast,
    now = m.series.at(-1);
  return (
    heading("Performance", row(period(), btn("Print / PDF", "print"))) +
    metrics(
      metric(
        "Next month estimate",
        fmt(f.income - f.cost),
        "Weighted average / 3 months",
      ),
      metric("Projected income", fmt(f.income)),
      metric("Projected costs", fmt(f.cost)),
      metric(
        "Open purchase commitments",
        fmt(D.ledger.reduce((a, x) => a + x.due, 0)),
      ),
    ) +
    trendPanel(m.series) +
    panel(
      "Month and year comparison",
      table(
        "Period|Income|Costs|Profit|Cash movement",
        [...m.series, m.prior, m.previousYear, m.annual].map((r) => [
          r.period,
          fmt(r.income),
          fmt(r.cost),
          fmt(r.net),
          fmt(r.cash),
        ]),
      ) +
        line("Month over month", change(now.net, m.series.at(-2).net)) +
        line("Change from same month last year", change(now.net, m.prior.net)) +
        line("Annual change", change(m.annual.net, m.previousYear.net)) +
        '<p class="muted">The last three months have weights 3, 2 and 1, including zero months. Annual results include all posted entries.</p>',
    )
  );
}
const options = () =>
  Object.entries(D.items || {}).map(([c, i]) => [c, c + " · " + i.name]);
const lots = (c) => D.lots.filter((l) => l.branch === branch && l.code === c);
const stock = (c) =>
  lots(c).reduce(
    (v, l) => v + (!l.expiry || l.expiry >= S.today ? l.qty : 0),
    0,
  );
const iconsFood = {
  Milk: "🥛",
  Bread: "🍞",
  Fruit: "🍓",
  Tea: "🍵",
  Coffee: "☕",
  Vegetables: "🥬",
  Pantry: "🫒",
  Other: "📦",
};
function pos() {
  let tiles = Object.entries(D.items)
    .map(
      ([code, i], j) =>
        '<button type="button" class="tile" data-act="add" data-arg="' +
        h(code) +
        '" ' +
        (stock(code) <= 0 ? "disabled" : "") +
        '><div class="image" style="background:' +
        ["#e3f1f4", "#f9ebce", "#f9e4e2", "#e0efdd"][j % 4] +
        '">' +
        (i.picture
          ? '<img alt="" src="' + h(i.picture) + '">'
          : iconsFood[i.icon]) +
        "</div><span>" +
        h(i.name) +
        "</span><span>" +
        fmt(i.price) +
        " " +
        (i.pair
          ? tag("1+1")
          : i.discount
            ? tag(i.discount + "% / " + i.threshold + "+ units")
            : "") +
        "</span><small>" +
        h(code) +
        " · " +
        stock(code) +
        " left</small></button>",
    )
    .join("");
  let a = Object.entries(cart);
  return (
    heading(
      "Checkout",
      owner()
        ? row(btn("+ Product", "item"), btn("+ Member", "member"))
        : btn("+ Member", "member"),
    ) +
    '<div class="grid"><div><input id="scan" placeholder="Scan barcode or search by name" aria-label="Product search"><div class="tiles">' +
    (tiles || "<p>Add a product first.</p>") +
    "</div></div>" +
    panel(
      "Current basket",
      a
        .map(([code, n]) =>
          line(
            h(D.items[code].name),
            row(
              btn("−", "minus", "qty", code),
              String(n),
              btn("+", "add", "qty", code),
            ),
          ),
        )
        .join("") +
        (a.length
          ? line(
              "Before discounts",
              fmt(a.reduce((v, [c, n]) => v + D.items[c].price * n, 0)),
            ) +
            row(btn("Review & pay", "basket", "primary"), btn("Clear", "clear"))
          : '<div class="empty">Choose a product or scan its barcode.</div>'),
      "cart",
    ) +
    "</div>"
  );
}
function items() {
  let ls = D.lots.filter((l) => l.branch === branch),
    recent = S.today;
  return (
    heading(
      "Inventory",
      row(
        owner()
          ? btn("+ Branch", "branch") +
              btn("Transfer", "transfer") +
              btn("+ Product", "item", "primary")
          : "",
        S.role !== "Accountant" ? btn("Count", "stocktake") : "",
      ),
    ) +
    panel(
      "Stock by product",
      btn("Inventory CSV", "inventoryCSV") +
        btn("Print / PDF", "print") +
        table(
          "Product|Barcode|Available|Price|Status|Details",
          Object.entries(D.items).map(([c, i]) => [
            h(i.name),
            h(c),
            stock(c),
            fmt(i.price),
            tag(
              stock(c) ? (stock(c) < 6 ? "Low" : "Available") : "Out",
              stock(c) < 6,
            ),
            owner() ? btn("Pricing", "promo", "", c) : "",
          ]),
        ),
    ) +
    panel(
      "Lots in " + h(branch),
      (owner() ? btn("Write off expired", "expire") : "") +
        table(
          "Product|Units|Last sale date|Status",
          ls.map((l) => [
            h(D.items[l.code].name),
            l.qty,
            l.expiry || "—",
            !l.expiry
              ? "Stable"
              : l.expiry < recent
                ? tag("Expired", true)
                : new Date(l.expiry) - new Date(recent) <= 259200000
                  ? tag("Due soon", true)
                  : "Available",
          ]),
        ),
    ) +
    (finance()
      ? panel(
          "Stock discrepancies",
          table(
            "Date|Branch|Barcode|Difference|Reason",
            D.alerts
              .slice()
              .reverse()
              .map((r) => [
                r.date,
                h(r.branch),
                h(r.code),
                tag(r.delta, true),
                h(r.reason),
              ]),
          ),
        )
      : "")
  );
}
function supply() {
  return (
    heading(
      "Purchasing",
      owner()
        ? row(btn("+ Supplier", "supplier"), btn("+ Quote", "quote", "primary"))
        : "",
    ) +
    panel(
      "Price and delivery comparison",
      table(
        "Product|Supplier|Unit cost|Lead time|Order",
        D.quotes
          .map((q, i) => ({ ...q, i }))
          .sort((a, b) => a.code.localeCompare(b.code) || a.cost - b.cost)
          .map((q) => [
            h(D.items[q.code].name),
            h(q.supplier),
            fmt(q.cost),
            q.days + " days",
            owner() ? btn("Order", "order", "", q.i) : "",
          ]),
      ),
    ) +
    panel(
      "Purchase orders",
      table(
        "Supplier|Branch|Product|Units|Amount|ETA|Status",
        D.orders
          .map((o, i) => [
            h(o.supplier),
            h(o.branch),
            h(D.items[o.code].name),
            o.qty,
            fmt(o.cost * o.qty),
            o.eta,
            owner() && o.status === "Ordered"
              ? btn("Receive", "receive", "", i)
              : o.status,
          ])
          .reverse(),
      ),
    )
  );
}
function customers() {
  return (
    heading(
      "Sales & loyalty",
      owner() ? row(btn("+ Coupon", "coupon"), btn("+ Member", "member")) : "",
    ) +
    '<div class="grid">' +
    panel(
      "Members",
      table(
        "Customer|Points",
        Object.entries(D.members).map(([n, v]) => [h(n), v]),
      ),
    ) +
    panel(
      "Coupons",
      table(
        "Code|Discount|Through",
        Object.entries(D.coupons).map(([n, c]) => [
          h(n),
          c.percent + "%",
          c.until,
        ]),
      ),
    ) +
    "</div>" +
    panel(
      "Receipts",
      table(
        "Receipt|Date|Branch|Member|Paid|Refunds|Actions",
        D.receipts
          .map((r) => [
            r.id,
            r.date,
            h(r.branch),
            h(r.member),
            fmt(r.total),
            fmt(r.refunded),
            row(
              btn("View", "receipt", "", r.id),
              btn("Ledger", "trace", "", r.id),
              owner() ? btn("Return", "return", "", r.id) : "",
            ),
          ])
          .reverse(),
      ),
    ) +
    panel(
      "Refund history",
      table(
        "Date|Receipt|Product|Quantity|Refund",
        D.returns.map((r) => [
          r.date,
          r.receipt,
          h(r.code),
          r.qty,
          fmt(r.refund),
        ]),
      ),
    )
  );
}
function demand() {
  const days = Array.from({ length: 7 }, (_, j) =>
    new Date(Date.parse(S.today) + 86400000 * (j + 1)).toISOString().slice(5),
  );
  return (
    heading(
      "Demand forecast",
      owner() ? btn("+ Holiday", "holiday", "primary") : "",
    ) +
    panel(
      "Next seven days · all branches",
      table(
        "Product|Stock|" + days.join("|") + "|Total",
        S.demand.map((r) => [
          h(r.product),
          r.stock,
          ...r.week,
          tag(r.total, r.total > r.stock),
        ]),
      ) +
        '<p class="muted">Unit estimates combine recent sales (45%), weekday (35%) and quarter (20%). Includes recorded returns. Days without receipts count as zero after the first sale. Amber totals exceed available stock.</p>',
    ) +
    panel(
      "Holiday adjustments",
      table(
        "Date|Demand multiplier",
        Object.entries(D.holidays).map(([d, v]) => [d, v + "%"]),
      ),
    )
  );
}
function team() {
  return (
    heading("Team & audit", btn("Manage access", "access", "primary")) +
    panel(
      "Local team",
      table(
        "Username|Role",
        S.team.map((r) => [h(r.user), h(r.role)]),
      ) +
        '<p class="muted">Employees sell and count inventory. Accountants manage finance and read retail results. Only owners administer this business.</p>',
    ) +
    panel(
      "Activity log",
      table(
        "UTC|User|Action|Details",
        D.audit
          .slice()
          .reverse()
          .map((r) => [h(r.time), h(r.user), h(r.action), h(r.details)]),
      ),
    )
  );
}
function modal(name, body) {
  dlg.innerHTML =
    btn("×", "cancel", "close") +
    "<h2>" +
    name +
    '</h2><div class="error" role="alert"></div>' +
    body;
  if (!dlg.open) dlg.showModal();
}
function fld(name, label, type = "text", val = "", req = true) {
  return (
    "<label>" +
    label +
    (Array.isArray(type)
      ? '<select name="' +
        name +
        '" ' +
        (req ? "required" : "") +
        ">" +
        opt(type, val) +
        "</select>"
      : '<input name="' +
        name +
        '" type="' +
        type +
        '" ' +
        (type === "file"
          ? 'accept="image/*"'
          : type === "checkbox"
            ? val
              ? "checked"
              : ""
            : 'value="' + h(val) + '"') +
        " " +
        (req && type !== "checkbox" ? "required" : "") +
        (type === "number" ? ' step="0.01" min="0"' : "") +
        ">") +
    "</label>"
  );
}
function form(op, name, body, arg = "", label = "Save") {
  modal(
    name,
    '<form data-op="' +
      op +
      '" data-arg="' +
      h(arg) +
      '">' +
      body +
      '<button class="primary">' +
      label +
      "</button></form>",
  );
}
function openForm(op, arg) {
  const number = (k, n, v = "") => fld(k, n, "number", v),
    date = fld("date", "Date", "date", S.today),
    amount = number("amount", "Amount"),
    qty = number("qty", "Quantity", 1),
    name = fld("name", "Name"),
    code = fld("code", "Product", options()),
    expire = fld("expiry", "Last sale date (optional)", "date", "", false),
    m = fld("month", "Month", "month", month),
    i = D.items?.[arg],
    price = number("price", "Selling price", i ? i.price / 100 : ""),
    cost = number("cost", "Unit cost", 0);
  switch (op) {
    case "entry":
      return form(
        op,
        "Post a transaction",
        date +
          fld("kind", "Type", ["Income", "Expense", "Receivable", "Payable"]) +
          fld("name", "Description or counterparty") +
          amount +
          fld("due", "Due date for debts only", "date", S.today, false),
      );
    case "goal":
      return form(
        op,
        "Monthly targets",
        m + number("goal", "Profit goal") + number("limit", "Cost limit"),
      );
    case "fixed":
      return form(
        op,
        "Schedule recurring expense",
        name + m + amount + number("months", "Number of months", 12),
      );
    case "shift":
      return form(
        op,
        "Record employee shift",
        date +
          fld("name", "Employee") +
          fld("role", "Role") +
          number("hours", "Regular hours", 8) +
          number("rate", "Hourly rate") +
          number("extra", "Overtime hours", 0) +
          number("premium", "Overtime rate (%)", 150) +
          number("bonus", "Bonus", 0),
      );
    case "settle":
      return form(
        op,
        "Payment · " + h(D.loans[arg].name),
        number("amount", "Amount", D.loans[arg].left / 100),
        arg,
      );
    case "item":
      return form(
        op,
        "Add product",
        name +
          fld("code", "Barcode / SKU") +
          fld("icon", "Category", Object.keys(iconsFood)) +
          fld("picture", "Product photo (optional)", "file", "", false) +
          price +
          cost +
          number("qty", "Opening quantity", 0) +
          expire,
      );
    case "promo":
      return form(
        op,
        h(i.name),
        price +
          fld("pair", "Buy one, get one free", "checkbox", i.pair) +
          number(
            "threshold",
            "Minimum units for volume discount",
            i.threshold,
          ) +
          number("percent", "Discount (%)", i.discount),
        arg,
      );
    case "member":
    case "branch":
    case "supplier":
      return form(op, "Add " + op, name);
    case "coupon":
      return form(
        op,
        "New coupon",
        fld("name", "Code") +
          number("percent", "Discount (%)") +
          fld("until", "Valid through", "date", S.today),
      );
    case "holiday":
      return form(
        op,
        "Holiday adjustment",
        date + number("factor", "Demand % (100 = normal, 0 = closed)", 150),
      );
    case "transfer":
      return form(
        op,
        "Transfer from " + h(branch),
        code +
          qty +
          fld(
            "to",
            "Destination",
            D.branches.filter((x) => x !== branch),
          ),
      );
    case "quote":
      return form(
        op,
        "Supplier quote",
        fld("supplier", "Supplier", D.suppliers) +
          code +
          cost +
          number("days", "Delivery days"),
      );
    case "order":
      return form(
        op,
        "Order for " + h(branch),
        "<p>" +
          h(D.quotes[arg].supplier) +
          " · " +
          h(D.items[D.quotes[arg].code].name) +
          " / " +
          fmt(D.quotes[arg].cost) +
          "</p>" +
          qty,
        arg,
        "Record order",
      );
    case "receive":
      return form(
        op,
        "Receive shipment",
        expire + fld("due", "Due date (blank = paid now)", "date", "", false),
        arg,
      );
    case "stocktake":
      return form(
        op,
        "Reconcile physical count",
        code +
          number("actual", "Count including expired stock") +
          cost +
          expire +
          fld("reason", "Reason for discrepancy") +
          "<small>Cost and date apply only to extra units. Missing stock is taken from oldest lots.</small>",
      );
    case "return": {
      let r = D.receipts[arg - 1];
      return form(
        op,
        "Return · #" + r.id,
        fld(
          "code",
          "Product",
          r.lines
            .filter((l) => l.returned < l.qty)
            .map((l) => [
              l.code,
              l.name + " · " + (l.qty - l.returned) + " remaining",
            ]),
        ) +
          qty +
          fld("discard", "Discard damaged goods", "checkbox"),
        arg,
        "Record cash refund",
      );
    }
    case "access":
      return form(
        op,
        "Local access",
        fld("name", "Registered local username") +
          fld("role", "Access", ["Employee", "Accountant", "Remove"]),
      );
    case "basket":
      return form(
        "quote_sale",
        "Discounts & loyalty",
        fld(
          "member",
          "Member",
          [
            ["", "Guest"],
            ...Object.entries(D.members).map(([n, v]) => [
              n,
              n + " · " + v + " points",
            ]),
          ],
          "",
          false,
        ) +
          number("points", "Use points (100 = 1.00)", 0) +
          fld("coupon", "Coupon", "text", "", false),
        "",
        "Review total",
      );
    case "sync":
    case "restore":
      return form(
        op,
        op === "sync"
          ? "Upload encrypted snapshot"
          : "Restore as a new business",
        fld("slot", "Slot (1–20)", "number", 1) +
          fld(
            "secret",
            "Separate encryption passphrase · 12+ characters",
            "password",
          ) +
          "<small>Keep your passphrase safe. It cannot be recovered. Use the same one on the other device. Local team permissions stay on this device.</small>",
        "",
        op === "sync" ? "Upload current business" : "Restore a copy",
      );
  }
}
function cloudView() {
  if (S.cloud)
    return modal(
      "Cloud vault",
      "<p>Signed in. Sync one business per slot. Restore creates a separate local copy.</p>" +
        row(
          owner() ? btn("Upload snapshot", "sync", "primary") : "",
          btn("Restore", "restore"),
          btn("Disconnect", "cloudLogout"),
        ) +
        (S.slots
          ?.map((x) => line("Slot " + x.slot, "Version " + x.version))
          .join("") || ""),
    );
  modal(
    "Cloud vault",
    '<p>Optional encrypted transfers via Supabase. Use a separate email login. Verify your email before signing in.</p><form data-op="cloudLogin">' +
      fld("email", "Email", "email") +
      fld("password", "Cloud password · 12+ characters", "password") +
      '<button class="primary">Sign in online</button><button value="register">Register online</button></form>',
  );
}
function receipt(r) {
  modal(
    "Receipt #" + r.id,
    '<div class="receipt">' +
      line(h(S.title), h(r.branch)) +
      "<p>" +
      h(r.date) +
      "</p>" +
      r.lines
        .map((l) => line(l.qty + " × " + h(l.name), fmt(l.paid)))
        .join("") +
      line("Total", fmt(r.total)) +
      line("Cash", fmt(r.tender)) +
      line("Change", fmt(r.change)) +
      line("Points earned / used", r.earned + " / " + r.points) +
      line("Refunded", fmt(r.refunded)) +
      "</div>" +
      btn("Print receipt", "print", "primary"),
  );
}
let basket = {};
async function photo(f) {
  if (!f?.size) return "";
  if (f.size > 6000000) throw Error("Maximum image size is 6 MB");
  let im = await createImageBitmap(f),
    c = document.createElement("canvas");
  c.width = c.height = 220;
  let size = Math.min(im.width, im.height);
  c.getContext("2d").drawImage(
    im,
    (im.width - size) / 2,
    (im.height - size) / 2,
    size,
    size,
    0,
    0,
    220,
    220,
  );
  im.close();
  return c.toDataURL("image/jpeg", 0.76);
}
function csv() {
  const rows = [
    ["Date", "Category", "Description", "Cash", "Profit"],
    ...D.ledger
      .filter((r) => r.date.startsWith(month))
      .map((r) => [r.date, r.kind, r.name, r.cash / 100, r.net / 100]),
  ];
  exportRows(rows, "ledger-" + month);
}
function inventoryCSV() {
  exportRows(
    [
      ["Branch", "Barcode", "Product", "Available", "Price"],
      ...Object.entries(D.items).map(([code, item]) => [
        branch,
        code,
        item.name,
        stock(code),
        item.price / 100,
      ]),
    ],
    "inventory-" + S.today,
  );
}
function exportRows(rows, filename) {
  const data = rows
    .map((r) =>
      r
        .map(
          (x) =>
            '"' +
            (typeof x === "string" && /^\s*[=+@-]/.test(x) ? "'" : "") +
            String(x).replaceAll('"', '""') +
            '"',
        )
        .join(","),
    )
    .join("\r\n");
  let a = document.createElement("a");
  a.href = URL.createObjectURL(
    new Blob(["\ufeff" + data], { type: "text/csv" }),
  );
  a.download = filename + ".csv";
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 5000);
}
async function guard(fn) {
  if (busy) return;
  busy = true;
  try {
    await fn();
  } catch (e) {
    error(e);
  } finally {
    busy = false;
  }
}
document.addEventListener("submit", (e) => {
  e.preventDefault();
  guard(async () => {
    const f = e.target,
      p = Object.fromEntries(new FormData(f)),
      arg = f.dataset.arg;
    let op = f.dataset.op;
    if (op === "cloudLogin" && e.submitter?.value === "register")
      op = "cloudRegister";
    if (op === "item") p.picture = await photo(p.picture);
    if (op === "promo") {
      p.code = arg;
      p.pair = !!p.pair;
    }
    if (op === "return") {
      p.id = arg;
      p.discard = !!p.discard;
    }
    if (["order", "receive", "settle"].includes(op)) p.index = arg;
    if (op === "quote_sale") {
      basket = { ...p, cart: { ...cart } };
      const q = await api(op, basket);
      return form(
        "checkout",
        "Collect cash",
        q.lines
          .map((l) => line(h(l.name) + " × " + l.qty, fmt(l.paid)))
          .join("") +
          line("Total due", fmt(q.total)) +
          fld("paid", "Cash received", "number", (q.total / 100).toFixed(2)),
        "",
        "Complete sale",
      );
    }
    if (op === "checkout") Object.assign(p, basket);
    if (
      op === "sync" &&
      S.slots?.some((s) => s.slot == p.slot) &&
      !confirm(
        "Replace the previous snapshot in this slot? Keep a copy of the encryption passphrase.",
      )
    )
      return;
    await update(op, p);
  });
});
function add(code) {
  if ((cart[code] || 0) >= stock(code))
    return notice("No more available units");
  cart[code] = (cart[code] || 0) + 1;
  render();
}
document.addEventListener("click", (e) => {
  const el = e.target.closest("[data-act]");
  if (!el) return;
  const a = el.dataset.act,
    g = el.dataset.arg;
  guard(async () => {
    switch (a) {
      case "toggle":
        reg = !reg;
        render();
        break;
      case "nav":
        V = g;
        render();
        break;
      case "cancel":
        dlg.close();
        break;
      case "add":
        add(g);
        break;
      case "minus":
        if (--cart[g] <= 0) delete cart[g];
        render();
        break;
      case "clear":
        cart = Object.create(null);
        render();
        break;
      case "create":
        form("create", "Create a business", fld("name", "Business name"));
        break;
      case "print":
        window.print();
        break;
      case "series":
        seriesKey = g;
        render();
        break;
      case "drill":
        {
          const previous = month;
          month = g;
          V = "books";
          try {
            await update("view");
          } catch (error) {
            month = previous;
            V = "reports";
            throw error;
          }
        }
        break;
      case "inventoryCSV":
        inventoryCSV();
        break;
      case "csv":
        csv();
        break;
      case "cloud":
        cloudView();
        break;
      case "trace":
        trace(g);
        break;
      case "receipt":
        receipt(D.receipts[g - 1]);
        break;
      case "expire":
        if (confirm("Remove expired lots here and post their cost as a loss?"))
          await update(a);
        break;
      case "close":
      case "logout":
      case "console":
      case "sample":
      case "view":
      case "cloudLogout":
        await update(a);
        break;
      default:
        openForm(a, g);
    }
  });
});
document.addEventListener("change", (e) => {
  let t = e.target;
  if (t.id === "period" && t.value) {
    month = t.value;
    guard(() => update());
  }
  if (t.id === "business") guard(() => update("switch", { id: t.value }));
  if (busy) return;
  if (t.id === "branch") {
    cart = Object.create(null);
    branch = t.value;
    render();
  }
});
document.addEventListener("input", (e) => {
  if (e.target.id === "scan")
    document
      .querySelectorAll(".tile")
      .forEach(
        (b) =>
          (b.hidden = !b.textContent
            .toLowerCase()
            .includes(e.target.value.toLowerCase())),
      );
});
document.addEventListener("keydown", (e) => {
  if (!busy && e.target.id === "scan" && e.key === "Enter") {
    let c = e.target.value.trim();
    if (Object.hasOwn(D.items, c)) add(c);
    else notice("No matching barcode");
  }
});
guard(() => update());

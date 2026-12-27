/* A self-contained report. User data goes through html(), never into scripts.
 */
static void page(FILE *f, const char *title) {
  fputs(
      "<!doctype html><html lang=en><meta charset=utf-8><meta name=viewport "
      "content='width=device-width, initial-scale=1'><title>" APP "</title>"
      "<style>*{box-sizing:border-box}body{margin:0;background:#f0f4f4;color:#"
      "122d39;font:16px "
      "system-ui}main{max-width:1120px;margin:auto;padding:4vw "
      "3vw}header{background:#103344;color:white;padding:32px;border-radius:"
      "20px}small{letter-spacing:2px;color:#69e6c4}h1{font-size:clamp(26px,4vw,"
      "46px);margin:10px "
      "0;overflow-wrap:anywhere}h2{font-size:21px;margin:32px 0 "
      "14px}section{overflow:auto;background:white;border:1px solid "
      "#dbe3e4;border-radius:16px}table{width:100%;border-collapse:collapse;"
      "font-variant-numeric:tabular-nums;white-space:nowrap}th,td{text-align:"
      "right;padding:13px 15px;border-bottom:1px solid "
      "#edf0f0}th:first-child,td:first-child{text-align:left}th{font-size:13px;"
      "color:#455c65;background:#e2eaeb}tr:hover{background:#edfdf7}.bad{color:"
      "#b23734}.good{color:#007561}input,button{font:inherit;border:1px solid "
      "#afc4c8;padding:10px "
      "15px;border-radius:9px;max-width:100%}button{float:right;background:#"
      "7be8c8;cursor:pointer;color:#123643}input{margin:0 0 "
      "15px;width:350px}p{line-height:1.55}meter{accent-color:#128f79;width:"
      "90px} @media "
      "print{button,input{display:none}section{overflow:visible}main{padding:0}"
      "td,th{font-size:10px;padding:5px;white-space:normal;overflow-wrap:"
      "anywhere}header,small{color:black}}</style>"
      "<main><header><button onclick='print()'>Print / PDF</button><small>" APP
      "</small><h1>",
      f);
  html(f, title);
  fputs("</h1></header>", f);
}
static void search_box(FILE *f) {
  fputs("<input type=search placeholder='Filter rows' aria-label='Filter rows' "
        "oninput=\"for(let r of document.querySelectorAll('#records tbody "
        "tr'))r.hidden=!r.textContent.toLowerCase().includes(this.value."
        "toLowerCase())\"><section><table id=records>",
        f);
}
static void end_page(FILE *f) {
  fputs("</table></section><p>Offline snapshot &middot; Filtering changes "
        "visible rows only. Export again to refresh totals.</p></main></html>",
        f);
}

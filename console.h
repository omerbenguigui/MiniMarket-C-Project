#ifndef CONSOLE_H
#define CONSOLE_H
#define _CRT_SECURE_NO_WARNINGS
#include <ctype.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <windows.h>
#else
#include <fcntl.h>
#include <sys/file.h>
#include <unistd.h>
#endif
typedef long long Money;
static int colors, demo;
static const char *line =
    "--------------------------------------------------------------------";
static void setup(void) {
#ifdef _WIN32
  HANDLE h = GetStdHandle(STD_OUTPUT_HANDLE);
  DWORD mode;
  colors = GetConsoleMode(h, &mode) && SetConsoleMode(h, mode | 4);
  SetConsoleOutputCP(CP_UTF8);
  SetConsoleCP(CP_UTF8);
#else
  colors = isatty(1);
#endif
  if (getenv("NO_COLOR"))
    colors = 0;
}
static void heading(const char *name) {
  if (colors)
    printf("\033[2J\033[H\033[1;36m");
  printf("\n  %s    /    %s%s\n  %s\n", APP, name, demo ? "    [DEMO]" : "",
         line);
  if (colors)
    printf("\033[0m");
}
static int clean(const char *s) {
  if (!*s)
    return 0;
  for (; *s; s++)
    if ((unsigned char)*s < 32 || *s == 127)
      return 0;
  return 1;
}
static void ask(const char *prompt, char *out, size_t size) {
  char buf[512];
  for (;;) {
    printf("  %s > ", prompt);
    fflush(stdout);
    if (!fgets(buf, sizeof buf, stdin))
      exit(0);
    if (!strchr(buf, '\n') && !feof(stdin)) {
      int ch;
      do {
        ch = getchar();
      } while (ch != '\n' && ch != EOF);
      puts("  Input too long.");
      continue;
    }
    char *p = buf;
    while (isspace((unsigned char)*p))
      p++;
    size_t n = strlen(p);
    while (n && isspace((unsigned char)p[n - 1]))
      p[--n] = 0;
    if (n < size && (!n || clean(p))) {
      memcpy(out, p, n + 1);
      return;
    }
    printf("  Use at most %zu bytes and no control characters.\n", size - 1);
  }
}
static void pause_view(void) {
  char buf[80];
  ask("Enter to return", buf, sizeof buf);
}
static char key(const char *prompt) {
  char s[8];
  ask(prompt, s, sizeof s);
  return s[0] && !s[1] ? (char)toupper((unsigned char)s[0]) : 0;
}
static int confirm(void) { return key("Confirm [y/N]") == 'Y'; }
static int number(const char *s, int min, int max, int *out) {
  if (!isdigit((unsigned char)*s))
    return 0;
  char *end;
  errno = 0;
  long x = strtol(s, &end, 10);
  if (errno || *end || x < min || x > max)
    return 0;
  *out = (int)x;
  return 1;
}
static int integer(const char *prompt, int min, int max) {
  for (;;) {
    char s[48];
    int v;
    ask(prompt, s, sizeof s);
    if (!*s)
      return -1;
    if (number(s, min, max, &v))
      return v;
    printf("  Enter %d to %d, or leave blank to cancel.\n", min, max);
  }
}
/* Parse decimal amounts without converting through binary floating point. */
static int decimal(const char *s, Money *out) {
  if (!isdigit((unsigned char)*s))
    return 0;
  Money v = 0;
  while (isdigit((unsigned char)*s)) {
    v = v * 10 + (*s++ - '0');
    if (v > 9999999)
      return 0;
  }
  v *= 100;
  if (*s == '.') {
    s++;
    if (!isdigit((unsigned char)*s))
      return 0;
    v += 10 * (*s++ - '0');
    if (isdigit((unsigned char)*s))
      v += *s++ - '0';
  }
  if (*s)
    return 0;
  *out = v;
  return 1;
}
static Money amount(const char *prompt, int allow_zero) {
  for (;;) {
    char s[64];
    Money v;
    ask(prompt, s, sizeof s);
    if (!*s)
      return -1;
    if (decimal(s, &v) && (allow_zero || v))
      return v;
    puts("  Use up to 7 whole digits and 2 decimals, e.g. 24.50.");
  }
}
static const char *cash(Money n) {
  static char buf[16][40];
  static unsigned index;
  char *s = buf[index++ % 16];
  Money v = n < 0 ? -n : n;
  snprintf(s, 40, "%s%lld.%02lld", n < 0 ? "-" : "", v / 100, v % 100);
  return s;
}
static void csv(FILE *f, const char *s) {
  fputc('"', f);
  if (strchr("=+-@", *s))
    fputc(39, f);
  for (; *s; s++) {
    if (*s == '"')
      fputc('"', f);
    fputc(*s, f);
  }
  fputc('"', f);
}
static void html(FILE *f, const char *s) {
  for (; *s; s++)
    switch (*s) {
    case '&':
      fputs("&amp;", f);
      break;
    case '<':
      fputs("&lt;", f);
      break;
    case '>':
      fputs("&gt;", f);
      break;
    case '"':
      fputs("&quot;", f);
      break;
    default:
      fputc(*s, f);
    }
}
static int replace_file(const char *tmp, const char *name) {
#ifdef _WIN32
  return MoveFileExA(tmp, name,
                     MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH) != 0;
#else
  return rename(tmp, name) == 0;
#endif
}
static int finish_file(FILE *f, const char *tmp, const char *name) {
  int ok = !ferror(f);
  if (fclose(f))
    ok = 0;
  if (ok && replace_file(tmp, name))
    return 1;
  remove(tmp);
  return 0;
}
static uint32_t checksum(const void *data, size_t n) {
  const unsigned char *p = data;
  uint32_t h = 2166136261u;
  while (n--) {
    h ^= *p++;
    h *= 16777619u;
  }
  return h;
}
static int write_state(const char *name, const void *data, size_t n) {
  char tmp[100];
  snprintf(tmp, sizeof tmp, "%s.tmp", name);
  FILE *f = fopen(tmp, "wb");
  if (!f)
    return 0;
  uint32_t h = checksum(data, n);
  if (fwrite(MAGIC, 1, 8, f) != 8 || fwrite(&h, sizeof h, 1, f) != 1 ||
      fwrite(data, n, 1, f) != 1) {
    fclose(f);
    remove(tmp);
    return 0;
  }
  return finish_file(f, tmp, name);
}
/* Zero means missing, negative means unreadable or corrupt. */
static int read_state(const char *name, void *data, size_t n) {
  FILE *f = fopen(name, "rb");
  if (!f)
    return errno == ENOENT ? 0 : -1;
  char tag[8];
  uint32_t h;
  int ok = fread(tag, 1, 8, f) == 8 && !memcmp(tag, MAGIC, 8) &&
           fread(&h, sizeof h, 1, f) == 1 && fread(data, n, 1, f) == 1 &&
           fgetc(f) == EOF && !ferror(f) && checksum(data, n) == h;
  fclose(f);
  return ok ? 1 : -1;
}
static int valid_text(const char *s, size_t n) {
  return memchr(s, 0, n) && clean(s) && !isspace((unsigned char)*s);
}
#endif

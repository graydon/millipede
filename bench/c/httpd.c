/* httpd: the HTTP/1.1 server of Examples/Httpd. It reads requests on descriptor 0 into a window
   of 1024 bytes, writes one response per request on descriptor 1 and one log line per request on
   descriptor 2, and exits 0 when the input ends or a response closes the connection. The resources
   are /, /index.html, /hello.txt, /style.css and /count, and a request line is limited to a target
   of 64 bytes, at most 9 digits of Content-Length and 1024 bytes of head and body together. */
#include "rt.h"

#define CAP 1024

static u8 win[CAP];
static u64 wlen;
static u8 out[1024];
static u64 olen;

static const char INDEX[] =
    "<!doctype html>\n<html><head><title>millipede</title></head>\n"
    "<body><p>Hello from a server written in Millipede.</p></body></html>\n";
static const char HELLO[] = "Hello, world!\n";
static const char CSS[] = "body { font-family: sans-serif; }\n";

static int tchar(u8 c) {
  if (c >= '0' && c <= '9') return 1;
  if (c >= 'A' && c <= 'Z') return 1;
  if (c >= 'a' && c <= 'z') return 1;
  switch (c) {
  case '!': case '#': case '$': case '%': case '&': case '\'': case '*': case '+': case '-':
  case '.': case '^': case '_': case '`': case '|': case '~':
    return 1;
  }
  return 0;
}
static int vchar(u8 c) { return c >= 33 && c <= 126; }
static int fchar(u8 c) { return c == 9 || (c >= 32 && c <= 126) || c >= 128; }
static int ows(u8 c) { return c == 32 || c == 9; }
static int digit(u8 c) { return c >= '0' && c <= '9'; }
static u8 lower(u8 c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }

/* whether s[0..n) equals the lower-case word w */
static int is_word(const u8 *s, u64 n, const char *w, u64 wn) {
  if (n < wn) return 0;
  for (u64 i = 0; i < wn; i++)
    if (lower(s[i]) != (u8)w[i]) return 0;
  for (u64 i = wn; i < n; i++)
    if (!ows(s[i])) return 0;
  return 1;
}
static int name_is(const u8 *s, u64 n, const char *w, u64 wn) {
  if (n != wn) return 0;
  for (u64 i = 0; i < n; i++)
    if (lower(s[i]) != (u8)w[i]) return 0;
  return 1;
}

/* whether s[0..n) is exactly the NUL-terminated string w */
static int eq(const u8 *s, u64 n, const char *w) {
  u64 i = 0;
  while (i < n && w[i] && s[i] == (u8)w[i]) i++;
  return i == n && !w[i];
}

static void put(const char *s, u64 n) {
  for (u64 i = 0; i < n; i++) out[olen++] = s[i];
}
static u64 slen(const char *s) {
  u64 n = 0;
  while (s[n]) n++;
  return n;
}
static void puts_(const char *s) { put(s, slen(s)); }
static void putnum(u64 v) {
  char t[20];
  int n = 0;
  do { t[n++] = '0' + v % 10; v /= 10; } while (v);
  while (n) out[olen++] = t[--n];
}

static const char *reason(int code) {
  switch (code) {
  case 200: return "OK";
  case 400: return "Bad Request";
  case 404: return "Not Found";
  case 405: return "Method Not Allowed";
  case 413: return "Content Too Large";
  case 414: return "URI Too Long";
  case 431: return "Request Header Fields Too Large";
  case 501: return "Not Implemented";
  default: return "HTTP Version Not Supported";
  }
}

enum { M_GET = 1, M_HEAD, M_POST };
static const char *mname(int m) { return m == M_GET ? "GET" : m == M_HEAD ? "HEAD" : m == M_POST ? "POST" : "-"; }

/* writes the response, and the log line of request k */
static void respond(u64 k, int meth, int code, const char *ct, const char *body, u64 bn, int head, int close) {
  olen = 0;
  puts_("HTTP/1.1 ");
  putnum(code);
  puts_(" ");
  puts_(reason(code));
  puts_("\r\n");
  if (ct) { puts_("Content-Type: "); puts_(ct); puts_("\r\n"); }
  puts_("Content-Length: ");
  putnum(bn);
  puts_("\r\n");
  if (code == 405) puts_("Allow: GET, HEAD\r\n");
  if (close) puts_("Connection: close\r\n");
  puts_("\r\n");
  if (!head) put(body, bn);
  sys_write(1, out, olen);
  olen = 0;
  putnum(k);
  puts_(" ");
  puts_(mname(meth));
  puts_(" ");
  putnum(code);
  puts_(" ");
  putnum(head ? 0 : bn);
  puts_("\n");
  sys_write(2, out, olen);
}

/* Answers the request at the start of the window. Returns the bytes it used, 0 when more input is
   needed (-1 after a response that closes the connection). */
static long answer(u64 n) {
  u64 e = 0;
  int found = 0;
  for (; e + 4 <= wlen; e++)
    if (win[e] == 13 && win[e + 1] == 10 && win[e + 2] == 13 && win[e + 3] == 10) { found = 1; break; }
  if (!found) {
    if (wlen >= CAP) { respond(n + 1, 0, 431, 0, "", 0, 0, 1); return -1; }
    return 0;
  }
  u64 le = 0;
  while (win[le] != 13) le++;
  int code = 0;
  /* the request line is win[0..le) */
  int meth = 0, minor = 0;
  const u8 *t = 0;
  u64 tn = 0;
  if (win[le + 1] != 10) code = 400;
  else {
    const u8 *l = win;
    u64 i = 0;
    while (i < le && l[i] != 32) i++;
    u64 j = i + 1;
    while (j < le && l[j] != 32) j++;
    if (le <= j) code = 400;
    else {
      u64 mn = i;
      t = l + i + 1;
      tn = j - i - 1;
      const u8 *v = l + j + 1;
      u64 vn = le - j - 1;
      int ok = mn != 0;
      for (u64 q = 0; q < mn && ok; q++) ok = tchar(l[q]);
      if (ok) ok = tn != 0 && t[0] == '/';
      for (u64 q = 0; q < tn && ok; q++) ok = vchar(t[q]);
      if (ok) ok = vn == 8 && v[0] == 'H' && v[1] == 'T' && v[2] == 'T' && v[3] == 'P' && v[4] == '/' &&
                   digit(v[5]) && v[6] == '.' && digit(v[7]);
      if (!ok) code = 400;
      else if (tn > 64) code = 414;
      else if (v[5] != '1' || v[7] > '1') code = 505;
      else if (eq(l, mn, "GET")) meth = M_GET;
      else if (eq(l, mn, "HEAD")) meth = M_HEAD;
      else if (eq(l, mn, "POST")) meth = M_POST;
      else code = 501;
      minor = v[7] - '0';
    }
  }
  if (code) { respond(n + 1, 0, code, 0, "", 0, 0, 1); return -1; }

  int host = 0, close = 0, keep = 0, hascl = 0;
  u64 cl = 0;
  u64 q = le + 2;
  for (;;) {
    u64 i = q;
    while (win[i] != 13) i++;
    if (win[i + 1] != 10) { code = 400; break; }
    if (i == q) break;
    const u8 *l = win + q;
    u64 ln = i - q;
    u64 c = 0;
    while (c < ln && l[c] != ':') c++;
    if (ln <= c || c == 0) { code = 400; break; }
    int ok = 1;
    for (u64 x = 0; x < c && ok; x++) ok = tchar(l[x]);
    for (u64 x = c + 1; x < ln && ok; x++) ok = fchar(l[x]);
    if (!ok) { code = 400; break; }
    u64 v = c + 1;
    while (v < ln && ows(l[v])) v++;
    if (name_is(l, c, "host", 4)) host = 1;
    else if (name_is(l, c, "content-length", 14)) {
      u64 d = v;
      while (d < ln && digit(l[d])) d++;
      int bad = d == v;
      for (u64 x = d; x < ln && !bad; x++) bad = !ows(l[x]);
      if (bad || hascl) { code = 400; break; }
      if (d - v > 9) { code = 413; break; }
      cl = 0;
      for (u64 x = v; x < d; x++) cl = cl * 10 + (l[x] - '0');
      hascl = 1;
    } else if (name_is(l, c, "connection", 10)) {
      if (is_word(l + v, ln - v, "close", 5)) close = 1;
      else if (is_word(l + v, ln - v, "keep-alive", 10)) keep = 1;
    }
    q = i + 2;
  }
  if (code) { respond(n + 1, meth, code, 0, "", 0, 0, 1); return -1; }
  u64 used = e + 4 + cl;
  if (minor == 1 && !host) { respond(n + 1, meth, 400, 0, "", 0, 0, 1); return -1; }
  if (used > CAP) { respond(n + 1, meth, 413, 0, "", 0, 0, 1); return -1; }
  if (wlen < used) return 0;
  close = close || (minor == 0 && !keep);

  u64 pn = 0;
  while (pn < tn && t[pn] != '?') pn++;
  int p_count = eq(t, pn, "/count");
  const char *ct = 0, *body = "";
  u64 bn = 0;
  char num[24];
  int rcode = 404;
  if (p_count) {
    if (meth == M_POST) rcode = 405;
    else {
      u64 v = n + 1;
      int k = 0;
      char t2[20];
      do { t2[k++] = '0' + v % 10; v /= 10; } while (v);
      u64 m = 0;
      while (k) num[m++] = t2[--k];
      num[m++] = '\n';
      rcode = 200; ct = "text/plain"; body = num; bn = m;
    }
  } else if (pn == 1 || eq(t, pn, "/index.html")) {
    if (meth == M_POST) rcode = 405; else { rcode = 200; ct = "text/html"; body = INDEX; bn = sizeof INDEX - 1; }
  } else if (eq(t, pn, "/hello.txt")) {
    if (meth == M_POST) rcode = 405; else { rcode = 200; ct = "text/plain"; body = HELLO; bn = sizeof HELLO - 1; }
  } else if (eq(t, pn, "/style.css")) {
    if (meth == M_POST) rcode = 405; else { rcode = 200; ct = "text/css"; body = CSS; bn = sizeof CSS - 1; }
  }
  respond(n + 1, meth, rcode, ct, body, bn, meth == M_HEAD, close);
  return close ? -1 : (long)used;
}

int cmain(void) {
  u64 n = 0;
  for (;;) {
    long used = answer(n);
    if (used < 0) return 0;
    if (used == 0) {
      if (wlen >= CAP) return 0;
      long r = sys_read(0, win + wlen, CAP - wlen);
      if (r <= 0 || (u64)r > CAP - wlen) return 0;
      wlen += r;
      continue;
    }
    n++;
    for (u64 i = used; i < wlen; i++) win[i - used] = win[i];
    wlen -= used;
  }
}

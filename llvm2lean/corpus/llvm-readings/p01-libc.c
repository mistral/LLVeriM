/* The C library's readings, rows L01, L05-L16, L18-L20 and L22 (README.md, "The C library's
   readings"): the comparisons' values, the strtol, strtoul, atoi and strtod families, strerror,
   ctype at the edges of unsigned char, memset's value, strcoll, strxfrm, errno on success. */
// CFLAGS: -O0 -fno-builtin -std=gnu17
#include <ctype.h>
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void L(const char *tag, const char *in, int base) {
  char *end = (char *)0x1; errno = 12345;
  long v = strtol(in, &end, base);
  printf("strtol %-10s %-22s base=%d -> %ld end=%s errno=%d\n", tag, in, base, v,
         end == (char *)0x1 ? "UNCHANGED" : (char[16]){0}, errno);
  if (end != (char *)0x1) printf("   end offset %ld\n", (long)(end - in));
}
static void UL(const char *in) {
  char *end; errno = 0;
  unsigned long v = strtoul(in, &end, 10);
  printf("strtoul %-24s -> %lu end+%ld errno=%d\n", in, v, (long)(end - in), errno);
}
static void D(const char *in) {
  char *end; errno = 12345;
  double v = strtod(in, &end);
  uint64_t b; memcpy(&b, &v, 8);
  printf("strtod %-26s -> %a bits=%016llx end+%ld errno=%d\n", in, v, (unsigned long long)b,
         (long)(end - in), errno);
}
int main(void) {
  /* comparison values: volatile copies keep the calls */
  char a[8] = "abc", c[8] = "abe", h[8] = "ab\x80", z[8] = "abcdefg", y[8] = "abcdeXg";
  int (*vstrcmp)(const char *, const char *) = strcmp;
  int (*vmemcmp)(const void *, const void *, size_t) = memcmp;
  int (*vstrncmp)(const char *, const char *, size_t) = strncmp;
  printf("strcmp(abc,abe)=%d strcmp(abe,abc)=%d strcmp(ab\\x80,abc)=%d\n", vstrcmp(a, c), vstrcmp(c, a), vstrcmp(h, a));
  printf("memcmp(abc,abe,3)=%d memcmp(ab\\x80,abc,3)=%d memcmp(z,y,7)=%d memcmp(z,y,6)=%d memcmp(z,y,40-byte path)=n/a\n",
         vmemcmp(a, c, 3), vmemcmp(h, a, 3), vmemcmp(z, y, 7), vmemcmp(z, y, 6));
  { char p[64], q[64]; memset(p, 'a', 64); memset(q, 'a', 64); q[37] = 'd';
    printf("memcmp(64 bytes, diff at 37 by 3)=%d strncmp(abc,abe,3)=%d\n", vmemcmp(p, q, 64), vstrncmp(a, c, 3)); }
  /* strtol family */
  L("badbase", "123", 1); L("badbase", "123", 37); L("badbase", "123", -1);
  L("0x", "0x", 16); L("0x", "0x", 0); L("0xg", " -0xg", 16); L("noconv", "abc", 10); L("noconv", "   ", 10);
  L("sign", "-", 10); L("ok", "42", 10); L("big", "99999999999999999999", 10); L("0b", "0b101", 0); L("0b", "0b101", 2);
  UL("-1"); UL("-18446744073709551615"); UL("-18446744073709551616"); UL("18446744073709551616");
  errno = 0; printf("atoi(99999999999999999999)=%d errno=%d\n", atoi("99999999999999999999"), errno);
  errno = 0; printf("atoi(4294967297)=%d errno=%d\n", atoi("4294967297"), errno);
  /* strtod */
  D("1.5"); D("1e-320"); D("4.9406564584124654e-324"); D("0x1p-1074"); D("0x1.8p-1074"); D("0x1.4p-1073");
  D("1e-400"); D("0x1p-1200"); D("1e400"); D("-nan"); D("nan(123)"); D("nan(0x7)"); D("nan("); D("nan(12"); D("infinit");
  D("-InFiNiTy"); D("0x"); D("0x.p1"); D("abc"); D("  "); D("1e"); D("1e+");
  /* strerror */
  printf("strerror(0)=[%s] strerror(-1)=[%s] strerror(1000)=[%s]\n", strerror(0), strerror(-1), strerror(1000));
  { char *p1 = strerror(1000); char *p2 = strerror(1001); printf("same buffer for unknown: %d [%s]\n", p1 == p2, p1); }
  /* ctype in range edges (out-of-range is not probed: UB) */
  printf("toupper(200)=%d toupper(-1)=%d isalpha(200)=%d isspace(11)=%d isprint(127)=%d\n", toupper(200), toupper(-1),
         isalpha(200), isspace(11), isprint(127));
  printf("toupper(-2)=%d toupper(1000)=%d tolower(-128)=%d\n", toupper(-2), toupper(1000), tolower(-128));
  /* memset value conversion; strcoll/strxfrm in C locale */
  { unsigned char m[4]; memset(m, 0x141, 4); printf("memset(0x141)->%02x memset(-1)->", m[0]); memset(m, -1, 4); printf("%02x\n", m[0]); }
  printf("strcoll(abc,abe)=%d strcoll(ab\\x80,abc)=%d\n", strcoll(a, c), strcoll(h, a));
  { char buf[8]; size_t n = strxfrm(buf, "abcdef", 4); printf("strxfrm(abcdef,4)=%zu\n", n); }
  /* errno on success of string functions */
  errno = 777; (void)strlen(a); (void)strchr(a, 'c'); (void)strstr(z, "cd"); (void)strtok(z, "d"); printf("errno after string fns=%d\n", errno);
  errno = 777; (void)isalpha('a'); (void)toupper('a'); printf("errno after ctype=%d\n", errno);
  return 0;
}

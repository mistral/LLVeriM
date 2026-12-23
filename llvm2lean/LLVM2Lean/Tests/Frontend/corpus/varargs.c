/* Calls to variadic functions: printf with many argument types, snprintf, and a call through
   a variadic prototype. */
#include <stdio.h>
int main(void) {
  char buf[64];
  long l = 1234567890123L; double d = 3.25; float f = 1.5f; short sh = -7; unsigned char uc = 200;
  int n = snprintf(buf, sizeof buf, "%ld|%.2f|%d", l, d, sh);
  printf("%s %d %f %u %c %p %lld %s\n", buf, n, (double)f, uc, 'z', (void *)buf, -5LL, "end");
  return 0;
}

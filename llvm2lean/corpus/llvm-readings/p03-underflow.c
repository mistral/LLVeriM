/* Row L10: strtod's ERANGE at the subnormal boundaries and at DBL_MIN. */
// CFLAGS: -O0 -fno-builtin -std=gnu17
/* REV-RD probe: glibc strtod ERANGE at the subnormal boundaries (row C10). */
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  const char *in[] = {"4.9406564584124654e-324", "2.4703282292062328e-324", "2.4703282292062327e-324",
                      "2.2250738585072008e-308", "2.2250738585072012e-308", "2.2250738585072013e-308",
                      "0x1.fffffffffffffp-1023", "0x1.fffffffffffff8p-1023", "0x1.fffffffffffffcp-1023",
                      "0x1.00000000000008p-1050", "0x1.0000008p-1050", "0x1.0000018p-1050", "0x1p-1075", "0x1.8p-1075", 0};
  for (int i = 0; in[i]; i++) {
    char *e; errno = 0;
    volatile double d = strtod(in[i], &e);
    int er = errno; unsigned long long b; double dd = d; memcpy(&b, &dd, 8);
    printf("%-28s bits=%016llx errno=%d end=%ld\n", in[i], b, er, (long)(e - in[i]));
  }
  return 0;
}

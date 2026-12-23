/* memset / memcpy / overlapping memmove. */
#include "rt.h"
int main(void) {
  unsigned char a[64], b[64];
  __builtin_memset(a, 0xAB, sizeof a);
  for (int i = 0; i < 64; ++i) b[i] = (unsigned char)i;
  __builtin_memcpy(a + 8, b, 16);
  __builtin_memmove(b + 4, b, 32);
  unsigned s = 0; for (int i = 0; i < 64; ++i) s = s * 7 + a[i] + b[i];
  printf("%u %d %d\n", s, a[8 + 15], b[4 + 31]);
  return (int)(s & 0x7f);
}

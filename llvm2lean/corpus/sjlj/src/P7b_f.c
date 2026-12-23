/* P7 with eight more loop-carried values passed to the jumping call: C17 value start + 1. */
#include <setjmp.h>
extern jmp_buf b;
volatile int vfirst = 1;
volatile long vs[8];
void g9b(int a, long s0, long s1, long s2, long s3, long s4, long s5, long s6, long s7);
__attribute__((noinline)) int f(int start) {
  int first = vfirst;
  int x = 0;
  long s0 = vs[0], s1 = vs[1], s2 = vs[2], s3 = vs[3], s4 = vs[4], s5 = vs[5], s6 = vs[6], s7 = vs[7];
  for (int a = start; ; a++) {
    if (first) { first = 0; x = a + 1; if (setjmp(b)) return x; }
    g9b(a, s0, s1, s2, s3, s4, s5, s6, s7);
    s0 += a; s1 ^= a; s2 += 3L * a; s3 -= a; s4 += s0; s5 += s1; s6 += s2; s7 += s3;
  }
}

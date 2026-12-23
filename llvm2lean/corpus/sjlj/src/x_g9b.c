/* g9b, g9 with eight more arguments it sums (compiled at -O2). */
#include <setjmp.h>
extern jmp_buf b;
extern int glim;
long acc;
void g9b(int a, long s0, long s1, long s2, long s3, long s4, long s5, long s6, long s7) {
  acc += s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7;
  if (a == glim) longjmp(b, 1);
}

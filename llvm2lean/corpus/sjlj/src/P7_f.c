/* A pure value x = a + 1 stored before the setjmp, a a loop variable: C17 value start + 1. */
#include <setjmp.h>
extern jmp_buf b;
volatile int vfirst = 1;
void g9(int a);
__attribute__((noinline)) int f(int start) {
  int first = vfirst;
  int x = 0;
  for (int a = start; ; a++) {
    if (first) { first = 0; x = a + 1; if (setjmp(b)) return x; }
    g9(a);
  }
}

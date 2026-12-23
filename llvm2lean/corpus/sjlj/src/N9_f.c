/* A restrict parameter passed to work (another unit), which jumps: C17 value 1. */
#include <setjmp.h>
extern jmp_buf b;
void work(int *p);
__attribute__((noinline)) int f(int *restrict q) {
  *q = 0;
  if (setjmp(b)) return *q;
  *q = 1;
  work(q);
  return 0;
}

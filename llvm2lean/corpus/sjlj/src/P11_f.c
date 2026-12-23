/* A malloc'd block passed to work (another unit), which writes 1 and jumps: C17 value 1. */
#include <setjmp.h>
#include <stdlib.h>
extern jmp_buf b;
void work(int *p);
__attribute__((noinline)) int f(void) {
  int *p = malloc(4);
  *p = 0;
  if (setjmp(b)) return *p;
  work(p);
  return 0;
}

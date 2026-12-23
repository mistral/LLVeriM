/* An alloca passed to work (another unit), which writes 1 and jumps: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void work(int *p);
__attribute__((noinline)) int f(void) {
  int x = 0;
  if (setjmp(b)) return x;
  work(&x);
  return 0;
}

/* P9 with use(a[i]) by value in another unit: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
void use(int);
__attribute__((noinline)) int f(int i, int k) {
  int a[4] = {0, 0, 0, 0};
  a[i] = 1;
  if (setjmp(b)) return a[k];
  a[i] = 2; use(a[i]); a[i] = 1;
  g();
  return 0;
}

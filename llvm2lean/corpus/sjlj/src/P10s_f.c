/* An sret (NRVO) result: s.a[0] = 1; g(); s.a[0] = 2;: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
struct S { int a[16]; };
__attribute__((noinline)) struct S f(void) {
  struct S s = {0};
  if (setjmp(b)) return s;
  s.a[0] = 1;
  g();
  s.a[0] = 2;
  return s;
}

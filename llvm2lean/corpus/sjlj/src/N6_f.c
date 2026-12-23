/* An sret result: s.a[0] = 1; g(); return s;: indeterminate in C17. */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
struct S { int a[16]; };
__attribute__((noinline)) struct S f(void) {
  struct S s = {{0}};
  if (setjmp(b)) return s;
  s.a[0] = 1;
  g();
  return s;
}

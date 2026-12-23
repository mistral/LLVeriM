/* A byval struct parameter written after the setjmp: indeterminate in C17 (an automatic local of f). */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
struct S { long a[8]; };
__attribute__((noinline)) int f(struct S s) {
  if (setjmp(b)) return (int)s.a[0];
  s.a[0] = 1;
  g();
  return 0;
}

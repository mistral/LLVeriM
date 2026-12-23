/* P6 through a struct-returning call, dst = mk6(): C17 value 0. */
#include <setjmp.h>
extern jmp_buf b;
struct S { long a[8]; };
struct S mk6(void);
void g2(void);
volatile int vi = 0;
__attribute__((noinline)) int f(void) {
  struct S dst = {{0}};
  if (setjmp(b)) return (int)dst.a[vi];
  dst = mk6();
  g2();
  return (int)dst.a[1];
}

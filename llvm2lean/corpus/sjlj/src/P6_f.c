/* A call-slot copy: tmp filled by h, which jumps before the copy to dst; dst unchanged, C17 value 0. */
#include <setjmp.h>
extern jmp_buf b;
struct S { long a[8]; };
void h(struct S *out);
void g2(void);
volatile int vi = 0;
__attribute__((noinline)) int f(void) {
  struct S dst = {{0}};
  if (setjmp(b)) return (int)dst.a[vi];
  { struct S tmp; h(&tmp); dst = tmp; }
  g2();
  return (int)dst.a[1];
}

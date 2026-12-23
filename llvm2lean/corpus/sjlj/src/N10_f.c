/* An alloca whose address is stored into a local struct that escapes through regbox before the
   setjmp, not changed after it: the store captures it, so C17 value 1 (TinyGo's defer record). */
#include <setjmp.h>
extern jmp_buf b;
void g(void);
struct box { int *p; };
void regbox(struct box *s);
__attribute__((noinline)) int f(void) {
  int x = 1;
  struct box s = { &x };
  regbox(&s);
  if (setjmp(b)) return x;
  g();
  return 0;
}

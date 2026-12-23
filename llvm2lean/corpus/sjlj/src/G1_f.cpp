/* C++ main with an internal static s: s = 1; g(); the landing prints s, C++ value 1 (static storage
   duration). The level varies with main's unit; g is C, at -O2. */
#include <setjmp.h>
#include <stdio.h>
extern jmp_buf b;
extern "C" void g(void);
static int s;
int main() {
  s = 0;
  if (setjmp(b)) { printf("%d\n", s); return 0; }
  s = 1;
  g();
}

/* work, which jumps without writing (compiled at -O2). */
#include <setjmp.h>
extern jmp_buf b;
void work(int *p) { (void)p; longjmp(b, 1); }

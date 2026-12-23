/* work, which writes 1 through its argument and jumps (compiled at -O2). */
#include <setjmp.h>
extern jmp_buf b;
void work(int *p) { *p = 1; longjmp(b, 1); }

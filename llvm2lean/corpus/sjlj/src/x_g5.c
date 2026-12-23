/* g5, which jumps when its argument is 3 (compiled at -O2). */
#include <setjmp.h>
extern jmp_buf b;
void g5(int i) { if (i == 3) longjmp(b, 1); }

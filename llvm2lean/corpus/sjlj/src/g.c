/* The jump buffer b of the shapes and g, which jumps to it with 1 (compiled at -O2). */
#include <setjmp.h>
jmp_buf b;
void g(void) { longjmp(b, 1); }

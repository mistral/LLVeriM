/* g9, which jumps when its argument reaches glim (compiled at -O2). */
#include <setjmp.h>
extern jmp_buf b;
extern int glim;
void g9(int a) { if (a == glim) longjmp(b, 1); }

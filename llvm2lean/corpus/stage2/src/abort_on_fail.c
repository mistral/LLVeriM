/* abort() after a guarded division (exit status 134). */
#include "rt.h"
static int checked_div(int a, int b) { if (b == 0) { puts("division by zero, aborting"); abort(); } return a / b; }
int main(void) { int s = 0; for (int i = 3; i >= 0; --i) s += checked_div(100, i); return s; }

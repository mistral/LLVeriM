/* mk, a malloc wrapper (compiled at -O2). */
#include <stdlib.h>
int *mk(void) { return malloc(4); }

/* UB: store through a null pointer (from a volatile, so it survives -O2). */
#include "rt.h"
static int *volatile np = 0;
int main(void) { int *p = np; printf("before\n"); *p = 5; return 0; }

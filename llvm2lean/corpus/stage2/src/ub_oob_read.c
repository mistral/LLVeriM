/* UB: read one element past the end of a stack array. */
#include "rt.h"
static volatile int idx = 8;
int main(void) { int a[8]; for (int i = 0; i < 8; ++i) a[i] = i; int v = a[idx]; printf("%d\n", v); return v; }

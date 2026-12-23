/* UB: misaligned int load through a cast char pointer. */
#include "rt.h"
static volatile int off = 1;
int main(void) { _Alignas(8) char buf[16] = {1, 2, 3, 4, 5, 6, 7, 8}; int *p = (int *)(buf + off); int v = *p; printf("%d\n", v); return v & 0x7f; }

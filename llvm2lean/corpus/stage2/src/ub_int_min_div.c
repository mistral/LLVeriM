/* UB: INT_MIN / -1 (signed division overflow). */
#include "rt.h"
static volatile int m1 = -1;
int main(void) { int a = -2147483647 - 1; int q = a / m1; printf("%d\n", q); return q & 0x7f; }

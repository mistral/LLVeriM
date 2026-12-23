/* UB: integer division by zero (the divisor comes from a volatile so the optimiser cannot see it). */
#include "rt.h"
static volatile int zero = 0;
int main(void) { int z = zero; int x = 100; printf("before\n"); int q = x / z; printf("%d\n", q); return q; }

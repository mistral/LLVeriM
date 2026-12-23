/* Recursion depth 1000: beyond llubi's default --max-stack-depth=256 unless the optimiser
   turns it into a loop. */
#include "rt.h"
static unsigned long long sum_to(unsigned n) { return n == 0 ? 0 : n + sum_to(n - 1); }
int main(void) { unsigned long long s = sum_to(1000); printf("%llu\n", s); return (int)(s & 0x7f); }

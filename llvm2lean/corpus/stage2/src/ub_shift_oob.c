/* UB in C: shift by >= the bit width. In IR the shift gives poison, and printing it is UB in llubi. */
#include "rt.h"
static volatile int sh = 40;
int main(void) { unsigned x = 1u << sh; printf("%u\n", x); return (int)(x & 0x7f); }

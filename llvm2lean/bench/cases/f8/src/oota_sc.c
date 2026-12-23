/* oota, seq_cst loads and stores: only (0,0). Mutant of oota. */
#define LD_ORD SC
#define T0_BODY if (r0 == 42) __atomic_store_n(&y, 42, SC)
#define T1_BODY if (r1 == 42) __atomic_store_n(&x, 42, SC)
#define RC11_OK (r0 == 0 && r1 == 0)
#include "lb.h"

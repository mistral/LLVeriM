/* lb, seq_cst loads and stores: (1,1) forbidden. Mutant of lb_rlx. */
#define LD_ORD SC
#define T0_BODY __atomic_store_n(&y, 1, SC)
#define T1_BODY __atomic_store_n(&x, 1, SC)
#define RC11_OK (!(r0 == 1 && r1 == 1))
#include "lb.h"

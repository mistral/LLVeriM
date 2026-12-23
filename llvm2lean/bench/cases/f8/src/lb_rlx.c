/* lb, relaxed: t0: r0 = x; y = 1.  t1: r1 = y; x = 1. (1,1) allowed by LangRef, forbidden by RC11. */
#define T0_BODY __atomic_store_n(&y, 1, RLX)
#define T1_BODY __atomic_store_n(&x, 1, RLX)
#define RC11_OK (!(r0 == 1 && r1 == 1))
#include "lb.h"

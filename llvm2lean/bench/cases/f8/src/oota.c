/* oota, relaxed, control dependency: t0: r0 = x; if (r0 == 42) y = 42.  t1: r1 = y; if (r1 == 42) x = 42.
   (42,42) is self-justifying: allowed by LangRef's axioms as written, forbidden by RC11. */
#define T0_BODY if (r0 == 42) __atomic_store_n(&y, 42, RLX)
#define T1_BODY if (r1 == 42) __atomic_store_n(&x, 42, RLX)
#define RC11_OK (r0 == 0 && r1 == 0)
#include "lb.h"

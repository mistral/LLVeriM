/* sb, relaxed accesses with fence seq_cst between: (0,0) forbidden. */
#define ORD_ST RLX
#define ORD_LD RLX
#define FENCE() __atomic_thread_fence(SC)
#define RC11_OK (!(r0 == 0 && r1 == 0))
#include "sb.h"

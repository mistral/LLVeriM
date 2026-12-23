/* refcount, fetch_sub release and an acquire fence before the last use. */
#define ORD_SUB REL
#define FENCE_ACQ() __atomic_thread_fence(ACQ)
#include "refcount.h"

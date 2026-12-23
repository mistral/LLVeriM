/* seqlock, data as relaxed atomics: C11-correct. */
#define ST_D(p, v) __atomic_store_n((p), (v), RLX)
#define LD_D(p) __atomic_load_n((p), RLX)
#include "seqlock.h"

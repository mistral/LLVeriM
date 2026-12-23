/* refcount, relaxed fetch_sub and no fence: the last owner's reads race. Mutant of refcount_release. */
#define ORD_SUB RLX
#define FENCE_ACQ() ((void)0)
#include "refcount.h"

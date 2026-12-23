/* spinlock, relaxed exchange and unlock: the counter accesses race. Mutant of spinlock_tas. */
#define ORD_XCHG RLX
#define ORD_UNLOCK RLX
#include "spinlock.h"

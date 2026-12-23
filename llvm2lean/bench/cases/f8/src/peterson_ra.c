/* peterson, release stores and acquire loads: both threads may enter (SB shape). Mutant of peterson_sc. */
#define ORD_ST REL
#define ORD_LD ACQ
#define RC11_OK (count == 2)
#include "peterson.h"

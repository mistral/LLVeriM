/* mp, everything relaxed (atomic data): (1,0) allowed. Mutant of mp_ra. */
#define ORD_ST RLX
#define ORD_LD RLX
#define ST_DATA(v) __atomic_store_n(&data, (v), RLX)
#define LD_DATA() __atomic_load_n(&data, RLX)
#define RC11_OK 1
#include "mp.h"

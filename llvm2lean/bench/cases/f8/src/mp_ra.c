/* mp, release flag store, acquire flag load, relaxed atomic data: (r0,r1)=(1,0) forbidden. */
#define ORD_ST REL
#define ORD_LD ACQ
#define ST_DATA(v) __atomic_store_n(&data, (v), RLX)
#define LD_DATA() __atomic_load_n(&data, RLX)
#define RC11_OK (!(r0 == 1 && r1 == 0))
#include "mp.h"

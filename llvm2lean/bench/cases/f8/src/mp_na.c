/* mp, plain data, relaxed flag: the data accesses race. */
#define ORD_ST RLX
#define ORD_LD RLX
#define ST_DATA(v) (data = (v))
#define LD_DATA() data
#define RC11_OK 1
#include "mp.h"

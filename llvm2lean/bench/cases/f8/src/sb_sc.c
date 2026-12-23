/* sb, seq_cst accesses: (0,0) forbidden. */
#define ORD_ST SC
#define ORD_LD SC
#define FENCE() ((void)0)
#define RC11_OK (!(r0 == 0 && r1 == 0))
#include "sb.h"

/* iriw, seq_cst: the readers agree on the order of the writes; (1,0,1,0) forbidden. */
#define ORD_ST SC
#define ORD_LD SC
#define RC11_OK (!(r0 == 1 && r1 == 0 && r2 == 1 && r3 == 0))
#include "iriw.h"

/* peterson, seq_cst: mutual exclusion holds. */
#define ORD_ST SC
#define ORD_LD SC
#define RC11_OK (count == 2)
#include "peterson.h"

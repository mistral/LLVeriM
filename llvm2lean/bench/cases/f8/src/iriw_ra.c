/* iriw, release stores and acquire loads: (1,0,1,0) allowed. Mutant of iriw_sc. */
#define ORD_ST REL
#define ORD_LD ACQ
#define RC11_OK 1
#include "iriw.h"

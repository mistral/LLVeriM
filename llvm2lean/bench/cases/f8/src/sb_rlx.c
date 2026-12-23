/* sb, relaxed accesses, no fence: (0,0) allowed by RC11 and LangRef. */
#define ORD_ST RLX
#define ORD_LD RLX
#define FENCE() ((void)0)
#define RC11_OK 1
#include "sb.h"

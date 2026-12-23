/* UB: read through a pointer after free. */
#include "rt.h"
int main(void) { int *p = malloc(sizeof(int)); if (!p) return 1; *p = 41; free(p); int v = *p + 1; printf("%d\n", v); return v; }

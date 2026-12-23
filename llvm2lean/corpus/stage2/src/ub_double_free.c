/* UB: double free. */
#include "rt.h"
int main(void) { char *p = malloc(16); if (!p) return 1; p[0] = 'x'; free(p); free(p); puts("unreachable"); return 0; }

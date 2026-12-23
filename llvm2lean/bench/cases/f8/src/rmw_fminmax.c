/* F8 `rmw_fminmax`: __atomic_fetch_max/min on a double, which Clang lowers to atomicrmw fmax/fmin
   (LangRef: maxnum/minnum). Prints old and new values times 10; main returns 0. */
#include "f8.h"
double d = 1.0;
int main(void) {
  double o = __atomic_fetch_max(&d, 2.0, SC); printf("fmax %d %d\n", (int)(o * 10), (int)(d * 10));
  o = __atomic_fetch_min(&d, 0.5, SC);        printf("fmin %d %d\n", (int)(o * 10), (int)(d * 10));
  return 0;
}

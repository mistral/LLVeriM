/* F8 `lb` / `oota`: t0: r0 = x; [if (r0 == V)] y = W0.  t1: r1 = y; [if (r1 == V)] x = W1.
   Loads LD_ORD (default relaxed). main returns r0 + 2*r1. The including file defines T0_BODY and T1_BODY
   (the store after the load) and RC11_OK. */
#include "f8.h"
#ifndef LD_ORD
#define LD_ORD RLX
#endif
int x, y;
int r0, r1;
void *t0(void *a) {
  (void)a;
  r0 = __atomic_load_n(&x, LD_ORD);
  T0_BODY;
  return 0;
}
void *t1(void *a) {
  (void)a;
  r1 = __atomic_load_n(&y, LD_ORD);
  T1_BODY;
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(RC11_OK);
  return r0 + 2 * r1;
}

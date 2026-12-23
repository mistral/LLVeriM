/* F8 `dcl_singleton`: double-checked locking. get(): load inst (ORD_LD); if null, take the mutex,
   reload (relaxed), and if still null allocate, set v = 42 (plain), publish (ORD_ST). Two
   threads read get()->v. main returns r0 + r1 (84). */
#include "f8.h"
struct S {
  int v;
};
struct S *inst;
pthread_mutex_t m;
int r0, r1;
static struct S *get(void) {
  struct S *p = __atomic_load_n(&inst, ORD_LD);
  if (!p) {
    pthread_mutex_lock(&m);
    p = __atomic_load_n(&inst, RLX);
    if (!p) {
      p = malloc(sizeof *p);
      p->v = 42;
      __atomic_store_n(&inst, p, ORD_ST);
    }
    pthread_mutex_unlock(&m);
  }
  return p;
}
void *t0(void *x) { (void)x; r0 = get()->v; return 0; }
void *t1(void *x) { (void)x; r1 = get()->v; return 0; }
int main(void) {
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(r0 + r1 == 84);
  return r0 + r1;
}

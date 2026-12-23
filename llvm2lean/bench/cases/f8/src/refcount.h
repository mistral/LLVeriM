/* F8 `refcount_release`: a heap object with two plain fields and a reference count of 2; each
   thread writes its own field, then drops its reference; the last one reads both fields into
   `result` and frees the object. The including file defines ORD_SUB and FENCE_ACQ(). main
   returns result (3). */
#include "f8.h"
struct obj {
  int a, b, rc;
};
struct obj *o; /* written by main before the threads start */
int result;
static void drop(void) {
  if (__atomic_fetch_sub(&o->rc, 1, ORD_SUB) == 1) {
    FENCE_ACQ();
    result = o->a + o->b;
    free(o);
  }
}
void *t0(void *x) { (void)x; o->a = 1; drop(); return 0; }
void *t1(void *x) { (void)x; o->b = 2; drop(); return 0; }
int main(void) {
  o = malloc(sizeof *o);
  o->a = 0;
  o->b = 0;
  o->rc = 2;
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(result == 3);
  return result;
}

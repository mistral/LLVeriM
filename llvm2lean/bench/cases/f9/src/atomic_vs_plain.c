/* F9 atomic_vs_plain: a seq_cst atomic store of x in a thread races with main's plain load of x
   before the join. With -DFIXED (card atomic_vs_atomic) main's load is a seq_cst atomic load. */
#include "threads.h"
int x;
static void *w(void *p) {
  (void)p;
  __atomic_store_n(&x, 1, __ATOMIC_SEQ_CST);
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, w, 0);
#ifdef FIXED
  int v = __atomic_load_n(&x, __ATOMIC_SEQ_CST);
#else
  int v = x;
#endif
  pthread_join(t, 0);
  printf("%d\n", v);
  return 0;
}

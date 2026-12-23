/* F9 race_after_join: main writes x before the create, the child reads and writes it, main reads
   it after the join: creation and join order every pair, no race. With -DEARLY (card
   race_before_join) main reads x before the join instead: that read races with the child's store. */
#include "threads.h"
int x;
static void *t(void *p) {
  (void)p;
  x = x + 40;
  return 0;
}
int main(void) {
  pthread_t th;
  x = 2;
  create_thread(&th, t, 0);
#ifdef EARLY
  int v = x;
  pthread_join(th, 0);
#else
  pthread_join(th, 0);
  int v = x;
#endif
#ifdef EXIT
  return v;
#else
  printf("%d\n", v);
  return 0;
#endif
}

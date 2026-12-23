/* main joins the same thread twice: the second join names a thread that is no longer joinable. */
#include "threads.h"
int g;
static void *worker(void *p) {
  (void)p;
  g = 5;
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, worker, 0);
  pthread_join(t, 0);
  int r = pthread_join(t, 0);
  printf("%d %d\n", g, r);
  return r;
}

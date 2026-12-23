/* Three threads call pthread_once on one control: init runs exactly once. */
#include "threads.h"
static pthread_once_t once = PTHREAD_ONCE_INIT;
static int inits;
static void init(void) { inits = inits + 1; }
static void *worker(void *p) {
  (void)p;
  pthread_once(&once, init);
  return 0;
}
int main(void) {
  pthread_t a, b;
  create_thread(&a, worker, 0);
  create_thread(&b, worker, 0);
  pthread_once(&once, init);
  pthread_join(a, 0);
  pthread_join(b, 0);
  CHECK(inits == 1);
  return inits;
}

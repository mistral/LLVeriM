/* main detaches its worker, then waits for it through a mutex and a condition variable. */
#include "threads.h"
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t c = PTHREAD_COND_INITIALIZER;
static int done, value;
static void *worker(void *p) {
  (void)p;
  pthread_mutex_lock(&m);
  value = 9;
  done = 1;
  pthread_cond_signal(&c);
  pthread_mutex_unlock(&m);
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, worker, 0);
  pthread_detach(t);
  pthread_mutex_lock(&m);
  while (!done) pthread_cond_wait(&c, &m);
  int v = value;
  pthread_mutex_unlock(&m);
  return v;
}

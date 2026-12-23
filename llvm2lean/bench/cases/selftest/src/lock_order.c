/* Two mutexes taken in both orders, never at the same time: the worker takes a then b and is joined
   before main takes b then a. No deadlock can happen; TSan still warns of a lock-order inversion
   (a potential deadlock), which is not UB. */
#include "../threads.h"
static pthread_mutex_t a = PTHREAD_MUTEX_INITIALIZER, b = PTHREAD_MUTEX_INITIALIZER;
int n;
static void *work(void *p) {
  (void)p;
  pthread_mutex_lock(&a);
  pthread_mutex_lock(&b);
  n++;
  pthread_mutex_unlock(&b);
  pthread_mutex_unlock(&a);
  return 0;
}
int main(void) {
  pthread_t t;
  create_thread(&t, work, 0);
  pthread_join(t, 0);
  pthread_mutex_lock(&b);
  pthread_mutex_lock(&a);
  n++;
  pthread_mutex_unlock(&a);
  pthread_mutex_unlock(&b);
  printf("n = %d\n", n);
  return n;
}

/* Two threads take two mutexes, both in the order a then b, and increment x: deadlock-free.
   With OPPOSITE (deadlock_ab.c) t2 takes b then a: a deadlock under some schedules. */
#include "threads.h"
static pthread_mutex_t a = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t b = PTHREAD_MUTEX_INITIALIZER;
int x;
static void *t1(void *p) {
  (void)p;
  pthread_mutex_lock(&a);
  pthread_mutex_lock(&b);
  x = x + 1;
  pthread_mutex_unlock(&b);
  pthread_mutex_unlock(&a);
  return 0;
}
static void *t2(void *p) {
  (void)p;
#ifdef OPPOSITE
  pthread_mutex_lock(&b);
  pthread_mutex_lock(&a);
#else
  pthread_mutex_lock(&a);
  pthread_mutex_lock(&b);
#endif
  x = x + 1;
  pthread_mutex_unlock(&b);
  pthread_mutex_unlock(&a);
  return 0;
}
int main(void) {
  pthread_t u, v;
  create_thread(&u, t1, 0);
  create_thread(&v, t2, 0);
  pthread_join(u, 0);
  pthread_join(v, 0);
  CHECK(x == 2);
  return x;
}

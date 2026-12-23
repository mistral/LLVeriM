/* Race-free: three threads add to a counter under a mutex; no increment is lost. A second,
   dynamically initialised mutex is taken with trylock around a second counter. */
#include "../threads.h"
#define N 40
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t m2;
static int counter, tries, busy;
static void *work(void *p) {
  (void)p;
  for (int i = 0; i < N; i++) {
    pthread_mutex_lock(&m);
    counter = counter + 1;
    pthread_mutex_unlock(&m);
    if (pthread_mutex_trylock(&m2) == 0) {
      tries = tries + 1;
      pthread_mutex_unlock(&m2);
    } else {
      pthread_mutex_lock(&m2);
      busy = busy + 1;
      pthread_mutex_unlock(&m2);
    }
  }
  return 0;
}
int main(void) {
  pthread_t a, b;
  pthread_mutex_init(&m2, 0);
  pthread_create(&a, 0, work, 0);
  pthread_create(&b, 0, work, 0);
  work(0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  pthread_mutex_destroy(&m2);
  printf("%d %d\n", counter, tries + busy);
  return counter == 3 * N && tries + busy == 3 * N ? 0 : 1;
}

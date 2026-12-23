/* A data race: two unsynchronised increments; under SC the counter ends at 1 or 2. */
#include "../threads.h"
int counter;
static void *inc(void *p) {
  (void)p;
  counter = counter + 1;
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, inc, 0);
  counter = counter + 1;
  pthread_join(t, 0);
  printf("%d\n", counter);
  return counter;
}

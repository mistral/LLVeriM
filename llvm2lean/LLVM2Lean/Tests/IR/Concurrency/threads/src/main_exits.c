/* main returns while its child spins: the process ends, the child with it. */
#include "../threads.h"
static void *spin(void *p) {
  (void)p;
  for (;;) {
  }
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, spin, 0);
  printf("bye\n");
  return 3;
}

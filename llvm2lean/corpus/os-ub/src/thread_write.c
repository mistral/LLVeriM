#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <pthread.h>
static void *t(void *a) {
  (void)a;
  write(1, "t\n", 2);
  return 0;
}
int main(void) {
  pthread_t th;
  if (pthread_create(&th, 0, t, 0)) return 1;
  pthread_join(th, 0);
  return 0;
}

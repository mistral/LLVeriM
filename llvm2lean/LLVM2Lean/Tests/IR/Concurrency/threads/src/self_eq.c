/* pthread_self in the child is the id pthread_create stored; main's own is another. */
#include "../threads.h"
pthread_t seen;
static void *who(void *p) {
  (void)p;
  seen = pthread_self();
  return 0;
}
int main(void) {
  pthread_t t;
  pthread_create(&t, 0, who, 0);
  pthread_join(t, 0);
  printf("child: %s\n", seen == t ? "same" : "different");
  printf("main: %s\n", pthread_self() == t ? "same" : "different");
  return 0;
}

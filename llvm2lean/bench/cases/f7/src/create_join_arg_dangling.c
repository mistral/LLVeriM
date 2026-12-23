/* Mutant of create_join_arg: spawn() passes a pointer to its own local and returns before the
   reader may have read it, so the read may come after the local's lifetime ended. */
#include "threads.h"
int seen;
static void *reader(void *p) {
  seen = *(int *)p;
  return 0;
}
__attribute__((noinline)) pthread_t spawn(int v) {
  pthread_t t;
  int base = v;
  create_thread(&t, reader, &base);
  return t;
}
int main(void) {
  pthread_t t = spawn(21);
  pthread_join(t, 0);
  printf("%d\n", seen);
  return seen;
}

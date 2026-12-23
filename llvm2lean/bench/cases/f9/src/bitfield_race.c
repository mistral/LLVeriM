/* F9 bitfield_race: two threads write two different bitfields of one storage unit (one C memory
   location: a race in C, and in the IR each write is a load-modify-store of the unit). With
   -DCHARS (card bitfield_chars) the fields are adjacent chars: separate memory locations and
   separate bytes, no race in either. */
#include "threads.h"
#ifdef CHARS
struct S { char a; char b; };
#else
struct S { unsigned a : 4; unsigned b : 4; };
#endif
struct S s;
static void *ta(void *p) {
  (void)p;
  s.a = 1;
  return 0;
}
static void *tb(void *p) {
  (void)p;
  s.b = 2;
  return 0;
}
int main(void) {
  pthread_t x, y;
  create_thread(&x, ta, 0);
  create_thread(&y, tb, 0);
  pthread_join(x, 0);
  pthread_join(y, 0);
  printf("%d %d\n", (int)s.a, (int)s.b);
  return 0;
}

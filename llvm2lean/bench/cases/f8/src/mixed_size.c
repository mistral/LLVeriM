/* F8 `mixed_size`: a 64-bit location accessed atomically as a whole, through its 32-bit halves,
   and as plain bytes. Single-threaded first (ordered by program order: defined), then t0 stores
   the 64-bit word while t1 loads the high half atomically: overlapping, not the same bytes, not
   ordered by happens-before. main prints the single-threaded reads and returns r & 0xff. */
#include "f8.h"
union U {
  unsigned long long w;
  unsigned int h[2];
  unsigned char b[8];
} u;
unsigned int r;
void *t0(void *a) { (void)a; __atomic_store_n(&u.w, 0x1111111122222222ULL, RLX); return 0; }
void *t1(void *a) { (void)a; r = __atomic_load_n(&u.h[1], RLX); return 0; }
int main(void) {
  __atomic_store_n(&u.w, 0x0102030405060708ULL, SC);
  unsigned int lo = __atomic_load_n(&u.h[0], SC);
  unsigned int hi = __atomic_load_n(&u.h[1], SC);
  printf("%x %x %x\n", lo, hi, (unsigned)u.b[0]);
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return r & 0xff;
}

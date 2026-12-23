/* F3 ring_buffer: a fixed-capacity FIFO of ints in a malloc block (head, count, capacity),
   push refused when full, indices wrap modulo the capacity. -DMUTANT_OVERFLOW drops the full check
   and the wrap, so the fifth push writes one int past the block (card ring_buffer_overflow). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

struct Ring { int *buf; unsigned head, count, cap; };

__attribute__((noinline)) struct Ring *ring_new(unsigned cap) {
  struct Ring *r = malloc(sizeof *r);
  if (!r) abort();
  r->buf = malloc(cap * sizeof(int));
  if (!r->buf) abort();
  r->head = 0;
  r->count = 0;
  r->cap = cap;
  return r;
}

__attribute__((noinline)) int ring_push(struct Ring *r, int x) {
#ifdef MUTANT_OVERFLOW
  r->buf[r->head + r->count] = x;
#else
  if (r->count == r->cap) return 0;
  r->buf[(r->head + r->count) % r->cap] = x;
#endif
  r->count++;
  return 1;
}

__attribute__((noinline)) int ring_pop(struct Ring *r, int *out) {
  if (r->count == 0) return 0;
  *out = r->buf[r->head];
  r->head = (r->head + 1) % r->cap;
  r->count--;
  return 1;
}

__attribute__((noinline)) void ring_free(struct Ring *r) { free(r->buf); free(r); }

int main(void) {
  struct Ring *r = ring_new(4);
  int pushed = 0, popped = 0, s = 0, x;
  for (int i = 1; i <= 6; ++i) pushed += ring_push(r, i);  /* 1..4 accepted */
  for (int i = 0; i < 2; ++i) if (ring_pop(r, &x)) { popped++; s += x; } /* 1, 2: s = 3 */
  for (int i = 7; i <= 9; ++i) pushed += ring_push(r, i);  /* 7, 8 accepted (wrap) */
  while (ring_pop(r, &x)) { popped++; s = s * 2 + x; }    /* 3, 4, 7, 8: s = 110 */
  ring_free(r);
  printf("pushed=%d popped=%d s=%d\n", pushed, popped, s);
  return s;                                                 /* 110 */
}

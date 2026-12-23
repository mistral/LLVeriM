/* F3 arena: a bump allocator over one malloc block; each allocation rounds the current address
   up to the requested alignment by ptrtoint arithmetic, then derives the result from the base by
   pointer arithmetic (so it keeps the block provenance). -DMUTANT_NOALIGN drops the padding, so the
   double lands at offset 1 (card arena_misaligned). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

struct Arena { char *base; size_t off, cap; };

__attribute__((noinline)) void *arena_alloc(struct Arena *a, size_t size, size_t align) {
  uintptr_t cur = (uintptr_t)(a->base + a->off);
#ifdef MUTANT_NOALIGN
  size_t pad = 0;
  (void)cur;
  (void)align;
#else
  size_t pad = (size_t)(-cur & (align - 1));
#endif
  if (a->off + pad + size > a->cap) return 0;
  void *p = a->base + a->off + pad;
  a->off += pad + size;
  return p;
}

int main(void) {
  struct Arena a;
  a.cap = 64;
  a.off = 0;
  a.base = malloc(64);
  if (!a.base) abort();
  char *c = arena_alloc(&a, 1, 1);
  *c = 7;
  double *d = arena_alloc(&a, sizeof(double), _Alignof(double));
  *d = 2.5;
  int *i = arena_alloc(&a, sizeof(int), _Alignof(int));
  *i = 40;
  long long *l = arena_alloc(&a, sizeof(long long), _Alignof(long long));
  *l = 1000;
  int aligned = ((uintptr_t)d % 8 == 0) + ((uintptr_t)i % 4 == 0) + ((uintptr_t)l % 8 == 0);
  int v = *c + (int)(*d * 2) + *i + (int)(*l / 100); /* 7 + 5 + 40 + 10 = 62 */
  int used = (int)a.off;                              /* 32 when the block is 8-aligned */
  free(a.base);
  printf("aligned=%d v=%d used=%d\n", aligned, v, used);
  return v + aligned;                                 /* 65 */
}

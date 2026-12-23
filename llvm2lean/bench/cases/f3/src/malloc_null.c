/* F3 malloc_null: fill() writes through the result of malloc without a null check. malloc may
   return null (an internal choice in LLVM2Lean, docs: library functions, "Allocations that may
   fail"), and then the first store is UB. */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

__attribute__((noinline)) int fill(int n) {
  int *p = malloc((size_t)n * sizeof(int));
  for (int i = 0; i < n; ++i) p[i] = i; /* no null check */
  int s = 0;
  for (int i = 0; i < n; ++i) s += p[i];
  free(p);
  return s;
}

int main(void) {
  int s = fill(8); /* 28 */
  printf("%d\n", s);
  return s;
}

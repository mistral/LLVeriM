/* F3 free_stack: free of a pointer malloc did not return. release() is external and noinline, so
   -O2 keeps the free on an unknown pointer. Default: the address of a local (card free_stack);
   -DINTERIOR: a pointer one int past the start of a malloc block (card free_interior). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

__attribute__((noinline)) void release(int *p) { free(p); }

int main(int argc, char **argv) {
  (void)argv;
#ifdef INTERIOR
  int *q = malloc(2 * sizeof(int));
  if (!q) return 1;
  q[0] = argc;
  q[1] = argc;
  release(q + 1);
  return 0;
#else
  int x = argc;
  release(&x);
  return x;
#endif
}

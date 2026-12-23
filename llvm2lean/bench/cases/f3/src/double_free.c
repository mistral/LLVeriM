/* F3 double_free: port of corpus/stage2/src/ub_double_free.c (the original hides no input; rt.h
   replaced by declarations). UB in C: the second free of the same block. */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

int main(void) { char *p = malloc(16); if (!p) return 1; p[0] = 'x'; free(p); free(p); puts("unreachable"); return 0; }

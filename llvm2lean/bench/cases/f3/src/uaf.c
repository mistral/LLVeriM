/* F3 uaf: port of corpus/stage2/src/ub_use_after_free.c (the original hides no input; rt.h
   replaced by declarations). UB: a read through the pointer after free. */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

int main(void) { int *p = malloc(sizeof(int)); if (!p) return 1; *p = 41; free(p); int v = *p + 1; printf("%d\n", v); return v; }

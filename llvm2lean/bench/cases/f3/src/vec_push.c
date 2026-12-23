/* F3 vec_push: a growable int vector whose push doubles the capacity with realloc (from a null
   data pointer, so the first realloc acts as malloc). -DMUTANT_DANGLING keeps the data pointer of
   the first push and reads it after the later reallocs invalidated it (card vec_push_dangling). */
typedef __SIZE_TYPE__ size_t;
typedef __UINTPTR_TYPE__ uintptr_t;
int printf(const char *, ...);
int puts(const char *);
void *malloc(size_t);
void *calloc(size_t, size_t);
void *realloc(void *, size_t);
void free(void *);
void abort(void) __attribute__((noreturn));

struct Vec { int *data; int len, cap; };

__attribute__((noinline)) int vec_push(struct Vec *v, int x) {
  if (v->len == v->cap) {
    int nc = v->cap ? 2 * v->cap : 1;
    int *nd = realloc(v->data, (size_t)nc * sizeof(int));
    if (!nd) return 0; /* the old block stays valid and owned */
    v->data = nd;
    v->cap = nc;
  }
  v->data[v->len++] = x;
  return 1;
}

__attribute__((noinline)) int run(int n) {
  struct Vec v = {0, 0, 0};
  int *first = 0;
  for (int i = 0; i < n; ++i) {
    if (!vec_push(&v, i * i)) { free(v.data); return -1; }
    if (i == 0) first = v.data;
  }
#ifdef MUTANT_DANGLING
  int s = first[0]; /* the block of capacity 1: realloc invalidated it at the second push */
#else
  int s = 0;
  (void)first;
#endif
  for (int i = 0; i < v.len; ++i) s += v.data[i];
  int cap = v.cap;
  free(v.data);
  return s + cap;
}

int main(void) {
  int r = run(10); /* 0+1+4+...+81 = 285, capacity 16: 301 */
  printf("%d\n", r);
  return r & 0xff;  /* 45 */
}

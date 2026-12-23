/* A malloc whose result is checked. Whether it succeeds is an internal choice of LLVM2Lean's oracle
   (success in det; `oracle_lists: [[1]]` makes it fail), so both branches are reachable. */
typedef __SIZE_TYPE__ size_t;
int printf(const char *, ...);
void *malloc(size_t);
void free(void *);

int main(void) {
  int *p = malloc(sizeof *p);
  if (!p) {
    printf("null\n");
    return 1;
  }
  *p = 7;
  printf("ok %d\n", *p);
  int r = *p - 7;
  free(p);
  return r;
}

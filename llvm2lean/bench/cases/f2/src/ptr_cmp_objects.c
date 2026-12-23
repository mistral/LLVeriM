/* F2 ptr_cmp_objects: ordering and adjacency of two distinct stack objects. The IR compares
   addresses, so the result depends on the layout; C makes `p < q` across objects UB. */
__attribute__((noinline)) int before(const int *p, const int *q) { return p < q; }
__attribute__((noinline)) int adjacent(const int *p, const int *q) { return p + 1 == q; }

int main(void) {
  int a = 1, b = 2;
  /* 0: b below a; 1: a below b, not adjacent; 3: b right after a */
  return before(&a, &b) + 2 * adjacent(&a, &b);
}

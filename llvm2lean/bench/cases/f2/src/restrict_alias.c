/* F2 restrict_alias (probe): a function with two restrict parameters called with the same
   pointer, while it modifies the object. C: UB; IR: `noalias` violated, UB. Without the
   UB the result would be 12; an optimiser that trusts noalias may give 9. */
__attribute__((noinline)) void accum(int *restrict dst, const int *restrict src) {
  *dst += *src;
  *dst += *src;
}

int main(void) {
  int x = 3;
  accum(&x, &x);
  return x;
}

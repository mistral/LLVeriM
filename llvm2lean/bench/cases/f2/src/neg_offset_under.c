/* MUTANT of neg_offset.c (under). F2 neg_offset: walking an array backwards from its end with negative indices end[-k].
   `sum_back` is noinline and external, so its GEPs take unknown offsets at every level. */
__attribute__((noinline)) int sum_back(const int *end, int n) {
  int s = 0;
  for (int k = 1; k <= n; k++) s += k * end[-k];
  return s;
}

int main(void) {
  int a[4] = {3, 5, 7, 11};
  return sum_back(a + 4, 5); /* MUTANT under: end[-5] is a[-1], before the object */
}

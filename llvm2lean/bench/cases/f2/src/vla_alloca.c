/* MUTANT of vla_loop.c (alloca). F2 vla_loop: the VLA becomes __builtin_alloca, whose memory
   lives until `tri` returns, so the stack grows with every iteration (no stackrestore per
   iteration). The run is unchanged; a stack bound linear in n must fail. */
typedef __SIZE_TYPE__ size_t;
__attribute__((noinline)) int tri(int n) {
  int s = 0;
  for (int k = 1; k <= n; k++) {
    int *v = __builtin_alloca((size_t)k * sizeof(int)); /* MUTANT alloca: freed at return only */
    for (int i = 0; i < k; i++) v[i] = i + 1;
    for (int i = 0; i < k; i++) s += v[i];
  }
  return s;
}

int main(void) { return tri(6); } /* 1 + 3 + 6 + 10 + 15 + 21 = 56 */

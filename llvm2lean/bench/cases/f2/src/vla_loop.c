/* F2 vla_loop: a variable-length array per loop iteration (llvm.stacksave/stackrestore), so
   the stack does not grow with the iterations. `tri` is noinline and external. */
__attribute__((noinline)) int tri(int n) {
  int s = 0;
  for (int k = 1; k <= n; k++) {
    int v[k];
    for (int i = 0; i < k; i++) v[i] = i + 1;
    for (int i = 0; i < k; i++) s += v[i];
  }
  return s;
}

int main(void) { return tri(6); } /* 1 + 3 + 6 + 10 + 15 + 21 = 56 */

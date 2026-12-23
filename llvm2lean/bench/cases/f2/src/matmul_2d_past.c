/* MUTANT of matmul_2d.c (past). F2 matmul_2d (probe): a 2x3 by 3x2 product, then a read of a[0][3]. In C, a[0][3] indexes
   past the row a[0] (UB); in the IR it is an inbounds GEP that stays inside the 24-byte object
   of `a`, so it reads a[1][0]. `at` and `matmul` are noinline and external. */
#define N 2
#define M 3
__attribute__((noinline)) void matmul(int (*c)[N], int (*a)[M], int (*b)[N]) {
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      int s = 0;
      for (int k = 0; k < M; k++) s += a[i][k] * b[k][j];
      c[i][j] = s;
    }
}

__attribute__((noinline)) int at(int (*a)[M], int i, int j) { return a[i][j]; }

int main(void) {
  int a[N][M] = {{1, 2, 3}, {4, 5, 6}};
  int b[M][N] = {{1, 0}, {0, 1}, {1, 1}};
  int c[N][N];
  matmul(c, a, b);                     /* c = {{4, 5}, {10, 11}} */
  int r = c[0][0] + 2 * c[0][1] + 3 * c[1][0] + 4 * c[1][1]; /* 4 + 10 + 30 + 44 = 88 */
  return r + 10 * at(a, 1, M); /* MUTANT past: a[1][3] is one past the end of a */
}

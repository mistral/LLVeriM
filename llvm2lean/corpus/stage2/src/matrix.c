/* 2-D global arrays, triple loop. */
#include "rt.h"
#define N 8
static int A[N][N], B[N][N], C[N][N];
int main(void) {
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) { A[i][j] = i + 2 * j - 5; B[i][j] = (i * j) % 7 - 3; }
  for (int i = 0; i < N; ++i) for (int j = 0; j < N; ++j) { int s = 0; for (int k = 0; k < N; ++k) s += A[i][k] * B[k][j]; C[i][j] = s; }
  int tr = 0; for (int i = 0; i < N; ++i) tr += C[i][i];
  printf("%d %d %d\n", C[0][0], C[N - 1][N - 1], tr);
  return tr & 0x7f;
}

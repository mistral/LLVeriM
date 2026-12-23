/* F2 off_by_one: a loop that stores one past the end of a stack array (i <= N), then sums
   the array. The store a[4] is UB in C and in the IR as written; the optimiser may use that
   UB to drop it. */
#define N 4
int main(void) {
  int a[N];
  int s = 0;
  for (int i = 0; i <= N; i++) a[i] = i; /* a[4] is one past the end */
  for (int i = 0; i < N; i++) s += a[i];
  return s;                              /* 6 if the run gets here */
}

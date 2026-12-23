/* F1 select_freeze: clamp_add evaluates a + b only when a <= lim in C; -O2 speculates the
   `add nsw` and selects, so at (INT_MAX, 1, 0) the select's unselected arm is poison.
   same_twice reads a frozen poison (__builtin_nondeterministic_value lowers to
   `freeze i32 poison`) twice: both uses must see one value. */
int printf(const char *, ...);

__attribute__((noinline)) int clamp_add(int a, int b, int lim) { return a > lim ? lim : a + b; }

__attribute__((noinline)) int same_twice(void) {
  int k = __builtin_nondeterministic_value(0);
  return (k ^ k) + ((k | 1) & 1); /* 0 + 1 for every frozen k */
}

int main(void) {
  int r = clamp_add(2147483647, 1, 0); /* 0 */
  r += clamp_add(1, 2, 10);            /* 3 */
  r += same_twice();                   /* 1 */
  printf("%d\n", r);
  return r;                            /* 4 */
}

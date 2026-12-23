/* F4 fnptr_dispatch: indirect calls through a table of well-typed function pointers.
   `table` is an external, writable global and `apply` is noinline and external, so -O2 cannot
   resolve the callee: the calls stay indirect. */
typedef int (*binop)(int, int);
__attribute__((noinline)) int add(int a, int b) { return a + b; }
__attribute__((noinline)) int sub(int a, int b) { return a - b; }
__attribute__((noinline)) int mul(int a, int b) { return a * b; }
binop table[3] = {add, sub, mul};

__attribute__((noinline)) int apply(int op, int a, int b) { return table[op](a, b); }

int main(void) {
  return apply(0, 3, 4) + apply(1, 10, 3) + apply(2, 5, 6); /* 7 + 7 + 30 = 44 */
}

/* F4 mutant of fnptr_dispatch: table[2] holds `neg`, of type int(int), cast to int(*)(int,int);
   apply calls it with two arguments. C makes the call UB; LangRef makes the IR call's behaviour
   target-specific. On x86-64 SysV the extra argument (in %esi) is ignored: neg(5) = -5. */
typedef int (*binop)(int, int);
__attribute__((noinline)) int add(int a, int b) { return a + b; }
__attribute__((noinline)) int sub(int a, int b) { return a - b; }
__attribute__((noinline)) int neg(int a) { return -a; }
binop table[3] = {add, sub, (binop)neg};

__attribute__((noinline)) int apply(int op, int a, int b) { return table[op](a, b); }

int main(void) {
  return apply(0, 3, 4) + apply(1, 10, 3) + apply(2, 5, 6); /* 7 + 7 - 5 = 9 */
}

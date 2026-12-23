/* F4 setjmp_longjmp: a non-local jump out of a noinline callee back into main.
   jmp_buf is declared by hand (-nostdlibinc): 64 longs, more than glibc's 200-byte
   struct __jmp_buf_tag[1]. glibc exports both `setjmp` and `longjmp`. */
typedef long jmp_buf_t[64];
int setjmp(jmp_buf_t) __attribute__((returns_twice));
void longjmp(jmp_buf_t, int) __attribute__((noreturn));
static jmp_buf_t env;

__attribute__((noinline)) void fail(int code) { longjmp(env, code); }

int main(void) {
  int r = setjmp(env);
  if (r == 0) {
    fail(7);
    return 1; /* not reached */
  }
  return r + 35; /* 42 */
}

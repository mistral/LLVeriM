/* corpus/libc: <assert.h>. A failed assertion calls abort() (a llubi built-in); glibc would
   call __assert_fail, which llubi lacks (LLVM2Lean has it), so the differential corpus keeps
   abort(). Not include-guarded (C11 7.2). */
#undef assert
#ifdef NDEBUG
#define assert(e) ((void)0)
#else
__attribute__((noreturn)) void abort(void);
#define assert(e) ((e) ? (void)0 : abort())
#endif
#ifndef __cplusplus
#define static_assert _Static_assert
#endif

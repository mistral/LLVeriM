/* F8 shared declarations (validation campaign). Self-contained, no system header: the pthread
   prototypes are declared here and the atomics are the GCC/Clang `__atomic` builtins on plain
   ints, as in the pilot's mp.c. CHECK(c): under -DNATIVE (only GenMC and Dartagnan define it)
   an assertion through `__assert_fail`, which Dartagnan models
   (Intrinsics.java STD_ASSERT); everywhere else it compiles to nothing, so llvm2lean-run, llubi,
   native and the sanitizers run the program unchanged. Each program CHECKs that its outcome lies
   in the card's `c` (RC11) set, so a model checker's FAIL means RC11 reaches an outcome the card
   says it cannot. */
typedef unsigned long pthread_t;
int pthread_create(pthread_t *t, const void *attr, void *(*fn)(void *), void *arg);
int pthread_join(pthread_t t, void **ret);
#ifdef NATIVE
void __assert_fail(const char *a, const char *f, unsigned int l, const char *fn);
#define CHECK(c) ((c) ? (void)0 : __assert_fail(#c, __FILE__, __LINE__, __func__))
#else
#define CHECK(c) ((void)0)
#endif
#define RLX __ATOMIC_RELAXED
#define ACQ __ATOMIC_ACQUIRE
#define REL __ATOMIC_RELEASE
#define AR __ATOMIC_ACQ_REL
#define SC __ATOMIC_SEQ_CST
typedef union { char __size[40]; long __align; } pthread_mutex_t; /* glibc x86-64 layout, as LLVM2Lean/Tests/IR/Concurrency/threads/threads.h */
int pthread_mutex_lock(pthread_mutex_t *m);
int pthread_mutex_unlock(pthread_mutex_t *m);
void *malloc(unsigned long n);
void free(void *p);
int printf(const char *fmt, ...);

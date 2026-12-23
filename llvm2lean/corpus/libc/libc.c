/* corpus/libc: a small C library linked as IR into differential-testing programs.

   llubi implements only malloc, calloc, free, puts, printf, exit, abort (and terminate, new,
   delete); every other external call stops it, so llubi runs the program with this file linked
   in. Our interpreter has built-in semantics, with their C17 undefined behaviour, for memcpy,
   memmove, memset, strlen, putchar, the string readers (memcmp, bcmp, memchr, strnlen,
   strcmp, strncmp, strchr, strrchr, strstr, strspn, strcspn, strpbrk), the string writers
   (mempcpy, bzero, strcpy, stpcpy, strncpy, strcat, strncat, strdup), atoi and atol too, and
   rejects a module
   that defines a function under such a name and prototype (LLVM treats calls to it as the library
   function's). So the file is built twice (scripts/corpus/build.py): whole, for llubi, and with
   CORPUS_LIBC_OMIT_BUILTINS, without those definitions (`OMIT_BUILTIN` below), for our
   interpreter, which runs the
   module where they stay declarations, when the program calls one of them (else both run the
   whole file). The rest is the same C code in both builds; their IR differs in the attribute
   groups (the second has no "no-builtin-<name>" string for them) and in the built-ins that the
   other functions call (strcat's strlen, strspn's strchr …: the built-ins, in the second). The three mem*
   wrappers make the C17 cases the llvm.mem* intrinsics define UB (a null pointer, memcpy onto
   itself), as the built-ins do; a dangling pointer with a zero size stays defined here (an
   intrinsic of length 0 is a no-op) and UB for the built-in.

   Rules for this file:
   - It is compiled with -fno-builtin-<name> for each function it defines (scripts/corpus/build.py),
     so loop-idiom recognition and SimplifyLibCalls do not turn these loops back into calls of
     its own functions (putchar's printf("%c") would otherwise become a call to putchar itself).
   - It is linked after the program is optimised (llvm-link --only-needed), so calls that the
     optimiser introduces (bcmp, strlen, putchar, stpcpy, ...) resolve here too.
   - Everything is plain, UB-free C for every input on which the C standard defines the
     function; byte loops use indices rather than pointer differences or comparisons between
     unrelated objects, which would make results depend on the address layout. memcpy, memmove
     and memset are wrappers around the llvm.mem* intrinsics, which both executors model.
   - C locale only; no errno. */

#include <stddef.h>

typedef unsigned char uchar;

int printf(const char *restrict, ...);
void *malloc(size_t);
void free(void *);

/* The functions our interpreter has as built-ins (the header above): under
   CORPUS_LIBC_OMIT_BUILTINS only these declarations stay, and each definition is left out. */
void *memcpy(void *restrict d, const void *restrict s, size_t n);
void *memmove(void *d, const void *s, size_t n);
void *memset(void *d, int c, size_t n);
size_t strlen(const char *s);
int putchar(int c);
int memcmp(const void *a, const void *b, size_t n);
int bcmp(const void *a, const void *b, size_t n);
void *memchr(const void *s, int c, size_t n);
size_t strnlen(const char *s, size_t max);
int strcmp(const char *a, const char *b);
int strncmp(const char *a, const char *b, size_t n);
char *strchr(const char *s, int c);
char *strrchr(const char *s, int c);
char *strstr(const char *h, const char *n);
size_t strspn(const char *s, const char *set);
size_t strcspn(const char *s, const char *set);
char *strpbrk(const char *s, const char *set);
void *mempcpy(void *restrict d, const void *restrict s, size_t n);
void bzero(void *d, size_t n);
char *strcpy(char *restrict d, const char *restrict s);
char *stpcpy(char *restrict d, const char *restrict s);
char *strncpy(char *restrict d, const char *restrict s, size_t n);
char *strcat(char *restrict d, const char *restrict s);
char *strncat(char *restrict d, const char *restrict s, size_t n);
char *strdup(const char *s);
#ifdef CORPUS_LIBC_OMIT_BUILTINS
#define OMIT_BUILTIN 1
#else
#define OMIT_BUILTIN 0
#endif

/* <string.h> */

/* C17 7.24.1p2: the pointers must be valid even when n is 0; 7.24.2.1p2: memcpy between
   overlapping objects is undefined. The intrinsics define both cases. */
#if !OMIT_BUILTIN
void *memcpy(void *restrict d, const void *restrict s, size_t n) {
  if (!d || !s || (n && d == s))
    __builtin_unreachable();
  __builtin_memcpy(d, s, n);
  return d;
}
#endif

#if !OMIT_BUILTIN
void *memmove(void *d, const void *s, size_t n) {
  if (!d || !s)
    __builtin_unreachable();
  __builtin_memmove(d, s, n);
  return d;
}
#endif

#if !OMIT_BUILTIN
void *memset(void *d, int c, size_t n) {
  if (!d)
    __builtin_unreachable();
  __builtin_memset(d, c, n);
  return d;
}
#endif

#if !OMIT_BUILTIN
void *mempcpy(void *restrict d, const void *restrict s, size_t n) {
  __builtin_memcpy(d, s, n);
  return (char *)d + n;
}
#endif

#if !OMIT_BUILTIN
int memcmp(const void *a, const void *b, size_t n) {
  const uchar *p = a, *q = b;
  for (size_t i = 0; i < n; i++)
    if (p[i] != q[i])
      return p[i] < q[i] ? -1 : 1;
  return 0;
}
#endif

#if !OMIT_BUILTIN
int bcmp(const void *a, const void *b, size_t n) { return memcmp(a, b, n); }
#endif

void bcopy(const void *s, void *d, size_t n) { __builtin_memmove(d, s, n); }

#if !OMIT_BUILTIN
void bzero(void *d, size_t n) { __builtin_memset(d, 0, n); }
#endif

#if !OMIT_BUILTIN
void *memchr(const void *s, int c, size_t n) {
  const uchar *p = s;
  for (size_t i = 0; i < n; i++)
    if (p[i] == (uchar)c)
      return (void *)(p + i);
  return NULL;
}
#endif

#if !OMIT_BUILTIN
size_t strlen(const char *s) {
  size_t n = 0;
  while (s[n])
    n++;
  return n;
}
#endif

#if !OMIT_BUILTIN
size_t strnlen(const char *s, size_t max) {
  size_t n = 0;
  while (n < max && s[n])
    n++;
  return n;
}
#endif

#if !OMIT_BUILTIN
char *strcpy(char *restrict d, const char *restrict s) {
  size_t i = 0;
  while ((d[i] = s[i]) != 0)
    i++;
  return d;
}
#endif

#if !OMIT_BUILTIN
char *stpcpy(char *restrict d, const char *restrict s) {
  size_t i = 0;
  while ((d[i] = s[i]) != 0)
    i++;
  return d + i;
}
#endif

#if !OMIT_BUILTIN
char *strncpy(char *restrict d, const char *restrict s, size_t n) {
  size_t i = 0;
  for (; i < n && s[i]; i++)
    d[i] = s[i];
  for (; i < n; i++)
    d[i] = 0;
  return d;
}
#endif

#if !OMIT_BUILTIN
char *strcat(char *restrict d, const char *restrict s) {
  strcpy(d + strlen(d), s);
  return d;
}
#endif

#if !OMIT_BUILTIN
char *strncat(char *restrict d, const char *restrict s, size_t n) {
  size_t k = strlen(d), i = 0;
  for (; i < n && s[i]; i++)
    d[k + i] = s[i];
  d[k + i] = 0;
  return d;
}
#endif

#if !OMIT_BUILTIN
int strcmp(const char *a, const char *b) {
  size_t i = 0;
  while (a[i] && a[i] == b[i])
    i++;
  return (uchar)a[i] < (uchar)b[i] ? -1 : (uchar)a[i] > (uchar)b[i];
}
#endif

#if !OMIT_BUILTIN
int strncmp(const char *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != b[i])
      return (uchar)a[i] < (uchar)b[i] ? -1 : 1;
    if (!a[i])
      return 0;
  }
  return 0;
}
#endif

#if !OMIT_BUILTIN
char *strchr(const char *s, int c) {
  for (size_t i = 0;; i++) {
    if (s[i] == (char)c)
      return (char *)(s + i);
    if (!s[i])
      return NULL;
  }
}
#endif

#if !OMIT_BUILTIN
char *strrchr(const char *s, int c) {
  const char *r = NULL;
  for (size_t i = 0;; i++) {
    if (s[i] == (char)c)
      r = s + i;
    if (!s[i])
      return (char *)r;
  }
}
#endif

#if !OMIT_BUILTIN
char *strstr(const char *h, const char *n) {
  size_t m = strlen(n);
  for (size_t i = 0;; i++) {
    if (strncmp(h + i, n, m) == 0)
      return (char *)(h + i);
    if (!h[i])
      return NULL;
  }
}
#endif

#if !OMIT_BUILTIN
size_t strspn(const char *s, const char *set) {
  size_t i = 0;
  while (s[i] && strchr(set, s[i]))
    i++;
  return i;
}
#endif

#if !OMIT_BUILTIN
size_t strcspn(const char *s, const char *set) {
  size_t i = 0;
  while (s[i] && !strchr(set, s[i]))
    i++;
  return i;
}
#endif

#if !OMIT_BUILTIN
char *strpbrk(const char *s, const char *set) {
  size_t i = strcspn(s, set);
  return s[i] ? (char *)(s + i) : NULL;
}
#endif

#if !OMIT_BUILTIN
char *strdup(const char *s) {
  size_t n = strlen(s) + 1;
  char *d = malloc(n);
  if (d)
    __builtin_memcpy(d, s, n);
  return d;
}
#endif

/* <strings.h> */

int ffs(int x) {
  unsigned u = (unsigned)x;
  for (int i = 0; i < 32; i++)
    if (u & (1u << i))
      return i + 1;
  return 0;
}

int ffsl(long x) {
  unsigned long u = (unsigned long)x;
  for (int i = 0; i < 64; i++)
    if (u & (1ul << i))
      return i + 1;
  return 0;
}

int ffsll(long long x) { return ffsl((long)x); }

/* <stdlib.h> (malloc, calloc, free, exit, abort are llubi built-ins) */

int abs(int x) { return x < 0 ? -x : x; }
long labs(long x) { return x < 0 ? -x : x; }
long long llabs(long long x) { return x < 0 ? -x : x; }

/* atoi and atol: built-ins of our interpreter too (IR/Sem/Libc/Conv.lean, UB where the value does
   not fit), so the definitions are left out under CORPUS_LIBC_OMIT_BUILTINS and the declarations
   stay. */
long atol(const char *s);
int atoi(const char *s);

#if !OMIT_BUILTIN
static int is_space(int c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

long atol(const char *s) {
  size_t i = 0;
  while (is_space((uchar)s[i]))
    i++;
  int neg = s[i] == '-';
  if (s[i] == '-' || s[i] == '+')
    i++;
  /* Accumulate negatively so that LONG_MIN does not overflow. */
  long v = 0;
  for (; s[i] >= '0' && s[i] <= '9'; i++)
    v = v * 10 - (s[i] - '0');
  return neg ? v : -v;
}

int atoi(const char *s) { return (int)atol(s); }
#endif

/* Insertion sort, byte-wise swaps: no recursion, no scratch buffer. */
void qsort(void *base, size_t n, size_t sz, int (*cmp)(const void *, const void *)) {
  uchar *b = base;
  for (size_t i = 1; i < n; i++)
    for (size_t j = i; j > 0 && cmp(b + (j - 1) * sz, b + j * sz) > 0; j--)
      for (size_t k = 0; k < sz; k++) {
        uchar t = b[(j - 1) * sz + k];
        b[(j - 1) * sz + k] = b[j * sz + k];
        b[j * sz + k] = t;
      }
}

void *bsearch(const void *key, const void *base, size_t n, size_t sz,
              int (*cmp)(const void *, const void *)) {
  const uchar *b = base;
  size_t lo = 0, hi = n;
  while (lo < hi) {
    size_t mid = lo + (hi - lo) / 2;
    int c = cmp(key, b + mid * sz);
    if (c == 0)
      return (void *)(b + mid * sz);
    if (c < 0)
      hi = mid;
    else
      lo = mid + 1;
  }
  return NULL;
}

/* <stdio.h> (printf and puts are llubi built-ins) */

#if !OMIT_BUILTIN
int putchar(int c) {
  printf("%c", c);
  return (uchar)c;
}
#endif

/* <ctype.h>, "C" locale: built-ins of our interpreter too (IR/Sem/Libc/Ctype.lean, UB outside
   unsigned char and EOF), so the definitions are left out under CORPUS_LIBC_OMIT_BUILTINS and the
   declarations stay. isblank, isascii and toascii have no definition here. */

int isdigit(int c);
int isupper(int c);
int islower(int c);
int isalpha(int c);
int isalnum(int c);
int isxdigit(int c);
int isspace(int c);
int isprint(int c);
int isgraph(int c);
int iscntrl(int c);
int ispunct(int c);
int toupper(int c);
int tolower(int c);

#if !OMIT_BUILTIN
int isdigit(int c) { return c >= '0' && c <= '9'; }
int isupper(int c) { return c >= 'A' && c <= 'Z'; }
int islower(int c) { return c >= 'a' && c <= 'z'; }
int isalpha(int c) { return isupper(c) || islower(c); }
int isalnum(int c) { return isalpha(c) || isdigit(c); }
int isxdigit(int c) { return isdigit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'); }
int isspace(int c) { return is_space(c); }
int isprint(int c) { return c >= 0x20 && c < 0x7f; }
int isgraph(int c) { return c > 0x20 && c < 0x7f; }
int iscntrl(int c) { return (c >= 0 && c < 0x20) || c == 0x7f; }
int ispunct(int c) { return isgraph(c) && !isalnum(c); }
int toupper(int c) { return islower(c) ? c - 'a' + 'A' : c; }
int tolower(int c) { return isupper(c) ? c - 'A' + 'a' : c; }
#endif

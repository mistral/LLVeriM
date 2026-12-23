/* Rows L02 and L03: how far memcmp, strncmp, memchr and strnlen read. Each object ends at a
   PROT_NONE page, so a read past the stop faults; the counts depend on the string code glibc's
   ifunc picks for the CPU (the stored run: x86-64 with AVX2). */
// CFLAGS: -O0 -fno-builtin -w -std=gnu17
/* REV-RD probe: do glibc's memcmp, strncmp, memchr, strnlen read past the
   first difference / match / NUL?  Each object ends at a PROT_NONE page; a
   read past the stop faults.  Build: gcc -O0 -fno-builtin -w gp.c -o gp */
#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static sigjmp_buf jb;
static void h(int s) { (void)s; siglongjmp(jb, 1); }

typedef int (*cmp_t)(const void *, const void *, size_t);
typedef int (*scmp_t)(const char *, const char *, size_t);
typedef void *(*chr_t)(const void *, int, size_t);
typedef size_t (*nlen_t)(const char *, size_t);
static volatile cmp_t MEMCMP = memcmp;
static volatile scmp_t STRNCMP = strncmp;
static volatile chr_t MEMCHR = memchr;
static volatile nlen_t STRNLEN = strnlen;

int main(void) {
  long pg = sysconf(_SC_PAGESIZE);
  char *m = mmap(0, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  mprotect(m + pg, pg, PROT_NONE);
  struct sigaction sa = {0};
  sa.sa_handler = h;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGSEGV, &sa, 0);
  sigaction(SIGBUS, &sa, 0);
  static char big[512];
  memset(big, 'z', sizeof big - 1);
  size_t ns[] = {2, 3, 8, 16, 33, 64, 100, 300};
  const char *names[] = {"memcmp diff@0", "memcmp diff@last", "strncmp diff@0", "strncmp NUL@last",
                         "memchr match@last", "strnlen NUL@last"};
  for (int f = 0; f < 6; f++) {
    int faults = 0, runs = 0, firstk = -1;
    size_t firstn = 0;
    for (int k = 1; k <= 64; k++) {       /* object of k bytes ending at the guard page */
      char *o = m + pg - k;
      memset(o, 'z', k);
      for (unsigned i = 0; i < sizeof ns / sizeof ns[0]; i++) {
        size_t n = ns[i];
        if (n <= (size_t)k) continue;     /* only n beyond the object */
        switch (f) {
        case 0: o[0] = 'a'; break;                    /* differs from big at byte 0 */
        case 1: memset(o, 'z', k); o[k - 1] = 'a'; break; /* differs at the last byte */
        case 2: o[0] = 'a'; break;
        case 3: memset(o, 'z', k); o[k - 1] = 0; break;   /* NUL at the last byte */
        case 4: memset(o, 'z', k); o[k - 1] = 'q'; break; /* match at the last byte */
        case 5: memset(o, 'z', k); o[k - 1] = 0; break;
        }
        runs++;
        volatile long r = 0;
        if (sigsetjmp(jb, 1) == 0) {
          switch (f) {
          case 0: case 1: r = MEMCMP(o, big, n); break;
          case 2: case 3: r = STRNCMP(o, big, n); break;
          case 4: r = (long)(MEMCHR(o, 'q', n) != 0); break;
          case 5: r = (long)STRNLEN(o, n); break;
          }
          (void)r;
        } else {
          faults++;
          if (firstk < 0) { firstk = k; firstn = n; }
        }
      }
    }
    printf("%-20s runs=%d faults=%d first_fault_k=%d n=%zu\n", names[f], runs, faults, firstk, firstn);
  }
  return 0;
}

/* osrec.c: record a native run's system calls in the format of `--os-replay`
 * (LLVM2Lean/IR/Sem/Sys/Replay.lean, module docstring).
 *
 * Link the program with this file and ld's wrapping of each recorded entry:
 *
 *   clang prog.ll osrec.c -Wl,--wrap=read,--wrap=write,--wrap=close,--wrap=lseek \
 *     -Wl,--wrap=fstat,--wrap=clock_gettime,--wrap=getrandom,--wrap=getpid,--wrap=getppid
 *
 * ld replaces every undefined reference to `X` in the objects it links by `__wrap_X`, and
 * `__real_X` by the C library's `X`, so the program's own calls of these functions come here,
 * while the C library's internal calls (stdio's flushes, the start-up code) do not: the record
 * holds the calls the semantics runs, not those of the C library. Link the C library
 * dynamically.
 *
 * With `OSREC_FILE` set, a constructor opens that file and writes the first line and the `start`
 * line (the modes of descriptors 0 to 2, the process's ids and its umask); each wrapped call then
 * writes one `call` line, with the kernel's result: the C library's -1 and `errno` become minus
 * the error number. The end line (`exit N` or `signal N`) is the caller's to append, from the
 * wait status. Without `OSREC_FILE` the wrappers only call through. One thread (`t0`) only.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <unistd.h>

ssize_t __real_read(int fd, void *buf, size_t n);
ssize_t __real_write(int fd, const void *buf, size_t n);
int __real_close(int fd);
off_t __real_lseek(int fd, off_t off, int whence);
int __real_fstat(int fd, struct stat *st);
int __real_clock_gettime(clockid_t id, struct timespec *ts);
ssize_t __real_getrandom(void *buf, size_t n, unsigned int flags);
pid_t __real_getpid(void);
pid_t __real_getppid(void);

static int rec_fd = -1;

/* Write all of `s`, retrying short writes; recording errors are ignored. */
static void rec_put(const char *s, size_t n) {
  while (rec_fd >= 0 && n > 0) {
    ssize_t k = __real_write(rec_fd, s, n);
    if (k <= 0) return;
    s += k;
    n -= (size_t)k;
  }
}

static void rec_printf(const char *fmt, ...) {
  char line[512];
  va_list ap;
  va_start(ap, fmt);
  int k = vsnprintf(line, sizeof line, fmt, ap);
  va_end(ap);
  if (k > 0) rec_put(line, (size_t)k < sizeof line ? (size_t)k : sizeof line - 1);
}

/* ` in HEX` or ` out HEX`: two lower-case digits a byte, `-` for none. */
static void rec_bytes(const char *tag, const unsigned char *b, long n) {
  static const char digits[] = "0123456789abcdef";
  char chunk[1024];
  rec_printf(" %s ", tag);
  if (n <= 0) {
    rec_put("-", 1);
    return;
  }
  size_t k = 0;
  for (long i = 0; i < n; i++) {
    chunk[k++] = digits[b[i] >> 4];
    chunk[k++] = digits[b[i] & 15];
    if (k == sizeof chunk) {
      rec_put(chunk, k);
      k = 0;
    }
  }
  rec_put(chunk, k);
}

/* The kernel's word: the result, or minus the error number. */
static long word(long r, int err) { return r < 0 ? -(long)err : r; }

static const char *mode_of(int fd) {
  int fl = fcntl(fd, F_GETFL);
  if (fl < 0) return NULL;
  switch (fl & O_ACCMODE) {
  case O_RDONLY: return "read";
  case O_WRONLY: return "write";
  default: return "read-write";
  }
}

__attribute__((constructor)) static void osrec_start(void) {
  const char *path = getenv("OSREC_FILE");
  if (!path || !*path) return;
  rec_fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
  if (rec_fd < 0) return;
  /* Keep the record off descriptors 0 to 2, which the program owns. */
  if (rec_fd < 3) {
    int moved = fcntl(rec_fd, F_DUPFD_CLOEXEC, 10);
    __real_close(rec_fd);
    rec_fd = moved;
  }
  mode_t um = umask(0);
  umask(um);
  rec_printf("llvm2lean-os-replay 1\nstart");
  static const char *const names[3] = {"stdin", "stdout", "stderr"};
  for (int fd = 0; fd < 3; fd++) {
    const char *m = mode_of(fd);
    if (m) rec_printf(" %s %s", names[fd], m);
  }
  rec_printf(" pid %d ppid %d uid %u gid %u umask %03o\n", (int)__real_getpid(),
             (int)__real_getppid(), (unsigned)getuid(), (unsigned)getgid(), (unsigned)um);
}

ssize_t __wrap_read(int fd, void *buf, size_t n) {
  ssize_t r = __real_read(fd, buf, n);
  int err = errno;
  rec_printf("call t0 read %d * %zu = %ld", fd, n, word(r, err));
  rec_bytes("out", buf, r);
  rec_put("\n", 1);
  errno = err;
  return r;
}

ssize_t __wrap_write(int fd, const void *buf, size_t n) {
  ssize_t r = __real_write(fd, buf, n);
  int err = errno;
  rec_printf("call t0 write %d * %zu = %ld", fd, n, word(r, err));
  rec_bytes("in", buf, r);
  rec_put("\n", 1);
  errno = err;
  return r;
}

int __wrap_close(int fd) {
  int r = __real_close(fd);
  int err = errno;
  rec_printf("call t0 close %d = %ld\n", fd, word(r, err));
  errno = err;
  return r;
}

off_t __wrap_lseek(int fd, off_t off, int whence) {
  off_t r = __real_lseek(fd, off, whence);
  int err = errno;
  rec_printf("call t0 lseek %d %lld %d = %ld\n", fd, (long long)off, whence, word(r, err));
  errno = err;
  return r;
}

static unsigned long long ns_of(struct timespec t) {
  return (unsigned long long)t.tv_sec * 1000000000ull + (unsigned long long)t.tv_nsec;
}

int __wrap_fstat(int fd, struct stat *st) {
  int r = __real_fstat(fd, st);
  int err = errno;
  rec_printf("call t0 fstat %d * = %ld", fd, word(r, err));
  if (r == 0)
    rec_printf(" stat %llu %llu %u %llu %u %u %llu %lld %lld %lld %llu %llu %llu",
               (unsigned long long)st->st_dev, (unsigned long long)st->st_ino,
               (unsigned)st->st_mode, (unsigned long long)st->st_nlink, (unsigned)st->st_uid,
               (unsigned)st->st_gid, (unsigned long long)st->st_rdev, (long long)st->st_size,
               (long long)st->st_blksize, (long long)st->st_blocks, ns_of(st->st_atim),
               ns_of(st->st_mtim), ns_of(st->st_ctim));
  rec_put("\n", 1);
  errno = err;
  return r;
}

int __wrap_clock_gettime(clockid_t id, struct timespec *ts) {
  int r = __real_clock_gettime(id, ts);
  int err = errno;
  rec_printf("call t0 clock_gettime %d * = %ld", (int)id, word(r, err));
  if (r == 0) rec_printf(" time %lld %ld", (long long)ts->tv_sec, (long)ts->tv_nsec);
  rec_put("\n", 1);
  errno = err;
  return r;
}

ssize_t __wrap_getrandom(void *buf, size_t n, unsigned int flags) {
  ssize_t r = __real_getrandom(buf, n, flags);
  int err = errno;
  rec_printf("call t0 getrandom * %zu %u = %ld", n, flags, word(r, err));
  rec_bytes("out", buf, r);
  rec_put("\n", 1);
  errno = err;
  return r;
}

pid_t __wrap_getpid(void) {
  pid_t r = __real_getpid();
  rec_printf("call t0 getpid = %d\n", (int)r);
  return r;
}

pid_t __wrap_getppid(void) {
  pid_t r = __real_getppid();
  rec_printf("call t0 getppid = %d\n", (int)r);
  return r;
}

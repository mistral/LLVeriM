/*
 * The native probe of the OS library's kernel readings, for x86-64 Linux.
 *
 * Calls each modelled system call through syscall(2) with the number that the system's headers
 * give, and prints what the kernel answers, one fact per line, in the format that
 * `FVM/Validations/OS/Recorded.lean` records and checks:
 *
 *   kernel <release>              the running kernel (uname -r)
 *   libc <version>                the system library that supplies syscall(2) and the headers
 *   nr <name> <number>            a system-call number, from <sys/syscall.h>
 *   errno <number> <name>         an error number and its name, from strerrorname_np(3)
 *   case <id> <row> <ret> <err>   a call's result: <ret> as returned, <err> the error's name or -
 *   obs <id> <key> <value>        a fact observed after a call, a decimal number
 *
 * <row> names the reading that the case backs (docs: operating system, "Kernel readings"). The
 * probe runs in a scratch folder of its own and writes files only there; `run-probe.sh` builds and
 * runs it.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <gnu/libc-version.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static void put_case(const char *id, const char *row, long r) {
  const char *e = r < 0 ? strerrorname_np(errno) : NULL;
  printf("case %s %s %ld %s\n", id, row, r, e ? e : "-");
}

#define CASE(id, row, call) do { errno = 0; put_case(id, row, (long)(call)); } while (0)
#define OBS(id, key, v) printf("obs %s %s %lld\n", id, key, (long long)(v))

/* How many leading bytes of buf a call writes: the call runs twice, over two fills, and a byte
   counts as written when it differs from the fill in either run. */
static size_t written(long (*call)(void *, void *), void *arg, unsigned char *buf, size_t n) {
  size_t last = 0;
  for (int k = 0; k < 2; k++) {
    unsigned char fill = k ? 0x55 : 0xaa;
    memset(buf, fill, n);
    if (call(arg, buf) < 0) return 0;
    for (size_t i = 0; i < n; i++) if (buf[i] != fill && i + 1 > last) last = i + 1;
  }
  return last;
}

static uint64_t le(const unsigned char *p, int w) {
  uint64_t v = 0;
  for (int i = w - 1; i >= 0; i--) v = v << 8 | p[i];
  return v;
}

static long do_fstat(void *fd, void *buf) { return syscall(SYS_fstat, *(int *)fd, buf); }
static long do_clock(void *id, void *buf) { return syscall(SYS_clock_gettime, *(long *)id, buf); }

/* The facts of one `fstat` (row K14): its result, the type bits of st_mode at offset 24, the
   bytes written, the padding zeroed, and st_ino at offset 8 against stat(2)'s. */
static void probe_fstat(const char *id, int fd) {
  unsigned char buf[160];
  struct stat st;
  CASE(id, "K14", syscall(SYS_fstat, fd, buf));
  OBS(id, "type", le(buf + 24, 4) & S_IFMT);
  OBS(id, "written", written(do_fstat, &fd, buf, sizeof buf));
  int zero = le(buf + 36, 4) == 0 && le(buf + 120, 8) == 0 && le(buf + 128, 8) == 0 &&
             le(buf + 136, 8) == 0;
  OBS(id, "padding_zero", zero);
  fstat(fd, &st);
  OBS(id, "ino_at_8", le(buf + 8, 8) == (uint64_t)st.st_ino);
}

static void child_exit(const char *id, const char *row, long nr, long status) {
  pid_t c = fork();
  if (c == 0) { syscall(nr, status); _exit(99); }
  int ws = 0;
  waitpid(c, &ws, 0);
  OBS(id, "exited", WIFEXITED(ws));
  OBS(id, "status", WEXITSTATUS(ws));
  (void)row;
}

int main(void) {
  struct utsname u;
  uname(&u);
  printf("kernel %s\nlibc %s\n", u.release, gnu_get_libc_version());

  printf("nr read %d\nnr write %d\nnr close %d\nnr fstat %d\nnr lseek %d\nnr getpid %d\n"
         "nr exit %d\nnr getppid %d\nnr gettid %d\nnr clock_gettime %d\nnr exit_group %d\n"
         "nr newfstatat %d\nnr getrandom %d\n",
         SYS_read, SYS_write, SYS_close, SYS_fstat, SYS_lseek, SYS_getpid, SYS_exit, SYS_getppid,
         SYS_gettid, SYS_clock_gettime, SYS_exit_group, SYS_newfstatat, SYS_getrandom);
  for (int e = 1; e < 200; e++) {
    const char *n = strerrorname_np(e);
    if (n) printf("errno %d %s\n", e, n);
  }

  static char data[12345];
  int fd = open("f.tmp", O_CREAT | O_RDWR | O_TRUNC, 0600);
  write(fd, data, sizeof data);
  int p[2];
  pipe(p);
  int null = open("/dev/null", O_RDWR);
  int dir = open(".", O_RDONLY | O_DIRECTORY);
  char b[16];

  /* K01: close frees the descriptor; a second close is EBADF. */
  int fc = open("f.tmp", O_RDONLY);
  CASE("close.open", "K01", syscall(SYS_close, fc));
  CASE("close.again", "K01", syscall(SYS_close, fc));

  /* K03: the counts. A count of 0 moves nothing; a huge count from a valid buffer to /dev/null
     is cut at MAX_RW_COUNT before the device sees it; a count above SSIZE_MAX fails access_ok. */
  CASE("write.reg.count0", "K03", syscall(SYS_write, fd, b, 0));
  CASE("write.pipe.count0", "K03", syscall(SYS_write, p[1], b, 0));
  CASE("write.null.count2^40", "K03", syscall(SYS_write, null, data, (size_t)1 << 40));
  CASE("write.count.SIZE_MAX", "K03", syscall(SYS_write, fd, b, (size_t)-1));
  CASE("read.reg.count0", "K03", syscall(SYS_read, fd, b, 0));
  CASE("read.closed", "K03", syscall(SYS_read, fc, b, 1));
  CASE("write.closed", "K03", syscall(SYS_write, fc, b, 1));

  /* K04: lseek's errors and their order. */
  CASE("lseek.end", "K04", syscall(SYS_lseek, fd, 0L, SEEK_END));
  CASE("lseek.negative", "K04", syscall(SYS_lseek, fd, -1L, SEEK_SET));
  CASE("lseek.past_end", "K04", syscall(SYS_lseek, fd, 1000000L, SEEK_SET));
  CASE("lseek.whence9", "K04", syscall(SYS_lseek, fd, 0L, 9));
  CASE("lseek.pipe.cur", "K04", syscall(SYS_lseek, p[0], 0L, SEEK_CUR));
  CASE("lseek.pipe.data", "K04", syscall(SYS_lseek, p[0], 0L, SEEK_DATA));
  CASE("lseek.pipe.hole", "K04", syscall(SYS_lseek, p[0], 0L, SEEK_HOLE));
  CASE("lseek.pipe.whence9", "K04", syscall(SYS_lseek, p[0], 0L, 9));
  CASE("lseek.closed", "K04", syscall(SYS_lseek, fc, 0L, SEEK_SET));

  /* K09: clock ids, and the record that clock_gettime writes. */
  static const long ids[] = {-7, -6, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16,
                             23, 24};
  for (size_t i = 0; i < sizeof ids / sizeof ids[0]; i++) {
    char id[40];
    struct timespec ts;
    snprintf(id, sizeof id, "clock.id%ld", ids[i]);
    CASE(id, "K09", syscall(SYS_clock_gettime, ids[i], &ts));
  }
  {
    unsigned char buf[24];
    long id = CLOCK_MONOTONIC;
    OBS("clock.monotonic", "written", written(do_clock, &id, buf, sizeof buf));
    syscall(SYS_clock_gettime, CLOCK_MONOTONIC, buf);
    uint64_t s1 = le(buf, 8), n1 = le(buf + 8, 8);
    syscall(SYS_clock_gettime, CLOCK_MONOTONIC, buf);
    uint64_t s2 = le(buf, 8), n2 = le(buf + 8, 8);
    OBS("clock.monotonic", "nsec_below_1e9", n1 < 1000000000 && n2 < 1000000000);
    OBS("clock.monotonic", "not_back", s2 > s1 || (s2 == s1 && n2 >= n1));
  }

  /* K10: getrandom's flags and lengths, into valid buffers. */
  {
    size_t big = (size_t)1 << 20;
    unsigned char *m = mmap(NULL, big, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CASE("getrandom.len0", "K10", syscall(SYS_getrandom, b, 0, 0));
    CASE("getrandom.nonblock_random", "K10", syscall(SYS_getrandom, b, 16, 3));
    CASE("getrandom.random_insecure", "K10", syscall(SYS_getrandom, b, 16, 6));
    CASE("getrandom.flags8", "K10", syscall(SYS_getrandom, b, 16, 8));
    CASE("getrandom.len4096", "K10", syscall(SYS_getrandom, m, 4096, 0));
    CASE("getrandom.len1MiB", "K10", syscall(SYS_getrandom, m, big, 0));
    munmap(m, big);
  }

  /* K11: the exit status keeps its low 8 bits, for exit_group and exit. */
  child_exit("exit_group.0x1234", "K11", SYS_exit_group, 0x1234);
  child_exit("exit_group.256", "K11", SYS_exit_group, 256);
  child_exit("exit.0x1ff", "K11", SYS_exit, 0x1ff);

  /* K14: fstat on each kind of descriptor, and newfstatat with AT_EMPTY_PATH. */
  probe_fstat("fstat.regular", fd);
  {
    unsigned char buf[160];
    syscall(SYS_fstat, fd, buf);
    OBS("fstat.regular", "size_at_48", le(buf + 48, 8));
    OBS("fstat.regular", "nlink_at_16", le(buf + 16, 8));
    unsigned char buf2[160];
    CASE("newfstatat.empty_path", "K14",
         syscall(SYS_newfstatat, fd, "", buf2, AT_EMPTY_PATH));
    OBS("newfstatat.empty_path", "same_as_fstat", memcmp(buf, buf2, 144) == 0);
  }
  probe_fstat("fstat.pipe", p[0]);
  probe_fstat("fstat.null", null);
  probe_fstat("fstat.dir", dir);
  CASE("fstat.closed", "K14", syscall(SYS_fstat, fc, b));

  /* K15: getpid, gettid and getppid never fail; getpid is constant; on the main thread, gettid
     is the process id. */
  {
    long a = syscall(SYS_getpid), c = syscall(SYS_getpid), q = syscall(SYS_getppid);
    long t = syscall(SYS_gettid), u = syscall(SYS_gettid);
    OBS("getpid", "positive", a > 0);
    OBS("getpid", "constant", a == c && a == getpid());
    OBS("gettid", "main_is_pid", t == a && u == a && t == gettid());
    OBS("getppid", "matches", q == getppid());
  }

  unlink("f.tmp");
  return 0;
}

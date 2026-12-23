/* The C library's syscall() with the arguments C passes: an int descriptor, a pointer to a stack
 * buffer, a size_t length; getpid by number; an int descriptor of -1, which no call opened.
 * sys_libc.ll is Clang's -O0 IR of this file (gen.sh). Exit status 0 when every call answers as
 * Linux does; the output is the buffer. */
#include <errno.h>
#include <stddef.h>
#include <sys/syscall.h>
#include <unistd.h>

int main(void) {
  char buf[6] = {'h', 'e', 'l', 'l', 'o', '\n'};
  size_t n = sizeof buf;
  if (syscall(SYS_write, 1, buf, n) != 6)
    return 1;
  if (syscall(SYS_getpid) <= 0)
    return 2;
  if (syscall(SYS_close, -1) != -1 || errno != EBADF)
    return 3;
  return 0;
}

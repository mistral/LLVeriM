/* Echo standard input in reads of at most 5 bytes, read the monotonic clock before and after,
 * and print the byte count through stdio, whose write is the C library's own call. */
#include <stdio.h>
#include <time.h>
#include <unistd.h>

int main(void) {
  char buf[5];
  struct timespec a, b;
  long total = 0;
  if (clock_gettime(CLOCK_MONOTONIC, &a) != 0) return 3;
  for (;;) {
    ssize_t n = read(0, buf, sizeof buf);
    if (n < 0) return 2;
    if (n == 0) break;
    total += n;
    if (write(1, buf, (size_t)n) != n) return 2;
  }
  if (clock_gettime(CLOCK_MONOTONIC, &b) != 0) return 3;
  printf("%ld bytes\n", total);
  return b.tv_sec > a.tv_sec || (b.tv_sec == a.tv_sec && b.tv_nsec >= a.tv_nsec) ? 0 : 1;
}

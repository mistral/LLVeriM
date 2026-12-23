#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
int main(void) {
  struct timespec *p = malloc(8);
  int r = clock_gettime(CLOCK_MONOTONIC, p);
  return r != 0;
}

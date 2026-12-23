#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
int main(void) {
  struct timespec *p = malloc(sizeof *p);
  free(p);
  return clock_gettime(CLOCK_MONOTONIC, p) != 0;
}

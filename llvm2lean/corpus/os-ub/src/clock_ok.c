#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
int main(void) {
  struct timespec ts;
  return clock_gettime(CLOCK_MONOTONIC, &ts) != 0;
}

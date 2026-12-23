#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  long r = write(5, "x", 1);
  return r == -1 && errno == EBADF ? 7 : 1;
}

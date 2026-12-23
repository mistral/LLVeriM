#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  close(1);
  long r = write(1, "x\n", 2);
  return r == -1 && errno == EBADF ? 7 : 1;
}

#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) {
  char buf[16];
  long r = read(0, buf, sizeof buf);
  if (r < 0) return 1;
  write(1, buf, r);
  return 0;
}

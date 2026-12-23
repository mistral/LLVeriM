#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>
int main(void) {
  struct stat *p = malloc(100);
  int r = fstat(1, p);
  return r != 0;
}

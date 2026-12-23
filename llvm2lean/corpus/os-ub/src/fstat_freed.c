#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>
int main(void) {
  struct stat *p = malloc(sizeof *p);
  free(p);
  return fstat(1, p) != 0;
}

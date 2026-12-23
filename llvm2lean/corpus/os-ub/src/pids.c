#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
int main(void) { return getpid() > 0 && getppid() >= 0 ? 0 : 1; }

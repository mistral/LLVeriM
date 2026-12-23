#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/random.h>
int main(void) { return getrandom(NULL, 4, 0) < 0 ? 0 : 1; }

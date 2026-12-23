#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
int main(void) { return clock_gettime(CLOCK_MONOTONIC, NULL) != 0; }

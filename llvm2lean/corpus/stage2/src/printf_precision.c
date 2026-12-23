/* Defined C, but llubi's printf parser accepts only the flags "-= #0123456789": a precision
   ('.') or '+' flag is reported as immediate UB. Expected oracle gap. */
#include "rt.h"
int main(void) { printf("[%.2f] [%+d] [%.3s]\n", 3.14159, 5, "abcdef"); return 0; }

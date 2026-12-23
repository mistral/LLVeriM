/* n / d, or n when d is zero. */
__attribute__((noinline)) unsigned safe_div(unsigned n, unsigned d) {
  return n / (d == 0 ? 1 : d);
}

int main(void) { return safe_div(7, 2) + safe_div(7, 0); }

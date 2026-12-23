/* n / d, without the guard. */
__attribute__((noinline)) unsigned unsafe_div(unsigned n, unsigned d) { return n / d; }

int main(void) { return unsafe_div(7, 2) + unsafe_div(7, 0); }

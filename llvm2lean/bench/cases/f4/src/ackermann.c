/* F4 ackermann: the Ackermann-Peter function, terminating by the lexicographic order on (m, n).
   ack is noinline and external, so main's calls survive at -O2. */
__attribute__((noinline)) unsigned ack(unsigned m, unsigned n) {
  if (m == 0)
    return n + 1;
  if (n == 0)
    return ack(m - 1, 1);
  return ack(m - 1, ack(m, n - 1));
}

int main(void) {
  return (int)(ack(2u, 3u) + ack(3u, 3u)); /* 9 + 61 = 70 */
}

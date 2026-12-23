/* F4 mutant of ackermann: the outer recursive call keeps m instead of m - 1, so ack(1, 1)
   recurses without bound (ack(1,1) -> ack(1, ack(1,0)) = ack(1,2) -> ack(1, ack(1,1)) -> ...). */
__attribute__((noinline)) unsigned ack(unsigned m, unsigned n) {
  if (m == 0)
    return n + 1;
  if (n == 0)
    return ack(m - 1, 1);
  return ack(m, ack(m, n - 1));
}

int main(void) {
  return (int)ack(1u, 1u);
}

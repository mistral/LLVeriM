/* VARIANT fma_contract_fast of fma_contract.c: the same program under other flags (card fma_contract_fast). Run.py writes one IR per source and level, so each flag set needs its own source file. */
/* F6 `fma_contract`: a * b + c in one expression, which -ffp-contract=on (Clang's default for C)
   turns into llvm.fmuladd. With a = 1 + 2^-30, b = 1 - 2^-30, c = -1 the exact product is
   1 - 2^-60: rounded first it is 1.0 and the sum 0; fused the sum is -2^-60. */
int printf(const char *, ...);

__attribute__((noinline)) double muladd(double a, double b, double c) { return a * b + c; }

int main(void) {
  double a = 1.0 + 0x1p-30, b = 1.0 - 0x1p-30;
  double r = muladd(a, b, -1.0);
  printf("%g\n", r);
  return r == 0.0; /* 1 unfused, 0 fused */
}

; `fdiv contract` by a power of two becomes a product, which a `contract` addition then fuses.
; InstCombine rewrites `fdiv x, C` to `fmul x, 1/C`, with the division's own flags, when 1/C is
; exact and normal (`foldFDivConstantDivisor`, `InstCombineMulDivRem.cpp:1995-2011`, 23.1.6):
; `@viadiv`'s `fdiv contract double %a, 2.0` becomes `fmul contract double %a, 5.000000e-01`, the
; addition's operand (`c125-contract-fdiv.instcombine.ll`, `.O2.ll`), and the back end fuses the two
; into one multiply-add (`c125-contract-fdiv.codegen.s`: `vfmadd` in `@viadiv`). `@keep` divides by
; 3.0, whose inverse is not exact: the division stays. `@plain` divides without `contract`: the
; product is rewritten, but carries no `contract`, so nothing fuses with it. The values of `main`
; are exact, so llubi exits 14 on the input and every output.
; CLANG: no
; CODEGEN: -O2 -mfma
; LangRef c46feed:4540-4542 (`contract` allows fusing a multiply and an addition). Ours: the
; `fdiv contract` by a literal with an exact normal inverse is a product, so the `contract` addition
; is `unsupported` (`Elab.contractCrosses`, `Elab.products`), as with an `fmul contract` (c107).
; PASSES: instcombine
target triple = "x86_64-unknown-linux-gnu"

define double @viadiv(double %a, double %c) {
  %q = fdiv contract double %a, 2.0
  %r = fadd contract double %q, %c
  ret double %r
}

define double @keep(double %a, double %c) {
  %q = fdiv contract double %a, 3.0
  %r = fadd contract double %q, %c
  ret double %r
}

define double @plain(double %a, double %c) {
  %q = fdiv double %a, 2.0
  %r = fadd contract double %q, %c
  ret double %r
}

define i32 @main() {
  %x = call double @viadiv(double 8.0, double 1.0)
  %y = call double @keep(double 9.0, double 1.0)
  %z = call double @plain(double 8.0, double 1.0)
  %s = fadd double %x, %y
  %t = fadd double %s, %z
  %r = fptosi double %t to i32
  ret i32 %r
}

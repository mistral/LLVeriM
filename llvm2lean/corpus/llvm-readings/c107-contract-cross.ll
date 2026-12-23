; A product reaches a `contract` addition through memory or a call: `@viaslot` stores it to an
; `alloca` and loads it back, `@viamem` through a pointer parameter, `@viacall` gets it from an
; internal callee. SROA makes it the addition's operand in `@viaslot`
; (`c107-contract-cross.sroa.ll`), GVN in `@viaslot` and `@viamem` (`.gvn.ll`), the inliner in
; `@viacall` (`.inline.ll`), `-O2` in all three; the back end then fuses it into one multiply-add
; (`c107-contract-cross.codegen.s`: `vfmadd213sd` in `@viaslot` and `@viacall`; `@viamem` keeps
; `vmulsd` and `vaddsd`, its product also stored). The products of `main` are exact, so llubi
; exits 21 on the input and every output.
; CLANG: no
; CODEGEN: -O2 -mfma
; LangRef c46feed:4540-4542 (`contract` allows fusing a multiply and an addition). Ours: each
; `contract` addition is `unsupported` (`Elab.contractCrosses`, `Elab.opaqueLeaf`), so the run of
; `main` at `@viaslot`'s.
; PASSES: sroa gvn inline
target triple = "x86_64-unknown-linux-gnu"

define double @viaslot(double %a, double %b, double %c) {
  %p = alloca double
  %m = fmul contract double %a, %b
  store double %m, ptr %p
  %l = load double, ptr %p
  %r = fadd contract double %l, %c
  ret double %r
}

define double @viamem(ptr %p, double %a, double %b, double %c) {
  %m = fmul contract double %a, %b
  store double %m, ptr %p
  %l = load double, ptr %p
  %r = fadd contract double %l, %c
  ret double %r
}

define internal double @g(double %a, double %b) {
  %m = fmul contract double %a, %b
  ret double %m
}

define double @viacall(double %a, double %b, double %c) {
  %l = call double @g(double %a, double %b)
  %r = fadd contract double %l, %c
  ret double %r
}

define i32 @main() {
  %p = alloca double
  %x = call double @viaslot(double 2.0, double 3.0, double 1.0)
  %y = call double @viamem(ptr %p, double 2.0, double 3.0, double 1.0)
  %z = call double @viacall(double 2.0, double 3.0, double 1.0)
  %s = fadd double %x, %y
  %t = fadd double %s, %z
  %r = fptosi double %t to i32
  ret i32 %r
}

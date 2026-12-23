; `captures(none)` callees that read their pointer's address where an alignment or non-null fact
; fixes the answer: the low bits under `llvm.assume`'s `align` bundle (`@low`) and under the
; parameter's `align` attribute (`@lowp`), a comparison with null under the `nonnull` bundle
; (`@nz`). InstCombine reads the facts (known bits, non-null) and folds each read to a constant
; (`c69-capnone-align-facts.instcombine.ll`); at `-O2` FunctionAttrs keeps `captures(none)` on
; all three. LLVM counts an `assume` bundle as no capture and reads the address through it.
; CLANG: no
; LangRef c46feed:3956-3957: the address is captured if the observable behaviour depends on it;
; here every run that is not UB returns the same value. Ours (0.2.0): `unsupported` (`ptrtoaddr`
; and the null comparison read an address `captures(none)` keeps private); the reading this case
; supports: defined, exit 40. Ours (0.3.0): still `unsupported`, at `@low`'s `ptrtoaddr`
; (`StG.ptrAddrRefused`, R30); the facts themselves are no capture (R33).
; PASSES: instcombine
declare void @llvm.assume(i1)
define i64 @low(ptr captures(none) %p) noinline {
  call void @llvm.assume(i1 true) ["align"(ptr %p, i64 16)]
  %i = ptrtoaddr ptr %p to i64
  %lo = and i64 %i, 15
  ret i64 %lo
}
define i64 @lowp(ptr align 16 captures(none) %p) noinline {
  %i = ptrtoaddr ptr %p to i64
  %lo = and i64 %i, 15
  ret i64 %lo
}
define i32 @nz(ptr captures(none) %p) noinline {
  call void @llvm.assume(i1 true) ["nonnull"(ptr %p)]
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}
define i32 @main() {
  %a = alloca i32, align 16
  %l = call i64 @low(ptr %a)
  %lp = call i64 @lowp(ptr %a)
  %n = call i32 @nz(ptr %a)
  %l32 = trunc i64 %l to i32
  %lp32 = trunc i64 %lp to i32
  %s = add i32 %l32, %lp32
  %n2 = shl i32 %n, 4
  %t = add i32 %s, %n2
  %r = add i32 %t, 40
  ret i32 %r
}

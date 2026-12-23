; llvm.minnum of +0.0 and -0.0 without nsz: -0.0, LangRef's order (c46feed:18001-18002), which x86-64
; follows (LLVM 23.1.6's constant folding, llubi and native code). Returns the sign bit, 1.
define i32 @main() {
  %m = call double @llvm.minnum.f64(double 0.0, double -0.0)
  %b = bitcast double %m to i64
  %s = lshr i64 %b, 63
  %r = trunc i64 %s to i32
  ret i32 %r
}
declare double @llvm.minnum.f64(double, double)

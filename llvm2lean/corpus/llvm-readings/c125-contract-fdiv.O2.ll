; ModuleID = 'c125-contract-fdiv.ll'
source_filename = "c125-contract-fdiv.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define double @viadiv(double %a, double %c) local_unnamed_addr #0 {
  %q = fmul contract double %a, 5.000000e-01
  %r = fadd contract double %q, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define double @keep(double %a, double %c) local_unnamed_addr #0 {
  %q = fdiv contract double %a, 3.000000e+00
  %r = fadd contract double %q, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define double @plain(double %a, double %c) local_unnamed_addr #0 {
  %q = fmul double %a, 5.000000e-01
  %r = fadd contract double %q, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #0 {
  ret i32 14
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }

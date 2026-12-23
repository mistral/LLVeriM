; ModuleID = 'c107-contract-cross.ll'
source_filename = "c107-contract-cross.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define double @viaslot(double %a, double %b, double %c) local_unnamed_addr #0 {
  %m = fmul contract double %a, %b
  %r = fadd contract double %m, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write)
define double @viamem(ptr nofree writeonly captures(none) initializes((0, 8)) %p, double %a, double %b, double %c) local_unnamed_addr #1 {
  %m = fmul contract double %a, %b
  store double %m, ptr %p, align 8
  %r = fadd contract double %m, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define double @viacall(double %a, double %b, double %c) local_unnamed_addr #0 {
  %m.i = fmul contract double %a, %b
  %r = fadd contract double %m.i, %c
  ret double %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #0 {
  ret i32 21
}

attributes #0 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: write) }

; ModuleID = 'c124-x7-module-malloc-dae-proto.ll'
source_filename = "c124-x7-module-malloc-dae-proto.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = local_unnamed_addr global i32 0
@len = local_unnamed_addr global i64 0
@buf = local_unnamed_addr global [8 x i8] zeroinitializer

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define internal fastcc void @malloc() unnamed_addr #0 {
  store i64 8, ptr @len, align 8
  store i32 1, ptr @flag, align 4
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #1 {
  tail call fastcc void @malloc()
  store i64 0, ptr @buf, align 1
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none) }

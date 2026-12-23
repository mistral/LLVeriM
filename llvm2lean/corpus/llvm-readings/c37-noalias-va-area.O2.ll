; ModuleID = 'c37-noalias-va-area.ll'
source_filename = "c37-noalias-va-area.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #0

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none)
define noalias ptr @f() local_unnamed_addr #1 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn
define noundef i32 @g(i32 %n, ...) local_unnamed_addr #2 {
  %ap = alloca [24 x i8], align 8
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %sp = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %q = load ptr, ptr %sp, align 8
  store ptr %q, ptr @gp, align 8
  store i32 1, ptr %q, align 4
  call void @llvm.va_end.p0(ptr nonnull %ap)
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn
define noundef i32 @main() local_unnamed_addr #3 {
  %r = tail call i32 (i32, ...) @g(i32 poison, i32 5)
  ret i32 %r
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind willreturn }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn }

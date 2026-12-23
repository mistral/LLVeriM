; ModuleID = 'c42-tail-va-area.ll'
source_filename = "c42-tail-va-area.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @g() local_unnamed_addr #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn
define i32 @f(i32 %n, ...) local_unnamed_addr #1 {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr nonnull %ap)
  %rsp = getelementptr inbounds nuw i8, ptr %ap, i64 16
  %rs = load ptr, ptr %rsp, align 16
  store i32 42, ptr %rs, align 4
  store ptr %rs, ptr @gp, align 8
  %r = tail call i32 @g()
  store i32 0, ptr %rs, align 4
  call void @llvm.va_end.p0(ptr nonnull %ap)
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn
define i32 @main() local_unnamed_addr #2 {
  %r = tail call i32 (i32, ...) @f(i32 poison, i32 1)
  ret i32 %r
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #3

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #3

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn }
attributes #3 = { mustprogress nocallback nofree nosync nounwind willreturn }

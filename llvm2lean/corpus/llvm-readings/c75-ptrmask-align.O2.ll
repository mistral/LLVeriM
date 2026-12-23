; ModuleID = 'c75-ptrmask-align.ll'
source_filename = "c75-ptrmask-align.ll"

@keep = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none)
declare ptr @llvm.ptrmask.p0.i64(ptr, i64) #0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @sink(ptr %x) local_unnamed_addr #1 {
  store ptr %x, ptr @keep, align 8
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %a = alloca [64 x i8], align 4
  %p = getelementptr inbounds nuw i8, ptr %a, i64 20
  %q = call align 16 ptr @llvm.ptrmask.p0.i64(ptr nonnull %p, i64 -16)
  call void @sink(ptr nonnull %a)
  store i32 7, ptr %q, align 16
  call void @sink(ptr nonnull %a)
  %v = load i32, ptr %q, align 16
  ret i32 %v
}

attributes #0 = { mustprogress nocallback nocreateundeforpoison nofree nosync nounwind speculatable willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }

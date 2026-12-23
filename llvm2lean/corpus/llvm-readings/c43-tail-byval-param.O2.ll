; ModuleID = 'c43-tail-byval-param.ll'
source_filename = "c43-tail-byval-param.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @g() local_unnamed_addr #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @f(ptr byval(i32) align 4 %x) local_unnamed_addr #1 {
  store ptr %x, ptr @gp, align 8
  store i32 42, ptr %x, align 4
  %r = tail call i32 @g()
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = tail call i32 @f(ptr nonnull byval(i32) align 4 %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }

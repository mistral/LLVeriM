; ModuleID = 'c46-tail-dyn-alloca.ll'
source_filename = "c46-tail-dyn-alloca.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @g() local_unnamed_addr #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: read, inaccessiblemem: none, target_mem: none)
define i32 @f(i32 %n) local_unnamed_addr #1 {
  %1 = zext i32 %n to i64
  %a = alloca i32, i64 %1, align 4
  store ptr %a, ptr @gp, align 8
  %r = tail call i32 @g()
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %r = tail call i32 @f(i32 2)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }

; ModuleID = 'c41-tail-byval-call.ll'
source_filename = "c41-tail-byval-call.ll"

@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @g(ptr nofree readnone byval(i32) align 4 captures(none) %x) local_unnamed_addr #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: read, inaccessiblemem: none, target_mem: none)
define i32 @f() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @g(ptr nonnull byval(i32) align 4 %b)
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %r = tail call i32 @f()
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(readwrite, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }

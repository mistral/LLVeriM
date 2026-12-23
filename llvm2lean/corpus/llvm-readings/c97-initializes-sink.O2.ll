; ModuleID = 'c97-initializes-sink.ll'
source_filename = "c97-initializes-sink.ll"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define void @f(ptr nofree readnone captures(none) initializes((0, 4)) %p) local_unnamed_addr #0 {
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read)
define i32 @g(ptr nofree readonly captures(none) %p, i1 %c) local_unnamed_addr #1 {
entry:
  %v = load i32, ptr %p, align 4
  %v. = select i1 %c, i32 %v, i32 0
  ret i32 %v.
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %r = call i32 @g(ptr nonnull %a, i1 true)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }

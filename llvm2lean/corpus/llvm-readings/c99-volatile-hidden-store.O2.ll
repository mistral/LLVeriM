; ModuleID = 'c99-volatile-hidden-store.ll'
source_filename = "c99-volatile-hidden-store.ll"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @g(ptr nofree captures(address) %p) local_unnamed_addr #0 {
  store volatile i32 2, ptr %p, align 4
  ret void
}

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define void @gb(ptr nofree captures(address) %p, ptr nofree readnone byval(i32) captures(none) %b) local_unnamed_addr #0 {
  store volatile i32 2, ptr %p, align 4
  ret void
}

; Function Attrs: nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite)
define noundef i32 @plain() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  tail call void @g(ptr nonnull %a)
  ret i32 1
}

; Function Attrs: nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite)
define i32 @byval() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  tail call void @gb(ptr nonnull %a, ptr nonnull byval(i32) %b)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #2 {
  ret i32 0
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #1 = { nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }

; ModuleID = 'c71-tail-volatile.ll'
source_filename = "c71-tail-volatile.ll"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite)
define i32 @g(ptr nofree captures(address) %p) local_unnamed_addr #0 {
  %v = load volatile i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite)
define i32 @main() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr nonnull %a)
  ret i32 %r
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: readwrite, inaccessiblemem: readwrite) }
attributes #1 = { nofree norecurse nosync nounwind memory(inaccessiblemem: readwrite) }

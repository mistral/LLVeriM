; ModuleID = 'c93-capnone-copy-ext.ll'
source_filename = "c93-capnone-copy-ext.ll"

@G = local_unnamed_addr global ptr null

declare void @ext() local_unnamed_addr

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @f(ptr captures(none) %p) local_unnamed_addr #0 {
  store ptr %p, ptr @G, align 8
  ret void
}

define noundef i32 @main() local_unnamed_addr {
  %a = alloca i32, align 4
  call void @f(ptr nonnull %a)
  tail call void @ext()
  ret i32 1
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }

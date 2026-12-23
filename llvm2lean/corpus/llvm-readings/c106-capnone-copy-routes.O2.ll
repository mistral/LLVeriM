; ModuleID = 'c106-capnone-copy-routes.ll'
source_filename = "c106-capnone-copy-routes.ll"

@observed = local_unnamed_addr global ptr null
@g_rmw = local_unnamed_addr global i64 0
@g_cx = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define ptr @id(ptr nofree readnone returned captures(none) %p) local_unnamed_addr #0 {
  ret ptr %p
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none)
define void @st(ptr captures(none) %p) local_unnamed_addr #1 {
  store ptr %p, ptr @observed, align 8
  ret void
}

; Function Attrs: mustprogress noinline norecurse nounwind willreturn
define void @leak_rmw(ptr captures(none) %p) local_unnamed_addr #2 {
  %t = alloca ptr, align 8
  store ptr %p, ptr %t, align 8
  %i = atomicrmw or ptr %t, i64 0 seq_cst, align 8
  store i64 %i, ptr @g_rmw, align 8
  ret void
}

; Function Attrs: mustprogress noinline norecurse nounwind willreturn
define void @leak_cx(ptr captures(none) %p) local_unnamed_addr #2 {
  %t = alloca ptr, align 8
  store ptr %p, ptr %t, align 8
  %pr = cmpxchg ptr %t, i64 0, i64 0 seq_cst seq_cst, align 8
  %i = extractvalue { i64, i1 } %pr, 0
  store i64 %i, ptr @g_cx, align 8
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef range(i32 0, 2) i32 @ret_copy() local_unnamed_addr #3 {
  ret i32 0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none)
define noundef range(i32 0, 2) i32 @glob_copy() local_unnamed_addr #4 {
  %a = alloca i32, align 4
  call void @st(ptr nonnull %a)
  ret i32 0
}

; Function Attrs: mustprogress norecurse nounwind willreturn
define noundef range(i32 0, 2) i32 @rmw_copy() local_unnamed_addr #5 {
  %a = alloca i32, align 4
  call void @leak_rmw(ptr nonnull %a)
  ret i32 0
}

; Function Attrs: mustprogress norecurse nounwind willreturn
define noundef range(i32 0, 2) i32 @cmpxchg_copy() local_unnamed_addr #5 {
  %a = alloca i32, align 4
  call void @leak_cx(ptr nonnull %a)
  ret i32 0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #3 {
  ret i32 0
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: none, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress noinline norecurse nounwind willreturn }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
attributes #4 = { mustprogress nofree norecurse nosync nounwind willreturn memory(write, inaccessiblemem: none, target_mem: none) }
attributes #5 = { mustprogress norecurse nounwind willreturn }

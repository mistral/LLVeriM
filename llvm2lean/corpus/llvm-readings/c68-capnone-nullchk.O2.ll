; ModuleID = 'c68-capnone-nullchk.ll'
source_filename = "c68-capnone-nullchk.ll"

@g = local_unnamed_addr global i64 0
@h = local_unnamed_addr global i32 0
@gp = local_unnamed_addr global ptr null

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none)
define void @publish(ptr nofree readonly captures(address) %p) local_unnamed_addr #0 {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g, align 8
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @h, align 4
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none)
define range(i32 0, 2) i32 @isnull(ptr nofree readnone captures(none) %p) local_unnamed_addr #1 {
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  %src = alloca [3 x i32], align 4
  %n0 = call i32 @isnull(ptr nonnull %a)
  store i32 10, ptr %src, align 4
  %.fca.1.gep = getelementptr inbounds nuw i8, ptr %src, i64 4
  store i32 20, ptr %.fca.1.gep, align 4
  %.fca.2.gep = getelementptr inbounds nuw i8, ptr %src, i64 8
  store i32 30, ptr %.fca.2.gep, align 4
  call void @publish(ptr nonnull %src)
  %n1 = call i32 @isnull(ptr nonnull %src)
  %v = load i32, ptr @h, align 4
  %b2 = shl nuw nsw i32 %n1, 2
  %t1 = or disjoint i32 %n0, 30
  %t2 = add nuw nsw i32 %t1, %b2
  %r = add i32 %t2, %v
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, argmem: write, inaccessiblemem: none, target_mem: none) }

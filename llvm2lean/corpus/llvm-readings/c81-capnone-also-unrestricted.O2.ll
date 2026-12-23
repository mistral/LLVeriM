; ModuleID = 'c81-capnone-also-unrestricted.ll'
source_filename = "c81-capnone-also-unrestricted.ll"

@g = local_unnamed_addr global i64 0
@h = local_unnamed_addr global i32 0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none)
define void @publish(ptr nofree readonly captures(address) %p) local_unnamed_addr #0 {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g, align 8
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @h, align 4
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @probe(ptr nofree readonly captures(none) %p, ptr nofree readnone captures(none) %p2) local_unnamed_addr #1 {
  %i = load i64, ptr @g, align 8
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  %v = load i32, ptr %p, align 4
  %s = add i32 %v, %r
  ret i32 %s
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #2 {
  %src = alloca [3 x i32], align 4
  store i32 10, ptr %src, align 4
  %.fca.1.gep = getelementptr inbounds nuw i8, ptr %src, i64 4
  store i32 20, ptr %.fca.1.gep, align 4
  %.fca.2.gep = getelementptr inbounds nuw i8, ptr %src, i64 8
  store i32 30, ptr %.fca.2.gep, align 4
  call void @publish(ptr nonnull %src)
  %r = call i32 @probe(ptr nonnull %src, ptr nonnull poison)
  %v = load i32, ptr @h, align 4
  %s = sub i32 %r, %v
  ret i32 %s
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }

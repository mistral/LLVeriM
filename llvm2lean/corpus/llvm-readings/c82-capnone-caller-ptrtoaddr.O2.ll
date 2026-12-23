; ModuleID = 'c82-capnone-caller-ptrtoaddr.ll'
source_filename = "c82-capnone-caller-ptrtoaddr.ll"

@g = local_unnamed_addr global i64 0
@h = local_unnamed_addr global i32 0
@g2 = local_unnamed_addr global i64 0

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none)
define void @publish(ptr nofree readonly captures(address) %p) local_unnamed_addr #1 {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g, align 8
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @h, align 4
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none)
define i32 @probe(ptr nofree readonly captures(none) %p) local_unnamed_addr #2 {
  %i = load i64, ptr @g, align 8
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  %v = load i32, ptr %p, align 4
  %s = add i32 %v, %r
  ret i32 %s
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none)
define i32 @main() local_unnamed_addr #3 {
  %src = alloca [3 x i32], align 4
  %dst = alloca [3 x i32], align 4
  store i32 10, ptr %src, align 4
  %.fca.1.gep = getelementptr inbounds nuw i8, ptr %src, i64 4
  store i32 20, ptr %.fca.1.gep, align 4
  %.fca.2.gep = getelementptr inbounds nuw i8, ptr %src, i64 8
  store i32 30, ptr %.fca.2.gep, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(12) %dst, ptr noundef nonnull align 4 dereferenceable(12) %src, i64 12, i1 false)
  call void @publish(ptr nonnull %dst)
  %sa = ptrtoaddr ptr %src to i64
  store i64 %sa, ptr @g2, align 8
  %r = call i32 @probe(ptr nonnull %src)
  %v = load i32, ptr @h, align 4
  %s = sub i32 %r, %v
  ret i32 %s
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #2 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(read, inaccessiblemem: none, target_mem: none) }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(readwrite, inaccessiblemem: none, target_mem: none) }

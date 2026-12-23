; ModuleID = 'c68-capnone-nullchk.ll'
source_filename = "c68-capnone-nullchk.ll"

@g = global i64 0
@h = global i32 0
@gp = global ptr null

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

; Function Attrs: noinline memory(readwrite, argmem: read)
define void @publish(ptr captures(address) %p) #1 {
  %i = ptrtoaddr ptr %p to i64
  store i64 %i, ptr @g, align 4
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @h, align 4
  ret void
}

; Function Attrs: noinline memory(none)
define i32 @isnull(ptr captures(none) %p) #2 {
  %c = icmp eq ptr %p, null
  %r = zext i1 %c to i32
  ret i32 %r
}

define i32 @main() {
  %a = alloca i32, align 4
  %src = alloca [3 x i32], align 4
  %dst = alloca [3 x i32], align 4
  %n0 = call i32 @isnull(ptr nonnull %a)
  store i32 10, ptr %src, align 4
  %src.repack1 = getelementptr inbounds nuw i8, ptr %src, i64 4
  store i32 20, ptr %src.repack1, align 4
  %src.repack2 = getelementptr inbounds nuw i8, ptr %src, i64 8
  store i32 30, ptr %src.repack2, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 4 dereferenceable(12) %dst, ptr noundef nonnull align 4 dereferenceable(12) %src, i64 12, i1 false)
  call void @publish(ptr nonnull %dst)
  %n1 = call i32 @isnull(ptr nonnull %src)
  %v = load i32, ptr @h, align 4
  %b2 = shl i32 %n1, 2
  %t1 = or i32 %n0, %b2
  %t2 = add i32 %t1, %v
  %r = add i32 %t2, 30
  ret i32 %r
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { noinline memory(readwrite, argmem: read) }
attributes #2 = { noinline memory(none) }

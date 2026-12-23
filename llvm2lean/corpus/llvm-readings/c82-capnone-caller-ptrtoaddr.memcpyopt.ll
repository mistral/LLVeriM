; ModuleID = 'c82-capnone-caller-ptrtoaddr.ll'
source_filename = "c82-capnone-caller-ptrtoaddr.ll"

@g = global i64 0
@h = global i32 0
@g2 = global i64 0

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

; Function Attrs: noinline memory(readwrite, argmem: read)
define i32 @probe(ptr captures(none) %p) #1 {
  %i = load i64, ptr @g, align 4
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %p, %q
  %r = zext i1 %c to i32
  %v = load i32, ptr %p, align 4
  %s = add i32 %r, %v
  ret i32 %s
}

define i32 @main() {
  %src = alloca [3 x i32], align 4
  %dst = alloca [3 x i32], align 4
  store [3 x i32] [i32 10, i32 20, i32 30], ptr %src, align 4
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %dst, ptr align 4 %src, i64 12, i1 false)
  call void @publish(ptr %dst)
  %sa = ptrtoaddr ptr %src to i64
  store i64 %sa, ptr @g2, align 4
  %r = call i32 @probe(ptr %src)
  %v = load i32, ptr @h, align 4
  %s = sub i32 %r, %v
  ret i32 %s
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { noinline memory(readwrite, argmem: read) }

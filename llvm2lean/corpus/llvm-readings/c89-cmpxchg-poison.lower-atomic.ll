; ModuleID = 'c89-cmpxchg-poison.ll'
source_filename = "c89-cmpxchg-poison.ll"

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #0

; Function Attrs: noinline
define i32 @dead() #1 {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %1 = load i32, ptr %a, align 4
  %2 = icmp eq i32 %1, 6
  %3 = select i1 %2, i32 9, i32 %1
  store i32 %3, ptr %a, align 4
  %4 = insertvalue { i32, i1 } poison, i32 %1, 0
  %5 = insertvalue { i32, i1 } %4, i1 %2, 1
  %v = extractvalue { i32, i1 } %5, 0
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %1 = load i32, ptr %a, align 4
  %2 = icmp eq i32 %1, poison
  %3 = select i1 %2, i32 9, i32 %1
  store i32 %3, ptr %a, align 4
  %4 = insertvalue { i32, i1 } poison, i32 %1, 0
  %5 = insertvalue { i32, i1 } %4, i1 %2, 1
  %ok = extractvalue { i32, i1 } %5, 1
  %okz = zext i1 %ok to i32
  %m = load i32, ptr %a, align 4
  %is9 = icmp eq i32 %m, 9
  %is9z = zext i1 %is9 to i32
  %two = shl i32 %is9z, 1
  %s = add i32 %okz, %two
  %d = call i32 @dead()
  %d0 = and i32 %d, 0
  %t = add i32 %s, %d0
  ret i32 %t
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { noinline }

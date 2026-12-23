; ModuleID = 'c72-tail-thread.ll'
source_filename = "c72-tail-thread.ll"

@out = global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr)

declare i32 @pthread_join(i64, ptr)

; Function Attrs: noinline
define ptr @reader(ptr %p) #0 {
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @out, align 4
  ret ptr null
}

; Function Attrs: noinline
define i32 @g(ptr %p) #0 {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @reader, ptr %p)
  %id = load i64, ptr %t, align 4
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out, align 4
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}

attributes #0 = { noinline }

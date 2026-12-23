; ModuleID = 'c98-tail-decl-thread.ll'
source_filename = "c98-tail-decl-thread.ll"

@tid = global i64 0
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
define i32 @f() #0 {
  %a = alloca i32, align 4
  %c = tail call i32 @pthread_create(ptr @tid, ptr null, ptr @reader, ptr %a)
  %id = load i64, ptr @tid, align 4
  %j = tail call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out, align 4
  ret i32 %v
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

attributes #0 = { noinline }

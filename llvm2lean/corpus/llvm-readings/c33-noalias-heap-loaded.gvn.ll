; ModuleID = 'c33-noalias-heap-loaded.ll'
source_filename = "c33-noalias-heap-loaded.ll"

@gp = global ptr null

declare ptr @malloc(i64)

; Function Attrs: noinline
define noalias ptr @f() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: noinline
define void @init() #0 {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp, align 8
  ret void
}

define i32 @main() {
  call void @init()
  %q = load ptr, ptr @gp, align 8
  %p = call ptr @f()
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

attributes #0 = { noinline }

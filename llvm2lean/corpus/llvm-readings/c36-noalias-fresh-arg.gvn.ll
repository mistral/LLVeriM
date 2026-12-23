; ModuleID = 'c36-noalias-fresh-arg.ll'
source_filename = "c36-noalias-fresh-arg.ll"

declare ptr @malloc(i64)

; Function Attrs: noinline
define noalias ptr @f(ptr %out) #0 {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr %out, align 8
  ret ptr %m
}

define i32 @main() {
  %slot = alloca ptr, align 8
  %p = call ptr @f(ptr %slot)
  %q = load ptr, ptr %slot, align 8
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

attributes #0 = { noinline }

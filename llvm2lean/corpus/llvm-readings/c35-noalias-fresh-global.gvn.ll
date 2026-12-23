; ModuleID = 'c35-noalias-fresh-global.ll'
source_filename = "c35-noalias-fresh-global.ll"

@gp = global ptr null

declare ptr @malloc(i64)

; Function Attrs: noinline
define noalias ptr @f() #0 {
  %m = call ptr @malloc(i64 4)
  store ptr %m, ptr @gp, align 8
  ret ptr %m
}

define i32 @main() {
  %p = call ptr @f()
  %q = load ptr, ptr @gp, align 8
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

attributes #0 = { noinline }

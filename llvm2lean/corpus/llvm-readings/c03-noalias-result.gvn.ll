; ModuleID = 'c03-noalias-result.ll'
source_filename = "c03-noalias-result.ll"

@g = global i32 0

; Function Attrs: noinline
define noalias ptr @f() #0 {
  ret ptr @g
}

define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr @g, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

attributes #0 = { noinline }

; ModuleID = 'c01-tail-hide.ll'
source_filename = "c01-tail-hide.ll"

; Function Attrs: noinline
define i32 @g(ptr %p) #0 {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}

attributes #0 = { noinline }

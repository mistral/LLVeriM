; ModuleID = 'c71-tail-volatile.ll'
source_filename = "c71-tail-volatile.ll"

; Function Attrs: noinline
define i32 @g(ptr %p) #0 {
  %v = load volatile i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}

attributes #0 = { noinline }

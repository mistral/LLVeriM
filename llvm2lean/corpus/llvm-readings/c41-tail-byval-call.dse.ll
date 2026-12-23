; ModuleID = 'c41-tail-byval-call.ll'
source_filename = "c41-tail-byval-call.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @g(ptr byval(i32) align 4 %x) #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f() #0 {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 7, ptr %b, align 4
  store ptr %a, ptr @gp, align 8
  store i32 42, ptr %a, align 4
  %r = tail call i32 @g(ptr byval(i32) align 4 %b)
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}

attributes #0 = { noinline }

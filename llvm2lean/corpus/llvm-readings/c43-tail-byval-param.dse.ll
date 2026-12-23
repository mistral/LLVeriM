; ModuleID = 'c43-tail-byval-param.ll'
source_filename = "c43-tail-byval-param.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @g() #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f(ptr byval(i32) align 4 %x) #0 {
  store ptr %x, ptr @gp, align 8
  store i32 42, ptr %x, align 4
  %r = tail call i32 @g()
  ret i32 %r
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}

attributes #0 = { noinline }

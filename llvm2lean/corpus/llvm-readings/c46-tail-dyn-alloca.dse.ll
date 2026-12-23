; ModuleID = 'c46-tail-dyn-alloca.ll'
source_filename = "c46-tail-dyn-alloca.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @g() #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f(i32 %n) #0 {
  %a = alloca i32, i32 %n, align 4
  store ptr %a, ptr @gp, align 8
  %r = tail call i32 @g()
  ret i32 %r
}

define i32 @main() {
  %r = call i32 @f(i32 2)
  ret i32 %r
}

attributes #0 = { noinline }

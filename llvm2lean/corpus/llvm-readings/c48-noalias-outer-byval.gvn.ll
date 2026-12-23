; ModuleID = 'c48-noalias-outer-byval.ll'
source_filename = "c48-noalias-outer-byval.ll"

@gp = global ptr null

; Function Attrs: noinline
define noalias ptr @h() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: noinline
define i32 @mid(ptr %q) #0 {
  store ptr %q, ptr @gp, align 8
  %p = call ptr @h()
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

; Function Attrs: noinline
define i32 @f(ptr byval(i32) align 4 %x) #0 {
  %r = call i32 @mid(ptr %x)
  ret i32 %r
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}

attributes #0 = { noinline }

; ModuleID = 'c47-noalias-byval-param.ll'
source_filename = "c47-noalias-byval-param.ll"

@gp = global ptr null

; Function Attrs: noinline
define noalias ptr @h() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: noinline
define i32 @f(ptr byval(i32) align 4 %x) #0 {
  store ptr %x, ptr @gp, align 8
  %p = call ptr @h()
  store i32 1, ptr %x, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  %r = call i32 @f(ptr byval(i32) align 4 %a)
  ret i32 %r
}

attributes #0 = { noinline }

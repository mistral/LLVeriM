; ModuleID = 'c31-noalias-outer-alloca.ll'
source_filename = "c31-noalias-outer-alloca.ll"

@gp = global ptr null

; Function Attrs: noinline
define noalias ptr @f() #0 {
  %r = load ptr, ptr @gp, align 8
  ret ptr %r
}

; Function Attrs: noinline
define i32 @mid(ptr %x) #0 {
  %p = call ptr @f()
  store i32 1, ptr %x, align 4
  store i32 2, ptr %p, align 4
  ret i32 1
}

define i32 @main() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  %v = call i32 @mid(ptr %a)
  ret i32 %v
}

attributes #0 = { noinline }

; ModuleID = 'c74-align-up-gep.ll'
source_filename = "c74-align-up-gep.ll"

@keep = global ptr null

define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %i = ptrtoint ptr %p to i64
  %n = sub i64 0, %i
  %off = and i64 %n, 15
  %q = getelementptr i8, ptr %p, i64 %off
  call void @sink(ptr %a)
  store i32 7, ptr %q, align 4
  call void @sink(ptr %a)
  %v = load i32, ptr %q, align 4
  ret i32 %v
}

; Function Attrs: noinline
define void @sink(ptr %x) #0 {
  store ptr %x, ptr @keep, align 8
  ret void
}

attributes #0 = { noinline }

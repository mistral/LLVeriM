; ModuleID = 'c73-align-down-gep.ll'
source_filename = "c73-align-down-gep.ll"

@keep = global ptr null

define i32 @main() {
  %a = alloca [64 x i8], align 4
  %p = getelementptr i8, ptr %a, i64 20
  %intptr = ptrtoint ptr %p to i64
  %masked = and i64 %intptr, -16
  %diff = sub i64 %masked, %intptr
  %q = getelementptr i8, ptr %p, i64 %diff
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

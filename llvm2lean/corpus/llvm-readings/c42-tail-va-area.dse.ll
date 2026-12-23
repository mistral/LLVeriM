; ModuleID = 'c42-tail-va-area.ll'
source_filename = "c42-tail-va-area.ll"

@gp = global ptr null

; Function Attrs: noinline
define i32 @g() #0 {
  %p = load ptr, ptr @gp, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

; Function Attrs: noinline
define i32 @f(i32 %n, ...) #0 {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %rsp = getelementptr inbounds i8, ptr %ap, i64 16
  %rs = load ptr, ptr %rsp, align 8
  store i32 42, ptr %rs, align 4
  store ptr %rs, ptr @gp, align 8
  %r = tail call i32 @g()
  store i32 0, ptr %rs, align 4
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 %r
}

define i32 @main() {
  %r = call i32 (i32, ...) @f(i32 0, i32 1)
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_start.p0(ptr) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn
declare void @llvm.va_end.p0(ptr) #1

attributes #0 = { noinline }
attributes #1 = { nocallback nofree nosync nounwind willreturn }

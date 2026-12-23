; ModuleID = 'c50-zero-null-phi-store.ll'
source_filename = "c50-zero-null-phi-store.ll"

; Function Attrs: noinline
define i32 @f(i1 %c, ptr %q) #0 {
entry:
  %0 = xor i1 %c, true
  call void @llvm.assume(i1 %0)
  store [0 x i32] zeroinitializer, ptr %q, align 4
  ret i32 0
}

define i32 @main() {
  %x = alloca i32, align 4
  %r = call i32 @f(i1 true, ptr %x)
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #1

attributes #0 = { noinline }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }

; ModuleID = 'c51-zero-null-store.ll'
source_filename = "c51-zero-null-store.ll"

; Function Attrs: noinline
define i32 @f(i1 %c) #0 {
entry:
  %0 = xor i1 %c, true
  call void @llvm.assume(i1 %0)
  ret i32 0
}

define i32 @main() {
  %r = call i32 @f(i1 true)
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #1

attributes #0 = { noinline }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }

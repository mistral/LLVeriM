; ModuleID = 'c49-zero-null-phi-load.ll'
source_filename = "c49-zero-null-phi-load.ll"

; Function Attrs: noinline optnone
define void @use({} %v) #0 {
  ret void
}

; Function Attrs: noinline
define i32 @f(i1 %c, ptr %q) #1 {
entry:
  %0 = xor i1 %c, true
  call void @llvm.assume(i1 %0)
  %v = load {}, ptr %q, align 1
  call void @use({} %v)
  ret i32 0
}

define i32 @main() {
  %x = alloca i32, align 4
  %r = call i32 @f(i1 true, ptr %x)
  ret i32 %r
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #2

attributes #0 = { noinline optnone }
attributes #1 = { noinline }
attributes #2 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }

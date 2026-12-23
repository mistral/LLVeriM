; ModuleID = 'c69-capnone-align-facts.ll'
source_filename = "c69-capnone-align-facts.ll"

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write)
declare void @llvm.assume(i1 noundef) #0

; Function Attrs: noinline
define i64 @low(ptr captures(none) %p) #1 {
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 16) ]
  ret i64 0
}

; Function Attrs: noinline
define i64 @lowp(ptr align 16 captures(none) %p) #1 {
  ret i64 0
}

; Function Attrs: noinline
define i32 @nz(ptr captures(none) %p) #1 {
  call void @llvm.assume(i1 true) [ "nonnull"(ptr %p) ]
  ret i32 0
}

define i32 @main() {
  %a = alloca i32, align 16
  %l = call i64 @low(ptr nonnull %a)
  %lp = call i64 @lowp(ptr nonnull %a)
  %n = call i32 @nz(ptr nonnull %a)
  %l32 = trunc i64 %l to i32
  %lp32 = trunc i64 %lp to i32
  %s = add i32 %l32, %lp32
  %n2 = shl i32 %n, 4
  %t = add i32 %s, %n2
  %r = add i32 %t, 40
  ret i32 %r
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #1 = { noinline }

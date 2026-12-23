; ModuleID = 'c63-capnone-addr-malloc-cmp.ll'
source_filename = "c63-capnone-addr-malloc-cmp.ll"

@gp = global ptr null

; Function Attrs: allockind("alloc,uninitialized") allocsize(0)
declare noalias ptr @malloc(i64) #0

; Function Attrs: noinline
define void @leak(ptr captures(none) %p) #1 {
  %i = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %i to ptr
  store ptr %q, ptr @gp, align 8
  ret void
}

define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @leak(ptr %m)
  ret i32 0
}

attributes #0 = { allockind("alloc,uninitialized") allocsize(0) "alloc-family"="malloc" }
attributes #1 = { noinline }

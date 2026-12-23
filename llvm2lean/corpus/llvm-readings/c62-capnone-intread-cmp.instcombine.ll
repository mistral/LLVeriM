; ModuleID = 'c62-capnone-intread-cmp.ll'
source_filename = "c62-capnone-intread-cmp.ll"

@g = global i64 0

; Function Attrs: noinline
define void @leak(ptr captures(none) %p) #0 {
  %i.cast = ptrtoint ptr %p to i64
  store i64 %i.cast, ptr @g, align 4
  ret void
}

define i32 @main() {
  %a = alloca i32, align 4
  call void @leak(ptr nonnull %a)
  ret i32 0
}

attributes #0 = { noinline }

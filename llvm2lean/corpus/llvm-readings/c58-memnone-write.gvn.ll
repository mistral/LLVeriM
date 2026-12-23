; ModuleID = 'c58-memnone-write.ll'
source_filename = "c58-memnone-write.ll"

@g = global i32 0

; Function Attrs: noinline memory(none)
define void @wr() #0 {
  store i32 7, ptr @g, align 4
  ret void
}

define i32 @main() {
  store i32 5, ptr @g, align 4
  call void @wr()
  ret i32 5
}

attributes #0 = { noinline memory(none) }

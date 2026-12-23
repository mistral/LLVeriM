; ModuleID = 'c57-memnone-read.ll'
source_filename = "c57-memnone-read.ll"

@g = global i32 0

; Function Attrs: noinline memory(none)
define i32 @rd() #0 {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}

define i32 @main() {
  store i32 5, ptr @g, align 4
  %a = call i32 @rd()
  store i32 7, ptr @g, align 4
  ret i32 0
}

attributes #0 = { noinline memory(none) }

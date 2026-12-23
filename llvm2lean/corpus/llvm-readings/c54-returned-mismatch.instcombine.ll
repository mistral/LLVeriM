; ModuleID = 'c54-returned-mismatch.ll'
source_filename = "c54-returned-mismatch.ll"

; Function Attrs: noinline
define i32 @id(i32 returned %x) #0 {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() {
  %r = call i32 @id(i32 3)
  ret i32 3
}

attributes #0 = { noinline }

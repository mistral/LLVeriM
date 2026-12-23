; zeroext at the call site of an external declaration that does not have it (LangRef c46feed:
; 1323-1325): the rule holds of declarations as of definitions.
declare i32 @putchar(i32)
define i32 @main() {
  %r = call i32 @putchar(i32 zeroext 65)
  ret i32 %r
}

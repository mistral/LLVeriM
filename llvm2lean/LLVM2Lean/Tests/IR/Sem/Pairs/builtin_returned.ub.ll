; putchar declared with a `returned` parameter: putchar(321) returns (unsigned char)321 = 65, not
; its argument (Env.builtinResult; LangRef `returned`).
define i32 @main() {
  %r = call i32 @putchar(i32 321)
  ret i32 0
}
declare i32 @putchar(i32 returned)

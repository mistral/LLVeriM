; Control: the loaded label address used by `indirectbr`.
@tbl = global [2 x ptr] [ptr blockaddress(@main, %a), ptr blockaddress(@main, %b)]
@g = global i32 0
define i32 @main() {
entry:
  %q = getelementptr ptr, ptr @tbl, i64 1
  %p = load ptr, ptr %q
  indirectbr ptr %p, [label %a, label %b]
a:
  ret i32 1
b:
  ret i32 2
}

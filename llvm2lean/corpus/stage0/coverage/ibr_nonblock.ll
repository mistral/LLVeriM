; UB: indirectbr through a pointer that is not a block address (fnStep).
@x = global i32 0
define i32 @main() {
entry:
  indirectbr ptr @x, [label %a]
a:
  ret i32 0
}

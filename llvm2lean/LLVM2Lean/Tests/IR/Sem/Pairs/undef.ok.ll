; undef: the same computation on a defined operand.
define i32 @main() {
  %x = or i32 0, -1
  %c = icmp eq i32 %x, -1
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}

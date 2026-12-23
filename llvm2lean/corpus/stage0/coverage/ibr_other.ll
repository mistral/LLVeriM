; UB: indirectbr to a block of another function (fnStep).
define void @g() {
entry:
  br label %bb
bb:
  ret void
}
define i32 @main() {
entry:
  indirectbr ptr blockaddress(@g, %bb), [label %a]
a:
  ret i32 0
}

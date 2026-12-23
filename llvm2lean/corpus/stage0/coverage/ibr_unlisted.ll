; UB: indirectbr to a reachable block missing from its target list (fnStep).
define i32 @main() {
entry:
  %c = icmp eq i32 0, 1
  br i1 %c, label %b, label %go
go:
  indirectbr ptr blockaddress(@main, %b), [label %a]
a:
  ret i32 0
b:
  ret i32 1
}

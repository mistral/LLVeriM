; `ptrtoint` of an unreachable label address, its low bit inspected: UB by LangRef,
; `unsupported` here (ledger row R38; opt -O2 replaces the label by `inttoptr (i32 1 to ptr)`, an address the layout
; allows a block of size 0, and folds main to `ret i32 2`). llubi --deterministic: ret 1.
define i32 @main() {
entry:
  %i = ptrtoint ptr blockaddress(@main, %d) to i64
  %b = and i64 %i, 1
  %c = icmp eq i64 %b, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 2
d:
  ret i32 3
}

; label_gep_eq.ll after `opt -passes=instcombine` (LLVM 23.1.6): the getelementptr comparison becomes a
; comparison of the two label addresses, UB as label_dead_eq.ub.ll is (ledger row R38, step 1).

define i32 @main() {
entry:
  %c = icmp eq ptr blockaddress(@main, %d1), blockaddress(@main, %d2)
  br i1 %c, label %t, label %f

t:
  ret i32 1

f:
  ret i32 2

d1:
  ret i32 3

d2:
  ret i32 4
}

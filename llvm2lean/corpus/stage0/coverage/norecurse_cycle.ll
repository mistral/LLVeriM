; A `norecurse` function entered recursively: UB, LLVM's reading (docs: readings of LangRef,
; "norecurse cycles on the call stack"): LangRef gives the claim no consequence
; (c46feed:2521-2523), but LLVM 23.1.6's GlobalOpt makes the global a local of the function
; (llubi returns 0; after globalopt, 2).
@cell = internal global i32 0
define i32 @rec(i32 %n) noinline norecurse {
entry:
  store i32 %n, ptr @cell
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %again
again:
  %n1 = sub i32 %n, 1
  %r = call i32 @rec(i32 %n1)
  br label %done
done:
  %v = load i32, ptr @cell
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @rec(i32 2)
  ret i32 %r
}

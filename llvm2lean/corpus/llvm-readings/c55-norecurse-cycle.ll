; A `norecurse` function entered recursively: it is the only function that accesses an internal
; global, which it writes before it reads, and GlobalOpt makes the global a local of the function.
; CLANG: yes
; LangRef c46feed:2520-2523: the function "never occurs inside a cycle in the dynamic call graph";
; no consequence is stated. Ours: UB (`enterActive`).
; PASSES: globalopt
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

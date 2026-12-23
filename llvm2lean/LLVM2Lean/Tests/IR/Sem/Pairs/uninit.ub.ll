; Over-approximation (allowlist rule 1, docs: readings of LangRef, "Uninitialised memory reads as
; poison"): uninitialised memory is poison, so a branch on a load of an uninitialised alloca is UB
; (llubi reads a concrete value).
define i32 @main() {
  %a = alloca i32, align 4
  %v = load i32, ptr %a, align 4
  %c = icmp eq i32 %v, 0
  br i1 %c, label %y, label %n
y:
  ret i32 1
n:
  ret i32 2
}

; f (mustprogress) calls g (mustprogress), which calls h (not mustprogress, spins).
; Literal reading: UB (f's activation makes no progress); transitive: defined. Ours: no claim.
; h is noinline: does LLVM drop the call chain (literal) or keep it (transitive)?
@zero = global i32 0
define void @h(i32 %x) noinline {
entry:
  br label %l
l:
  %c = icmp eq i32 %x, 1
  br i1 %c, label %e, label %l
e:
  ret void
}
define void @g() noinline mustprogress {
  %x = load i32, ptr @zero
  call void @h(i32 %x)
  ret void
}
define void @f() noinline mustprogress {
  call void @g()
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}

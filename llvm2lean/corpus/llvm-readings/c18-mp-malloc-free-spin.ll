; The reading "allocation built-ins as progress": a malloc/free spin in a mustprogress
; function, declarations without allockind. Ours: UB, as LLVM gives malloc and free allockind by
; name (`Decl.allocKindLib`), so the spin makes no progress; the interpreter's run times out.
@zero = global i32 0
declare ptr @malloc(i64)
declare void @free(ptr)
define void @spin(i32 %x) noinline mustprogress {
entry:
  br label %l
l:
  %p = call ptr @malloc(i64 4)
  call void @free(ptr %p)
  %c = icmp eq i32 %x, 1
  br i1 %c, label %e, label %l
e:
  ret void
}
define i32 @main() {
  %x = load i32, ptr @zero
  call void @spin(i32 %x)
  ret i32 0
}

; `getelementptr inbounds` with a nonzero index on a pointer without provenance: the pointer is
; based on the alloca it came from alone, and the result stays in its bounds, so the rule holds
; (stage 1; docs: memory access and addressing operations, "getelementptr inbounds without
; provenance"); the control's `getelementptr` has no flag and wraps nothing.
define i32 @main() {
  %a = alloca [2 x i32], align 4
  %i = ptrtoint ptr %a to i64
  %q = inttoptr i64 %i to ptr
  %r = getelementptr inbounds i8, ptr %q, i64 4
  %j = ptrtoint ptr %r to i64
  %d = sub i64 %j, %i
  %v = trunc i64 %d to i32
  ret i32 %v
}

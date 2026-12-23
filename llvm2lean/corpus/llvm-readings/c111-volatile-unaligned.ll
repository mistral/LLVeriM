; A volatile `load` or `store` of a scalar at an alignment its size does not divide, on x86-64:
; `@ld32` an `i32` load at `align 1`, `@st64` an `i64` store at `align 4`, `@stf` a `double`
; store at `align 1`, `@stfc` a constant `double` store at `align 1`, `@pk` a packed struct's
; volatile `i32` field at offset 1 (loaded in `@pk`, stored in `@pks`). The back end lowers each
; to one `mov` of its width, no split into narrower accesses (`c111-volatile-unaligned.codegen.s`:
; `movl`, `movq`, `movsd`, `movabsq` then `movq` for the constant, `movl`, `movl`); `-O2` keeps
; each of the six volatile accesses as written (`c111-volatile-unaligned.O2.ll`). `main` stores 7
; at offset 1 of a 16-byte `alloca` and loads it back, so llubi exits 7 on the input and the
; output (SROA aligns the access in `main` to 4, so `main` is no codegen witness).
; CLANG: no
; CODEGEN: -O2
; Ours: runs as the plain access on x86-64 (`volatileOk`, `Target.x86`; R77); the declared
; `align` stays an assumption.
target triple = "x86_64-unknown-linux-gnu"

%P = type <{ i8, i32, i8 }>

define i32 @ld32(ptr %p) {
  %v = load volatile i32, ptr %p, align 1
  ret i32 %v
}
define void @st64(ptr %p, i64 %x) {
  store volatile i64 %x, ptr %p, align 4
  ret void
}
define void @stf(ptr %p, double %x) {
  store volatile double %x, ptr %p, align 1
  ret void
}
define void @stfc(ptr %p) {
  store volatile double 1.0, ptr %p, align 1
  ret void
}
define i32 @pk(ptr %p) {
  %f = getelementptr inbounds %P, ptr %p, i32 0, i32 1
  %v = load volatile i32, ptr %f, align 1
  ret i32 %v
}
define void @pks(ptr %p, i32 %x) {
  %f = getelementptr inbounds %P, ptr %p, i32 0, i32 1
  store volatile i32 %x, ptr %f, align 1
  ret void
}
define i32 @main() {
  %a = alloca [16 x i8], align 16
  %f = getelementptr inbounds %P, ptr %a, i32 0, i32 1
  store volatile i32 7, ptr %f, align 1
  %v = load volatile i32, ptr %f, align 1
  ret i32 %v
}

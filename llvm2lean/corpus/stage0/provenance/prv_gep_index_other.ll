; Provenance through integers: a GEP index from another pointer: gep(inttoptr(ptrtoint %a),
; ptrtoint %b - ptrtoint %a) reaches %b. Ours: unsupported (GEP indices do not contribute; the
; access starts outside %a). llubi: ret 17.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 17, ptr %b, align 4
  %xa = ptrtoint ptr %a to i64
  %xb = ptrtoint ptr %b to i64
  %d = sub i64 %xb, %xa
  %p = inttoptr i64 %xa to ptr
  %g = getelementptr i8, ptr %p, i64 %d
  %v = load i32, ptr %g, align 4
  ret i32 %v
}

; Provenance through integers: as prv_ptr_bytes_int, with %a exposed by a ptrtoint elsewhere:
; defined by exposure, not based on %a by data flow. Ours: unsupported. llubi: ret 3.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

define i32 @main() {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 3, ptr %a, align 4
  %xa = ptrtoint ptr %a to i64
  store ptr %a, ptr %slot, align 8
  %i = load i64, ptr %slot, align 8
  %r = inttoptr i64 %i to ptr
  %v = load i32, ptr %r, align 4
  ret i32 %v
}

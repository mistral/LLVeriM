; A write by a function whose `memory(...)` gives the written location the right `none`: GVN
; forwards the caller's store across the call to the load after it.
; CLANG: yes
; LangRef c46feed:2341-2342: as `c57`, no consequence is stated for a write under `none` (a write
; under `read` is UB). Ours: UB (`Act.forbids`).
; PASSES: gvn
@g = global i32 0
define void @wr() noinline memory(none) {
  store i32 7, ptr @g
  ret void
}
define i32 @main() {
  store i32 5, ptr @g
  call void @wr()
  %v = load i32, ptr @g
  ret i32 %v
}

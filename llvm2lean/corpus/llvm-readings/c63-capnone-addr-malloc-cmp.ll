; A `captures(none)` callee publishes its pointer's address (`ptrtoaddr`) as a pointer without
; provenance; the caller compares its `malloc` block with it. InstSimplify's `computePointerICmp`
; counts the call as no capture and folds the comparison of the uncaptured allocation with a
; non-null pointer loaded from a global to false (`c63-capnone-addr-malloc-cmp.instsimplify.ll`).
; CLANG: no
; LangRef c46feed:3956-3957: as `c62`. Ours (0.2.0): `unsupported` (`ptrtoaddr` of an address a
; `captures` keeps private, `StG.addrCaptureBarred`); the reading this case supports: UB.
; PASSES: instsimplify
@gp = global ptr null
declare noalias ptr @malloc(i64) allockind("alloc,uninitialized") allocsize(0) "alloc-family"="malloc"
define void @leak(ptr captures(none) %p) noinline {
  %i = ptrtoaddr ptr %p to i64
  %q = inttoptr i64 %i to ptr
  store ptr %q, ptr @gp
  ret void
}
define i32 @main() {
  %m = call ptr @malloc(i64 4)
  call void @leak(ptr %m)
  %q = load ptr, ptr @gp, !nonnull !0
  %c = icmp eq ptr %m, %q
  %r = zext i1 %c to i32
  ret i32 %r
}
!0 = !{}

; A `captures(none)` callee stores its pointer and reads it back as an integer, which it
; publishes; the caller compares its `alloca` with a pointer made from that integer. InstCombine's
; `foldAllocaCmp` counts the call as no capture (`captures(none)`), reads the `alloca`'s address as
; never observed and folds the comparison to false (`c62-capnone-intread-cmp.instcombine.ll`).
; CLANG: no
; LangRef c46feed:3956-3957: the address is captured if the function's observable behaviour
; depends on it; `captures(none)` (c46feed:1542-1567) states no consequence for a breach. Ours
; (0.2.0): defined, exit 1 (the integer read is not checked, `KnownGaps.intLoadCapture`); the
; reading this case supports: UB.
; PASSES: instcombine
@g = global i64 0
define void @leak(ptr captures(none) %p) noinline {
  %t = alloca ptr
  store ptr %p, ptr %t
  %i = load i64, ptr %t
  store i64 %i, ptr @g
  ret void
}
define i32 @main() {
  %a = alloca i32
  call void @leak(ptr %a)
  %i = load i64, ptr @g
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %a, %q
  %r = zext i1 %c to i32
  ret i32 %r
}

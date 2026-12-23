; Formerly a known gap (row "a pointer the environment produces carries no root"; docs: calls, "The
; environment's approximate root sets"): @f hands its readonly %p to @ext, which calls back @put
; with a pointer into %p's block. That pointer is based on %p (the environment derived it from %p),
; and @put writes through it while @f runs: "If a function writes to a readonly pointer argument,
; the behavior is undefined" (LangRef 23.1.3:1797-1803). The pointer carries Root.env, judged
; through the roots of the pointers the environment holds (St.rootSets): UB. Run with the
; environment oracle of KnownGaps.lean.
declare void @ext(ptr)
define void @put(ptr %q) {
  store i32 7, ptr %q, align 4
  ret void
}
define void @f(ptr readonly %p) {
  call void @ext(ptr %p)
  ret void
}
define i32 @main() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @f(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

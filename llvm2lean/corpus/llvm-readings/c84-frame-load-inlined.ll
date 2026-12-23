; As `c83`, `@leak` inlinable: the inliner moves its `alloca` into `main`'s entry and brackets the
; inlined body with `llvm.lifetime.start` and `llvm.lifetime.end`, so the load follows the end of the
; `alloca`'s lifetime (`c84-frame-load-inlined.inline.ll`), which LangRef reads as poison
; (c46feed:3830-3832). The exit code says what the load gave: 1 for the stored 7, 2 otherwise.
; CLANG: no
; LangRef c46feed:12323-12327 against :3830-3832. Ours (0.2.0): defined, the load gives poison
; (`Mem.endAll`): exit 1 or 2; the reading this case supports: llubi's, UB.
; PASSES: inline
define internal ptr @leak() {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  ret ptr %a
}
define i32 @main() {
  %p = call ptr @leak()
  %v = load i32, ptr %p, align 4
  %f = freeze i32 %v
  %c = icmp eq i32 %f, 7
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}

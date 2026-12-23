; As `c76`, but no global is localizable in the input: `@G1` is accessed by two helpers (`@put`
; stores, `@get` loads), and `@G2`'s address is an argument of `@store_to` and `@load_from`.
; `-O2` inlines the four into `@f` (`noinline`, a leaf once they are inlined), FunctionAttrs infers
; `norecurse`, and the GlobalOpt run after the inliner (`Passes/PassBuilderPipelines.cpp:1340-1341`)
; localizes both globals: `@f` folds to `ret i32 1` (`c109a-norecurse-inlined-threads.O2.ll`), while
; `-passes=globalopt` alone leaves both (`c109a-norecurse-inlined-threads.globalopt.ll`). A rule
; read on the input's text (one accessing function, `norecurse`) would miss it. In the input the
; thread whose stores were overwritten reads the other's: the exit is 0 or 1; at `-O2` it is 2.
; LangRef c46feed:2520-2530 (`norecurse`), as `c76`. Ours: `unsupported` (the armed foreign read,
; `Reg.armedForeign`), as `c76` and `c77`.
; PASSES: globalopt
@G1 = internal global i32 0
@G2 = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal void @put(i32 %v) {
  store atomic i32 %v, ptr @G1 seq_cst, align 4
  ret void
}
define internal i32 @get() {
  %v = load atomic i32, ptr @G1 seq_cst, align 4
  ret i32 %v
}
define void @store_to(ptr %p, i32 %v) {
  store atomic i32 %v, ptr %p seq_cst, align 4
  ret void
}
define i32 @load_from(ptr %p) {
  %v = load atomic i32, ptr %p seq_cst, align 4
  ret i32 %v
}
define internal i32 @f(i32 %id) noinline {
entry:
  call void @put(i32 %id)
  call void @store_to(ptr @G2, i32 %id)
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v1 = call i32 @get()
  %v2 = call i32 @load_from(ptr @G2)
  %o1 = icmp eq i32 %v1, %id
  %o2 = icmp eq i32 %v2, %id
  %a = and i1 %o1, %o2
  %r = zext i1 %a to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}

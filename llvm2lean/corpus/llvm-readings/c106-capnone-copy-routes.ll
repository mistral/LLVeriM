; Copies of a `captures(none)` argument that leave the call, one entry function each (`main`
; returns 0); in each the caller compares its `alloca` with the copy after the return, and
; InstCombine and `-O2` fold the comparison to 0 (`c106-capnone-copy-routes.instcombine.ll`).
; `ret_copy`: `@id` returns the pointer; `glob_copy`: `@st` stores it in a global; `rmw_copy` and
; `cmpxchg_copy`: the callee reads the stored pointer's bytes by `atomicrmw add 0` or `cmpxchg` on
; an integer and publishes them. llubi exits 1 from `ret_copy` and `glob_copy` and stops at the
; `atomicrmw` and `cmpxchg`.
; ENTRIES: ret_copy glob_copy rmw_copy cmpxchg_copy
; CLANG: no
; LangRef c46feed:3992-3999 (a capture through the return value), :3956-3957. Ours: UB from
; `ret_copy` at the `ret` (`StG.retCaptured`, R70); `unsupported` from `glob_copy` (`StG.cmpEnded`,
; R30); `rmw_copy`, `cmpxchg_copy` return 1, known gaps (`rmwCapture`, `cmpxchgCapture`; R30).
; PASSES: instcombine
@observed = global ptr null
@g_rmw = global i64 0
@g_cx = global i64 0
define ptr @id(ptr captures(none) %p) noinline {
  ret ptr %p
}
define void @st(ptr captures(none) %p) noinline {
  store ptr %p, ptr @observed
  ret void
}
define void @leak_rmw(ptr captures(none) %p) noinline {
  %t = alloca ptr
  store ptr %p, ptr %t
  %i = atomicrmw add ptr %t, i64 0 seq_cst
  store i64 %i, ptr @g_rmw
  ret void
}
define void @leak_cx(ptr captures(none) %p) noinline {
  %t = alloca ptr
  store ptr %p, ptr %t
  %pr = cmpxchg ptr %t, i64 0, i64 0 seq_cst seq_cst
  %i = extractvalue {i64, i1} %pr, 0
  store i64 %i, ptr @g_cx
  ret void
}
define i32 @ret_copy() {
  %a = alloca i32
  %r = call ptr @id(ptr %a)
  %c = icmp eq ptr %a, %r
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @glob_copy() {
  %a = alloca i32
  call void @st(ptr %a)
  %q = load ptr, ptr @observed
  %c = icmp eq ptr %a, %q
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @rmw_copy() {
  %a = alloca i32
  call void @leak_rmw(ptr %a)
  %i = load i64, ptr @g_rmw
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %a, %q
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @cmpxchg_copy() {
  %a = alloca i32
  call void @leak_cx(ptr %a)
  %i = load i64, ptr @g_cx
  %q = inttoptr i64 %i to ptr
  %c = icmp eq ptr %a, %q
  %z = zext i1 %c to i32
  ret i32 %z
}
define i32 @main() {
  ret i32 0
}

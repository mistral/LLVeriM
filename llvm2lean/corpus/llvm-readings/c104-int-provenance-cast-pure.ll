; `inttoptr` read as pure, one entry function each (`main` returns 0); llubi judges each cast where
; it runs and exits 2 from both. `two_casts`: two casts of `%a`'s address, one before and one after
; `ptrtoint` exposes `%a`, the store through the second; EarlyCSE merges the second into the first
; (`c104-int-provenance-cast-pure.early-cse.ll`), and GVN also folds the reload to 1 (`.gvn.ll`).
; `loop_cast`: one cast run twice, before the exposure and after it, the store through the second
; run's pointer; LICM hoists the cast above the exposure (`c104-int-provenance-cast-pure.licm.ll`).
; `-O2` returns 1 from both; llubi reports nullary provenance on each output that moved the cast.
; ENTRIES: two_casts loop_cast
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules"). Ours: `unsupported` from both, at the store that
; exposure resolves into the `alloca`: the passes read the casts as pure, so the answer is refused
; where a definition is not `optnone` (R36, case `c108`).
; PASSES: early-cse gvn licm
@sink = global i64 0
@sinkp = global ptr null
define i32 @two_casts() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %p1 = inttoptr i64 %ai to ptr
  store ptr %p1, ptr @sinkp, align 8
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  %p2 = inttoptr i64 %ai to ptr
  store i32 2, ptr %p2, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @loop_cast() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ 1, %body ]
  %q = inttoptr i64 %ai to ptr
  %first = icmp eq i32 %i, 0
  br i1 %first, label %expose, label %body2
expose:
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  br label %body
body2:
  store i32 2, ptr %q, align 4
  br label %body
body:
  %done = icmp eq i32 %i, 1
  br i1 %done, label %exit, label %head
exit:
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}

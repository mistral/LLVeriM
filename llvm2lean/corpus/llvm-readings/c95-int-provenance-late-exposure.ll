; Exposure counts only before the cast, one entry function each (`main` returns 0): a store through
; `inttoptr (ptrtoaddr %a)` into an `alloca`. `late`: `%a` is exposed by `ptrtoint` after the cast;
; BasicAA reads the cast's pointer as unable to reach a block not captured before it
; (`BasicAliasAnalysis.cpp:1691-1698`), and GVN and `-O2` fold the reload to the `alloca`'s 1
; (`c95-int-provenance-late-exposure.gvn.ll`); llubi's wildcard sees only exposures made before the
; cast (`Context.cpp:1074-1079`, `:1123-1130`) and reports nullary provenance. `early`: exposed
; before the cast; the store reaches `%a`, 2. `loop`: exposed after the first cast and before the
; second, whose pointer the store goes through; 2, and `-O2` returns 2.
; ENTRIES: late early loop
; CLANG: no
; LangRef c46feed ("Pointer Aliasing Rules"): which block an integer's pointer is based on. Ours:
; UB from `late` (`%a` unexposed at the cast); `unsupported` from `early` and `loop`, exposure's
; answer into the `alloca` being refused where a definition is not `optnone` (R36, case `c108`).
; PASSES: gvn
@sink = global i64 0
define i32 @late() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @early() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %e = ptrtoint ptr %a to i64
  %ai = ptrtoaddr ptr %a to i64
  %q = inttoptr i64 %ai to ptr
  store i64 %e, ptr @sink, align 8
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @loop() {
entry:
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %ai = ptrtoaddr ptr %a to i64
  br label %head
head:
  %i = phi i32 [ 0, %entry ], [ 1, %expose ]
  %q = inttoptr i64 %ai to ptr
  %first = icmp eq i32 %i, 0
  br i1 %first, label %expose, label %use
expose:
  %e = ptrtoint ptr %a to i64
  store i64 %e, ptr @sink, align 8
  br label %head
use:
  store i32 2, ptr %q, align 4
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @main() {
  ret i32 0
}

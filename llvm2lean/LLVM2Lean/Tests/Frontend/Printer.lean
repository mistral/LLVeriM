import LLVM2Lean.Tests.Frontend.Common

/-!
# Tests of `LLVM2Lean.Frontend.Printer`: `parse ∘ print` is the identity on parsed modules

The corpus round trip through `llvm-as` and `opt -S` is `LLVM2Lean/Tests/Frontend/roundtrip.sh`.
-/

namespace LLVM2Lean.Tests.Frontend

open LLVM2Lean.Frontend
open LLVM2Lean.Frontend.Raw
open LLVM2Lean.IR (IFlags CastFlags GepFlags)

/-! ## Printer: parse ∘ print is the identity -/

-- Atomics, `elementwise` on `load atomic`/`store atomic` included (`LangRef c46feed:12364`, `:12504`).
#guard fixpoint (wrap "%x = load atomic volatile elementwise <2 x i32>, ptr %p syncscope(\"agent\") acquire, align 8
  store atomic elementwise <2 x i32> %x, ptr %p release, align 8
  %y = load atomic i32, ptr %p syncscope(\"singlethread\") seq_cst, align 4
  %z = cmpxchg weak volatile ptr %p, i32 %a, i32 %y acq_rel monotonic, align 4
  %r = atomicrmw volatile elementwise fadd ptr %p, <2 x float> zeroinitializer release, align 8
  fence syncscope(\"singlethread\") acquire")

-- Byte types, `bitextract` and `bitinsert` (`LangRef c46feed:11944-12037`).
#guard fixpoint (wrap "%x = load b32, ptr %p, align 4
  %y = bitinsert b32 %x, i8 -11, i32 24
  %t = bitextract i8, b32 %y, i32 24
  %q = bitextract ptr, b128 zeroinitializer, i32 64
  %c = bitcast b32 %y to i32
  store b32 %y, ptr %p, align 4")

#guard fixpoint (wrap "%x = add nuw nsw i32 %a, 1
  %y = or disjoint i32 %x, 8
  %c = icmp samesign ult i32 %y, 100
  %d = zext nneg i32 %y to i64
  %e = trunc nuw nsw i64 %d to i32
  %g = addrspacecast nonnull ptr %p to ptr addrspace(3)
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %v = load volatile i32, ptr %q, align 4, !range !0
  %s = select i1 %c, i32 %v, i32 %e")
#guard fixpoint "%struct.S = type { i32, [4 x i8], i64 }
%opaque = type opaque
$c = comdat any
@\"quoted name\" = private unnamed_addr constant [3 x i8] c\"a\\00\\FF\", align 1
@tls = thread_local(initialexec) global i32 0, comdat($c), section \".tdata\"
@ext = external global i32
@al = internal alias i32, ptr @tls
declare !dbg !1 void @d(ptr nocapture readonly, ...) nounwind
define linkonce_odr hidden noundef range(i32 0, 4) i32 @f(ptr sret(%struct.S) align 8 %0, i32 %a) unnamed_addr #0 personality ptr @d !dbg !1 {
entry:
  %r = invoke i32 @f(ptr %0, i32 1) to label %ok unwind label %lp
ok:
  switch i32 %r, label %lp2 [ i32 0, label %ok i32 1, label %lp2 ]
lp:
  %l = landingpad { ptr, i32 } cleanup catch ptr null filter [1 x ptr] [ptr null]
  resume { ptr, i32 } %l
lp2:
  %p = phi i32 [ 0, %ok ]
  unreachable
}
attributes #0 = { mustprogress nounwind memory(argmem: read) uwtable \"k\"=\"v\" }
!llvm.module.flags = !{!0}
!0 = !{i32 7, !\"PIC Level\", i32 2}
!1 = distinct !DISubprogram(name: \"f\", flags: DIFlagPrototyped | DIFlagAllCallsDescribed, spFlags: 0)"

/-! ## Numbered global values of different kinds: printed in number order

`Raw.Module` groups globals, aliases and functions by kind; `LLParser` requires unnamed global
values of every kind to be numbered in increasing order, so the printer interleaves the kinds
where their numbers do (`Raw.mergeNumbered`), and keeps globals, aliases, functions otherwise. -/

def numbered := "define internal i32 @0() {
  ret i32 3
}
@1 = internal global i32 4
@2 = internal alias i32, ptr @1
define i32 @3() {
  %a = call i32 @0()
  %b = load i32, ptr @2
  %c = add i32 %a, %b
  ret i32 %c
}
@4 = internal global i32 5
@named = global i32 6
"
#guard fixpoint numbered
-- The order printed: @0, @1, @2, @3, @4, then `@named`, which follows `@4` among the globals.
#guard ((print (parse! numbered)).splitOn "\n").filterMap (fun l =>
    if l.startsWith "@" || l.startsWith "define" then (l.splitOn " ").head? else none) ==
  ["define", "@1", "@2", "define", "@4", "@named"]
-- Named values only: globals, then aliases, then functions, as before.
#guard ((print (parse! "define void @f() {\n  ret void\n}\n@a = alias i32, ptr @g\n@g = global i32 1\n")).splitOn "\n").filterMap
  (fun l => if l.startsWith "@" || l.startsWith "define" then (l.splitOn " ").head? else none) ==
  ["@g", "@a", "define"]

end LLVM2Lean.Tests.Frontend

import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Coverage
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# UB/control pairs: ABI attributes and `llvm.memcpy.inline`

**ABI attributes** "must be specified *both* at the function declaration/definition and call-site,
otherwise the behavior may be undefined" (LangRef c46feed:1323-1325): "may" leaves the call to the
target, so the call is `unsupported` (`IR.abiMismatch`; docs: attributes and operand bundles, "ABI
attributes agree at a call"), on a declared parameter or on the result, whichever callee the call
reaches: before its arguments are evaluated when the difference changes what they read (`byval`,
`sret`: `IR.abiMismatchReads`), else after their checks (`IR.evalCallArgs`; the order is pinned in
`CallOrder.lean`). Each pair: the refused side with the attribute on one side only, the control with
it on both. A pair pins one way a mutant could weaken the rule: a kind of attribute (`zeroext`,
`signext`, `sret`, `inreg`, `byval`'s `align`, and the others by substitution), a position
(parameter, result), a callee (a definition, a declaration, a function pointer, an intrinsic), the
timing (before the callee runs) and the scope (an extra argument of a variadic call is not
compared). The `byval` attribute on one side only is `Checked.byval` (llubi checks it too). `noext`
"is the same as default behavior" (:1350-1354): on one side only it is defined. `byval`/`sret` types
are compared as LLVM identifies them, two named structures with one body being two types.

**`llvm.memcpy.inline`** with overlapping ranges: its ranges "are not allowed to overlap" (LangRef
c46feed:16755), so ranges that overlap from different start addresses are UB. Equal ranges are
defined: :16755 excludes them, while :16760 calls the intrinsic equivalent to `llvm.memcpy`, which
allows them (:16700); LLVM 23.1.6 takes the second reading (InstCombine erases the copy as a no-op,
llubi runs it), and the semantics follows it (a recorded reading, `IR.checkInlineRanges`; docs:
readings of LangRef, "llvm.memcpy.inline and overlapping ranges"). Overlap is by address: a dead
source block and a live destination block at one address have equal ranges. The control copies equal
ranges; disjoint ranges, `llvm.memcpy` on equal ranges and a zero length stay defined.

llubi 23.1.3's verdicts are in `Pairs.lean`: it checks only `byval` at two named types (and makes
the `byval` at two alignments UB through a misaligned copy).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Abi

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## Parameters -/

/-- `zeroext` on the callee's parameter only. The other direction, on the call site only, is
refused too; so is `signext` and `alignstack(n)` on one side, or at different alignments. `noext`,
the default extension, is not an ABI difference. -/
def zeroext : Pair := ⟨include_str "abi_zeroext.ub.ll", include_str "abi_zeroext.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: zeroext on one side of the call only" zeroext.ub
#guard verdict zeroext.ok == .ret 7
#guard Memory.unsuppWith "argument 0: zeroext on one side of the call only"
  (zeroext.ok.replace "i8 zeroext %x" "i8 %x")
#guard Memory.unsuppWith "argument 0: signext on one side of the call only"
  (zeroext.ub.replace "zeroext" "signext")
#guard verdict (zeroext.ub.replace "zeroext" "noext") == .ret 7
#guard Memory.unsuppWith "argument 0: alignstack on one side of the call only"
  (zeroext.ub.replace "zeroext" "alignstack(16)")
#guard Memory.unsuppWith "argument 0: alignstack on one side of the call only, or at different alignments"
  ((zeroext.ok.replace "i8 zeroext %x" "i8 alignstack(16) %x").replace "zeroext 7"
    "alignstack(8) 7")
#guard verdict ((zeroext.ok.replace "zeroext" "alignstack(16)")) == .ret 7

/-- `sret(i32)` on the callee's parameter only; `sret` at
another type is refused too, and so is `nest` on one side. -/
def sret : Pair := ⟨include_str "abi_sret.ub.ll", include_str "abi_sret.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: sret on one side of the call only, or at different types" sret.ub
#guard verdict sret.ok == .ret 5
#guard Memory.unsuppWith "argument 0: sret on one side of the call only, or at different types"
  (sret.ok.replace "call void @g(ptr sret(i32)" "call void @g(ptr sret(i16)")
#guard Memory.unsuppWith "argument 0: nest on one side of the call only" (sret.ub.replace "sret(i32)" "nest")

/-- `inreg` on the call site only, through a function pointer: indirect calls are checked against
the callee they reach. `swiftself` and `swiftasync` likewise; `noext` is defined. -/
def inregIndirect : Pair :=
  ⟨include_str "abi_inreg_indirect.ub.ll", include_str "abi_inreg_indirect.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: inreg on one side of the call only" inregIndirect.ub
#guard verdict inregIndirect.ok == .ret 7
#guard ["swiftself", "swiftasync"].all fun n =>
  Memory.unsuppWith s!"argument 0: {n} on one side of the call only" (inregIndirect.ub.replace "inreg" n)
#guard verdict (inregIndirect.ub.replace "inreg" "noext") == .ret 7

/-- `byval(i32)` at `align 16` on the call site, `align 4` on the callee: the stack slot differs
(LangRef `byval`, `LangRef c46feed:1380-1384`). The existing "largest `align`" copy (`makeCopies`) is never
reached with two different `align`s now. -/
def byvalAlign : Pair :=
  ⟨include_str "abi_byval_align.ub.ll", include_str "abi_byval_align.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: byval with different alignments on the two sides of the call"
  byvalAlign.ub
#guard verdict byvalAlign.ok == .ret 7

/-- `byval(%A)` at the call site, `byval(%B)` on the callee, `%A` and `%B` two named structures with
the body `{ i32 }`: two types ("identified types are never uniqued", LangRef c46feed:649-650), which
llubi rejects ("Mismatched byval attribute"). A `byval` type counts by its allocation size only, so
the call is defined, against the literal `{ i32 }` too; types of different sizes differ. An `sret`
type is compared as LLVM identifies it, by name (`AbiAttrs.typeId`). -/
def byvalNamed : Pair := ⟨include_str "abi_byval_named.ub.ll", include_str "abi_byval_named.ok.ll"⟩
-- A `byval` type is "only used for its allocation size and alignment (if there is no explicit align
-- attribute)" (LangRef c46feed:1373-1374): two types of one size give one copy, so the `.ub` side
-- is defined (`byval` types of one allocation size; docs: attributes and operand bundles, "byval
-- copies").
#guard verdict byvalNamed.ub == .ret 7
#guard verdict byvalNamed.ok == .ret 7
#guard verdict
  (byvalNamed.ok.replace "@g(ptr byval(%A) align 4 %a)" "@g(ptr byval({ i32 }) align 4 %a)") == .ret 7
-- Types of different sizes differ: refused before the arguments (`abiMismatchReads`).
#guard Memory.unsuppWith "argument 0: byval on one side of the call only, or at types of different sizes"
  (byvalNamed.ok.replace "@g(ptr byval(%A) align 4 %a)" "@g(ptr byval({ i32, i32 }) align 4 %a)")
#guard verdict ((byvalNamed.ok.replace "%B = type { i32 }" "%B = type [4 x i8]").replace
  "@g(ptr byval(%A) align 4 %p)" "@g(ptr byval(%B) align 4 %p)" |>.replace
  "@g(ptr byval(%A) align 4 %a)" "@g(ptr byval([4 x i8]) align 4 %a)") == .ret 7
#guard Memory.unsuppWith "argument 0: sret on one side of the call only, or at different types" "
%A = type { i32 }
%B = type { i32 }
define void @g(ptr sret(%B) align 4 %out) {
  store i32 5, ptr %out, align 4
  ret void
}
define i32 @main() {
  %s = alloca %A, align 4
  call void @g(ptr sret(%A) align 4 %s)
  %v = load i32, ptr %s, align 4
  ret i32 %v
}"

/-- `zeroext` on the call site of an external declaration (`putchar`) that does not have it. -/
def decl : Pair := ⟨include_str "abi_decl.ub.ll", include_str "abi_decl.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: zeroext on one side of the call only" decl.ub
#guard verdict decl.ok == .ret 65
#guard stdout decl.ok == "A"

/-- `signext` on an intrinsic's argument: an intrinsic declares no ABI attribute (LLVM's intrinsic
table), so the call site's is on one side only. -/
def intrinsic : Pair := ⟨include_str "abi_intrinsic.ub.ll", include_str "abi_intrinsic.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: signext on one side of the call only" intrinsic.ub
#guard verdict intrinsic.ok == .ret 7

/-- A variadic callee (`printf`): its declared parameter is compared, an extra argument is not
(`signext` on the extra `i32` in both files). -/
def vararg : Pair := ⟨include_str "abi_vararg.ub.ll", include_str "abi_vararg.ok.ll"⟩
#guard Memory.unsuppWith "argument 0: inreg on one side of the call only" vararg.ub
#guard verdict vararg.ok == .ret 1
#guard stdout vararg.ok == "7"

/-! ## The result -/

/-- `signext` on the callee's result only: refused at the call, before the callee's `exit(3)`; the
control exits with 3. -/
def signextRet : Pair :=
  ⟨include_str "abi_signext_ret.ub.ll", include_str "abi_signext_ret.ok.ll"⟩
#guard Memory.unsuppWith "call result: signext on one side of the call only" signextRet.ub
#guard verdict signextRet.ok == .exit 3
#guard Memory.unsuppWith "call result: zeroext on one side of the call only"
  (signextRet.ok.replace "call signext i8" "call zeroext i8")

/-! ## `llvm.memcpy.inline` (`IR.checkInlineRanges`) -/

/-- `unsupported` with a message containing `needle`. -/
def unsupWith (needle src : String) (o : Orc := Orc.zero) : Bool :=
  match verdict src (o := o) with
  | .unsupported w => hasSub w needle
  | _ => false

/-- Ranges that overlap from different addresses: UB. The control's are equal
(`corpus/llvm-readings/c60-memcpy-inline-equal.ll`): defined, as LLVM 23.1.6 reads them
(InstCombine, `InstCombineCalls.cpp:1969-1971`, erases the copy; llubi runs it), where this side
was `unsupported` before. -/
def memcpyInline : Pair :=
  ⟨include_str "abi_memcpy_inline.ub.ll", include_str "abi_memcpy_inline.ok.ll"⟩
#guard ubWith "llvm.memcpy.inline with overlapping ranges" memcpyInline.ub
#guard verdict memcpyInline.ok == .ret 7
-- Disjoint ranges too.
#guard verdict (memcpyInline.ok.replace "store i32 7, ptr %a, align 4"
    "store i32 7, ptr %a, align 4\n  %b = getelementptr i8, ptr %a, i64 8"
  |>.replace "(ptr %a, ptr %a, i64 4" "(ptr %b, ptr %a, i64 4") == .ret 7
-- Equal ranges out of their block's bounds stay UB (the copy's access check).
#guard ubWith "out-of-bounds access"
  (memcpyInline.ok.replace "store i32 7, ptr %a, align 4\n" ""
    |>.replace "i64 4, i1 false" "i64 32, i1 false")
-- and a write through an argument under `memory(none)` stays UB (the activations' limits).
#guard (verdict "declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
define void @f(ptr %a) memory(none) {
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %a, ptr %a, i64 4, i1 false)
  ret void
}
define i32 @main() {
  %a = alloca i32
  call void @f(ptr %a)
  ret i32 0
}") matches .ub _
-- `llvm.memcpy` allows equal ranges (LangRef c46feed:16700), and a zero length overlaps nothing.
#guard verdict (memcpyInline.ok.replace "memcpy.inline" "memcpy") == .ret 7
#guard verdict (memcpyInline.ub.replace "i64 4, i1" "i64 0, i1") == .ret 7
-- `llvm.memcpy` with the overlapping unequal ranges is UB as well.
#guard ubWith "overlap" (memcpyInline.ub.replace "memcpy.inline" "memcpy")

/-- A dead source block and a live destination block at one address: at the oracle that places
every block at 4096 (`Coverage.reuse4096`), `%b` takes the dead `%a`'s addresses. The read of the
dead `%a` that `%b` took is `unsupported` (`Mem.reusedRead`); the equal ranges themselves are
defined. At the zero oracle the blocks are disjoint; `llvm.memcpy` (the control) allows the equal
ranges, and is defined there and `unsupported` at `reuse4096` for the same read. -/
def memcpyInlineDead : Pair :=
  ⟨include_str "abi_memcpy_inline_dead.ub.ll", include_str "abi_memcpy_inline_dead.ok.ll"⟩
#guard unsupWith "load from a dead stack object whose addresses an alive block has taken"
  memcpyInlineDead.ub (o := Coverage.reuse4096)
#guard verdict memcpyInlineDead.ub == .ret 0
#guard verdict memcpyInlineDead.ok == .ret 0
#guard unsupWith "load from a dead stack object whose addresses an alive block has taken"
  memcpyInlineDead.ok (o := Coverage.reuse4096)

end LLVM2Lean.Tests.IR.Sem.Pairs.Abi

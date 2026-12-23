import LLVM2Lean.Tests.IR.Sem.Pairs.Run
import LLVM2Lean.Tests.IR.Sem.Pairs.Memory

/-!
# UB/control pairs: checks llubi also makes

The boundary value checks and load metadata (`checkAttrs`, `checkAttrsAll`,
`ValMd.apply`; docs: attributes and operand bundles, "Value checks"; memory access and addressing
operations, "Metadata on a load") and the `byval`/`sret` checks (docs: attributes and operand
bundles, "ABI attributes agree at a call"; attributes and operand bundles, "sret and writable
arguments") that llubi 23.1.3 makes too: for symmetry with `Attrs.lean`, and so that the
differential corpus is not the only test of them. llubi agrees with every verdict here
(`Pairs.lean`). `nonnull`, `align` and `range` (and `!range`, `!nonnull`, `!align`) make the value
poison, which a `noundef` or a branch turns into UB: the UB side names that use, and without the
attribute it is defined (`without`).
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Checked

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-! ## Parameter attributes -/

/-- `noundef`: a poison argument. -/
def noundef : Pair := ⟨include_str "noundef.ub.ll", include_str "noundef.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" noundef.ub
#guard verdict noundef.ok == .ret 4

/-- `nonnull`: a null argument is poison, `noundef` makes it UB. -/
def nonnull : Pair := ⟨include_str "nonnull.ub.ll", include_str "nonnull.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" nonnull.ub
#guard verdict nonnull.ok == .ret 1
#guard verdict (without nonnull.ub "nonnull ") == .ret 1

/-- `align 8`: an argument 4 bytes into an 8-aligned object (`Mem.alignedAt`). -/
def align : Pair := ⟨include_str "align.ub.ll", include_str "align.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" align.ub
#guard verdict align.ok == .ret 1
#guard verdict (without align.ub "align 8 ") == .ret 1

/-- `dereferenceable(8)` on a 4-byte object: checked as a read of 8 bytes at the call; the message
names the attribute, then the access rule (`checkDerefBytes`). -/
def dereferenceable : Pair :=
  ⟨include_str "dereferenceable.ub.ll", include_str "dereferenceable.ok.ll"⟩
#guard ubWith "argument 0 violates dereferenceable(8): out-of-bounds access" dereferenceable.ub
#guard verdict dereferenceable.ok == .ret 1

/-- `range(i32 0, 10)`: 10 is outside. -/
def range : Pair := ⟨include_str "range.ub.ll", include_str "range.ok.ll"⟩
#guard ubWith "argument 0 violates noundef" range.ub
#guard verdict range.ok == .ret 9
#guard verdict (without range.ub "range(i32 0, 10) ") == .ret 10

/-- `noundef` on a definition's return value: `add nsw` overflows to poison. Checked at the
callee's `ret` by `checkAttrs`, whose message names the function's return value. -/
def noundefRet : Pair := ⟨include_str "noundef_ret.ub.ll", include_str "noundef_ret.ok.ll"⟩
#guard ubWith "return value of @f violates noundef" noundefRet.ub
#guard verdict noundefRet.ok == .ret 0
#guard verdict (without noundefRet.ub "noundef ") == .ret 0

/-- `byval` on the callee's parameter only: caller and callee disagree on who copies
(`abiMismatchReads`: `unsupported`, "the behavior may be undefined", before the arguments); the
control has it on both sides, and the callee's write to its copy leaves `main`'s 7. -/
def byval : Pair := ⟨include_str "byval.ub.ll", include_str "byval.ok.ll"⟩
#guard Memory.unsuppWith "byval on one side of the call only" byval.ub
#guard verdict byval.ok == .ret 7

/-- `sret(%struct.S)` on a 4-byte object: the struct's 8 bytes, which `sret` makes dereferenceable,
are checked at the call (`checkDeref`, then `abiCheck`'s store check; llubi reports the callee's
out-of-bounds store instead). -/
def sret : Pair := ⟨include_str "sret.ub.ll", include_str "sret.ok.ll"⟩
#guard ubWith "argument 0 violates sret: out-of-bounds access" sret.ub
#guard verdict sret.ok == .ret 2

/-! ## Return attributes of a declaration (`Code.retAttrs`, `callResult`) -/

/-- A call-site `range` with the declaration's `noundef`: `puts`'s result 1 is outside `[0, 1)`,
so poison, and the declaration's `noundef` makes it UB, in one check with the call site's
attributes (LangRef c46feed:1325-1326). Checked in the built-in, the declaration's `noundef` would
see the raw result and miss it. The control drops the `noundef`; without the call site's `range`
the UB side is defined too. -/
def retDeclSiteRange : Pair :=
  ⟨include_str "ret_decl_site_range.ub.ll", include_str "ret_decl_site_range.ok.ll"⟩
#guard ubWith "call result violates noundef" retDeclSiteRange.ub
#guard !ubWith "metadata" retDeclSiteRange.ub
#guard verdict retDeclSiteRange.ok == .ret 5
#guard verdict (without retDeclSiteRange.ub "range(i32 0, 1) ") == .ret 5
#guard stdout retDeclSiteRange.ub == "hi\n"

/-! ## Metadata on calls and loads (`ValMd.apply`, `checkAttrsAll`) -/

/-- `!range` on a call's result. -/
def rangeMdCall : Pair := ⟨include_str "range_md_call.ub.ll", include_str "range_md_call.ok.ll"⟩
#guard ubWith "br on poison" rangeMdCall.ub
#guard verdict rangeMdCall.ok == .ret 1
#guard verdict (without rangeMdCall.ub ", !range !0") == .ret 1

/-- `!range` on a load. -/
def rangeMdLoad : Pair := ⟨include_str "range_md_load.ub.ll", include_str "range_md_load.ok.ll"⟩
#guard ubWith "br on poison" rangeMdLoad.ub
#guard verdict rangeMdLoad.ok == .ret 1
#guard verdict (without rangeMdLoad.ub ", !range !0") == .ret 1

/-- `!noundef` on a load of poison. -/
def noundefMd : Pair := ⟨include_str "noundef_md.ub.ll", include_str "noundef_md.ok.ll"⟩
#guard ubWith "!noundef: the loaded value is poison" noundefMd.ub
#guard verdict noundefMd.ok == .ret 3

/-- `!nonnull` on a load of null. -/
def nonnullMd : Pair := ⟨include_str "nonnull_md.ub.ll", include_str "nonnull_md.ok.ll"⟩
#guard ubWith "br on poison" nonnullMd.ub
#guard verdict nonnullMd.ok == .ret 2
#guard verdict (without nonnullMd.ub ", !nonnull !0") == .ret 1

/-- `!align 8` on a load of a pointer 4 bytes into a 16-aligned global. -/
def alignMd : Pair := ⟨include_str "align_md.ub.ll", include_str "align_md.ok.ll"⟩
#guard ubWith "br on poison" alignMd.ub
#guard verdict alignMd.ok == .ret 2
#guard verdict (without alignMd.ub ", !align !0") == .ret 2

end LLVM2Lean.Tests.IR.Sem.Pairs.Checked

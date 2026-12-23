import LLVM2Lean.IR.Progress.Noalias
import LLVM2Lean.IR.AliasMd

/-!
# The safety claim with alias metadata: `SafeCall`

(docs: metadata, "The alias judgement"; metadata, "Alias metadata")

The base semantics gives the alias metadata (`!tbaa`, `!tbaa.struct`, `!alias.scope`,
`!noalias`, access groups) no meaning: the front end keeps it in a table beside the module
(`AATable`, `Elab.elabModuleAA`; `ll_def name` declares a text's table as `name.aa`), and no step
reads it. So `SafeCallStrip M` is a claim about a binary built from `M` without that metadata
(`strip M`, which `llvm2lean-run --emit-verified` writes). `SafeCall M T` adds the alias judgement
over the same runs (`AAOkAt`, `IR/AliasMd/Judge.lean`): no two tagged accesses on a common byte of
one block whose tags are not provably aliasing, and no trigger (a kind the judgement does not decide
yet, a constant-flagged access, a tag on a call). With `T` the table the front end builds from the
source text along with `M`, it is the claim for a binary built from that text as it is, metadata
included, by passes that respect LangRef's reading of it. It is stated at the default
configuration, whose `noalias` check is exact (`SemCfg.noaliasExact`).

**The named relaxations.** `SafeCallStrip M` (`IR/Progress/Noalias.lean`) leaves the judgement
out: the contract for the binary built from `strip M`. `SafeCallRelaxed M` also leaves `noalias`
on a definition's parameters an unchecked assumption on its callers. The forms at any
configuration are `SafeCallAt cfg` and `SafeCallWithinAt cfg b`.

**Transfer.** A table with no statement judges nothing (`aaOk_of_noTags`), so for a module whose
text carries no alias metadata, `SafeCall` is `SafeCallStrip` (`SafeCall.of_strip`,
`safeCall_empty_iff`), and follows from a relaxed proof when the module has no `noalias`
parameter either (`SafeCall.of_relaxed`). Conversely `SafeCall` gives `SafeCallStrip`
(`SafeCall.strip`), so a refutation of `SafeCallStrip` refutes `SafeCall` at every table
(`SafeCall.not_of_not_strip`).

**Not covered.** The threaded claims (`Module.SafeThreads`) and GPU launches have no alias
judgement yet: `llvm2lean-run` answers `unsupported` at module level for a threaded module or a
launch whose code carries metadata the judgement reads, and `Module.SafeThreads`
asks for a table without statements (`AATable.noTags`) to mirror it.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

section
variable [Who]

/-- **The safety claim** (module doc): the call is safe at the default configuration, exact
`noalias` included (`SafeCallStrip`), and the alias judgement of table `T` holds of it (`AAOkAt`),
from the history `sh₀` before `s₀` (by default `{}`, from a program's start). -/
def SafeCall (m : Module) (T : AATable) (c : CallTarget) (s₀ : St) (sh₀ : AAState := {}) :
    Prop :=
  SafeCallStrip m c s₀ ∧ AAOkAt SemCfg.exact m T c s₀ sh₀

/-- **The same within `b` bytes of stack**: `SafeCallWithinStrip` and the judgement under the
budget. -/
def SafeCallWithin (b : Nat) (m : Module) (T : AATable) (c : CallTarget) (s₀ : St)
    (sh₀ : AAState := {}) : Prop :=
  SafeCallWithinStrip b m c s₀ ∧ AAOkAt (SemCfg.exact.withBudget (some b)) m T c s₀ sh₀

variable {m : Module} {T : AATable} {c : CallTarget} {s₀ : St} {sh₀ : AAState} {b : Nat}

theorem SafeCall.strip (h : SafeCall m T c s₀ sh₀) : SafeCallStrip m c s₀ := h.1

theorem SafeCall.aaOk (h : SafeCall m T c s₀ sh₀) : AAOkAt SemCfg.exact m T c s₀ sh₀ := h.2

theorem SafeCallWithin.strip (h : SafeCallWithin b m T c s₀ sh₀) :
    SafeCallWithinStrip b m c s₀ := h.1

theorem SafeCallWithin.aaOk (h : SafeCallWithin b m T c s₀ sh₀) :
    AAOkAt (SemCfg.exact.withBudget (some b)) m T c s₀ sh₀ := h.2

/-- **A refutation without the table refutes the claim at every table**: a call that is not
`SafeCallStrip` is not `SafeCall`, whatever the alias metadata. -/
theorem SafeCall.not_of_not_strip (h : ¬ SafeCallStrip m c s₀) : ¬ SafeCall m T c s₀ sh₀ :=
  fun h' => h h'.strip

/-- The same within a stack budget. -/
theorem SafeCallWithin.not_of_not_strip (h : ¬ SafeCallWithinStrip b m c s₀) :
    ¬ SafeCallWithin b m T c s₀ sh₀ :=
  fun h' => h h'.strip

/-- **A table without statements adds nothing**: `SafeCallStrip` is `SafeCall`, from a history
without violations. -/
theorem SafeCall.of_strip_hist (hT : T.noTags = true) (h₀ : sh₀.viol = [])
    (h : SafeCallStrip m c s₀) : SafeCall m T c s₀ sh₀ :=
  ⟨h, aaOk_of_noTags hT h₀⟩

/-- **A table without statements adds nothing**, from a program's start. -/
theorem SafeCall.of_strip (hT : T.noTags = true) (h : SafeCallStrip m c s₀) :
    SafeCall m T c s₀ :=
  .of_strip_hist hT rfl h

/-- **The two transfers together**: a relaxed proof of a module without `noalias` parameters,
whose table has no statement, is a `SafeCall` one. -/
theorem SafeCall.of_relaxed (hm : m.noNoaliasParams = true) (hT : T.noTags = true)
    (h : SafeCallRelaxed m c s₀) : SafeCall m T c s₀ :=
  .of_strip hT (SafeCallStrip.of_relaxed hm h)

theorem SafeCallWithin.of_strip (hT : T.noTags = true)
    (h : SafeCallWithinStrip b m c s₀) : SafeCallWithin b m T c s₀ :=
  ⟨h, aaOk_of_noTags hT rfl⟩

theorem SafeCallWithin.of_relaxed (hm : m.noNoaliasParams = true) (hT : T.noTags = true)
    (h : SafeCallWithinAt SemCfg.relaxed b m c s₀) : SafeCallWithin b m T c s₀ :=
  .of_strip hT (SafeCallWithinStrip.of_relaxed hm h)

/-- With the empty table, `SafeCall` is `SafeCallStrip`. -/
theorem safeCall_empty_iff : SafeCall m {} c s₀ ↔ SafeCallStrip m c s₀ :=
  ⟨SafeCall.strip, SafeCall.of_strip rfl⟩

end

end LLVM2Lean.IR

import Equiv.Ops.MemInvInitF6L
import Equiv.Ops.MemInvInitF4ModExamples

/-!
# Rule 6 for `hfix` of `MemInvInitF6L.initModule_run_inv6`

* **Instance** (`initModule_inv6_PB_o0`): `entry_f4_ptrinit.ll` (`@g = global i32 7`,
  `@p = global ptr @g`), the pointer-global probe (`CorrP PB mB`, `InF6 PB`). `hfix` is discharged by
  `initFixes_of_globals` from `CorrWith.globals` (`hfix_PB`), and `initModule_run_inv6` applies
  to the actual run of `initModule mB` at the zero oracle (`initModule_PB_o0`, kernel evaluation).
* **Mutation** (`not_hfix_gp`): `prv_constexpr_global_init.ll` (LLVM2Lean corpus, stage 0) has
  `@gp = global i64 ptrtoint (ptr @g to i64)`. Evaluating that initialiser from the state the
  initialiser loop starts in (`initModule`'s allocations and address table, no initialiser
  written: `sGp`) makes `@g`'s block escape (`castVal`'s `exposeR`), so the block records change and
  `hfix` fails. The premise is needed: no constant of the form `ConstRel` relates is a `ptrtoint`,
  which is why `initFixes_of_globals` holds on related modules.
-/

namespace Equiv.Ops.MemInvInitF6LExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.MemInvInitF6L
open Equiv.Ops.MemInvInitF4ModExamples (PB mB corrP_PB)

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-! ## Instance -/

/-- `hfix` on the pointer-global probe, from the correspondence. -/
theorem hfix_PB : ∀ g ∈ mB.globals.toList, ∀ c, g.init = some c →
    (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)) := by
  obtain ⟨⟨ws, hw⟩, -⟩ := corrP_PB
  exact initFixes_of_globals hw.globals

/-- An actual run of `initModule mB` from the initial state at the zero oracle returns. -/
theorem initModule_PB_o0 : ∃ l sL,
    (letI : Who := Who.main; (IR.initModule mB : M Unit)).run o0 St.init = .ret l (.ok (), sL) := by
  have h : (match (letI : Who := Who.main; (IR.initModule mB : M Unit)).run o0 St.init with
      | .ret _ (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i l s heq; exact ⟨l, s, heq⟩
  · cases h

/-- **The instance**: `initModule_run_inv6` at a real run of a module with a pointer initialiser,
its `hfix` discharged by `initFixes_of_globals`. -/
theorem initModule_inv6_PB_o0 : ∃ l sL ps mG mC,
    (letI : Who := Who.main; (IR.initModule mB : M Unit)).run o0 St.init = .ret l (.ok (), sL) ∧
    Equiv.Ops.MemInvInitF4.GChain St.init.mem mB.globals.toList ps mG ∧
    Equiv.Ops.MemInvInitF4.FChain mG mC ∧ sL.addrs.globals.toList = ps ∧
    (letI : Who := Who.main; IChain6 sL.addrs mC (mB.globals.toList.zip ps) sL.mem) := by
  obtain ⟨l, sL, hrun⟩ := initModule_PB_o0
  obtain ⟨ps, mG, mC, h1, h2, h3, h4⟩ := initModule_run_inv6 hfix_PB hrun
  exact ⟨l, sL, ps, mG, mC, hrun, h1, h2, h3, h4⟩

/-! ## Mutation -/

/-- `@g = global i32 5`, `@gp = global i64 ptrtoint (ptr @g to i64)`. -/
def mGp : Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_constexpr_global_init.ll"

/-- `mGp` without its initialisers: `initModule` on it makes the same allocations and address
table, so its final state is the one `mGp`'s initialiser loop starts in. -/
def mGpBare : Module := { mGp with globals := mGp.globals.map fun g => { g with init := none } }

/-- The state at the start of `mGp`'s initialiser loop (zero oracle). -/
def sGp : St :=
  match (letI : Who := Who.main; (IR.initModule mGpBare : M Unit)).run o0 St.init with
  | .ret _ (_, s) => s
  | _ => St.init

theorem gp_lt : 1 < mGp.globals.toList.length := by decide +kernel

/-- **Mutation**: `hfix` fails on `mGp`. `@gp`'s initialiser, evaluated at `sGp`, returns in a
state whose block records differ (`@g`'s block has escaped). -/
theorem not_hfix_gp : ¬ ∀ g ∈ mGp.globals.toList, ∀ c, g.init = some c →
    (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)) := by
  intro h
  have hk : (match (mGp.globals.toList[1]'gp_lt).init with
      | some c => (match (letI : Who := Who.main; (Const.eval c : M Val)).run o0 sGp with
        | .ret _ (_, s') => decide (s'.mem.blocks ≠ sGp.mem.blocks)
        | _ => false)
      | none => false) = true := by decide +kernel
  split at hk
  · rename_i c hc
    have hF := h _ (List.getElem_mem gp_lt) c hc
    split at hk
    · rename_i l r s' heq
      exact of_decide_eq_true hk (congrArg Mem.blocks (Fixes.run hF heq))
    · cases hk
  · cases hk

end Equiv.Ops.MemInvInitF6LExamples

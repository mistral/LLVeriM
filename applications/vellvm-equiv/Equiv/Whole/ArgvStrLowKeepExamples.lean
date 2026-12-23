import Equiv.Whole.ArgvStrLowKeep
import Equiv.Whole.ArgvStrShapeExamples
import Equiv.Whole.ExamplesRunF3B

/-!
# Rule 6 for F5 piece (b), `ArgvStrLowKeep`

`addrSizeKept_machineT` (and so `strKeepStmt`) has one hypothesis: a continuing `machineT` step.

**Instance.** `F3/store_load.ll` (`%p = alloca i32`, a store, a load), run from its start
configuration at the oracle `oM`: its configuration after one step is reached (`ReachL`), and the
next step continues and adds a block, the `alloca`'s (`storeLoad_grows`, decided by
`decide +kernel`). `addrSizeKept_storeLoad` applies `addrSizeKept_machineT` to that step: every
block before it keeps its address and size.

**Mutation.** The same pair read backwards, the memory after the step against the one before it, is
not `AddrSizeKept` (`not_addrSizeKept_storeLoad_rev`): the new block is not in the old memory. So
`AddrSizeKept` rejects a pair no step of the semantics produces. The mutations of the step lemma
`strLow_step` (a moved block, a high new block) are in `ArgvStrLowExamples` (`mMoved`, `mHigh`).

No `axiom`, no `sorry`, no `native_decide`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.KeepEx

open Equiv.Whole (ReachL)
open Equiv.Whole.ArgvStrShapeExamples (nthCfg reachL_of_nthCfg)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ExamplesRunF3 (F3_store_loadM)

/-- A configuration whose next step continues and grows the block count, as a Boolean. -/
def growsB (m : Module) (o : Orc) : Option MCfg → Bool
  | some x => match machineT {} m o x with
    | .ret _ (.inl x') => decide (x.2.mem.blocks.size < x'.2.mem.blocks.size)
    | _ => false
  | none => false

theorem of_growsB {m : Module} {o : Orc} {ox : Option MCfg} (h : growsB m o ox = true) :
    ∃ x x' l, ox = some x ∧ machineT {} m o x = .ret l (.inl x') ∧
      x.2.mem.blocks.size < x'.2.mem.blocks.size := by
  unfold growsB at h
  split at h
  · rename_i x
    split at h
    · rename_i l x' hm
      exact ⟨x, x', l, rfl, hm, of_decide_eq_true h⟩
    · cases h
  · cases h

set_option maxRecDepth 100000 in
/-- `store_load.ll`'s second step (the `alloca`) adds a block. -/
theorem storeLoad_grows : growsB F3_store_loadM oM (nthCfg F3_store_loadM 0 (pure []) oM 1) = true := by
  decide +kernel

/-- **Instance**: a reached configuration of `store_load.ll` whose continuing step adds a block;
`addrSizeKept_machineT` holds at it. -/
theorem addrSizeKept_storeLoad : ∃ x x' l, ReachL F3_store_loadM 0 (pure []) oM x ∧
    machineT {} F3_store_loadM oM x = .ret l (.inl x') ∧
    x.2.mem.blocks.size < x'.2.mem.blocks.size ∧ AddrSizeKept x.2.mem x'.2.mem := by
  obtain ⟨x, x', l, hx, hm, hs⟩ := of_growsB storeLoad_grows
  exact ⟨x, x', l, reachL_of_nthCfg hx, hm, hs, Keep.addrSizeKept_machineT hm⟩

/-- A pair whose second memory has fewer blocks is not `AddrSizeKept`. -/
theorem not_addrSizeKept_of_lt {mm mm' : Mem} (h : mm'.blocks.size < mm.blocks.size) :
    ¬ AddrSizeKept mm mm' := fun hk => Nat.not_le_of_lt h hk.size_le

/-- **Mutation**: the step of `addrSizeKept_storeLoad` read backwards is not `AddrSizeKept`. -/
theorem not_addrSizeKept_storeLoad_rev : ∃ x x' l, ReachL F3_store_loadM 0 (pure []) oM x ∧
    machineT {} F3_store_loadM oM x = .ret l (.inl x') ∧ ¬ AddrSizeKept x'.2.mem x.2.mem := by
  obtain ⟨x, x', l, hx, hm, hs, -⟩ := addrSizeKept_storeLoad
  exact ⟨x, x', l, hx, hm, not_addrSizeKept_of_lt hs⟩

end Equiv.Whole.ArgvStrEq.KeepEx

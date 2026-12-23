import Equiv.Whole.RelF6
import Equiv.Whole.MemF6InitF6NullCEval
import Equiv.Sim.TermF4Edge
import Equiv.Whole.LiveBridgeF3

/-!
# The pairing clause of a constant operand (jump arm, proofs)

`WildPairsF6.WildPairV` pairs a Vellvm value with its LLVM2Lean value at `wild := true`. For a
**constant** operand (`ConstRel`: a literal, `null`, a global, or a constant expression over them,
`inttoptr` included) it holds without reading the environment: every pointer leaf of Vellvm's value
is `null`'s (`some []`) or a global's (`some [aid]`, `TermF4Edge.genv_global`), so none is the
wildcard, and LLVM2Lean's value has no `noprov` leaf (`MemF6InitF6NullCEval.constEval_noprov`), so
`RelF6.wildPairV_of_rel` applies. A leaf that comes from a local (`horg`'s third alternative) is
refuted by `opdPtrOkD` on a constant.

`wildPairV_const` is the constant arm of `TermStepF6RetW.wildPairV_ret`, stated on its own so that
the jump arm of `TermStepF6.termStep6` (at `wild := true`, the `WildPairs6` goal after the φs) can
discharge `WildPairsF6Jump.wildPairs6_jump`'s `hK` for a non-local φ operand. `horg` is
`TermStepF6.ptrOrigin_atomVal5`'s conclusion, kept as a premise because `TermStepF6` imports this
file. `wildPairV_constEval` takes the operand's evaluation instead of `valNoprov`.

Rule 6: the premise set is not vacuous (`wildPair_alloc`, `wildPair_noprovWild` in `WildPairsF6`),
and the `valNoprov` premise carries weight: `PtrRel.noprovNil`'s pair, `(a, some [])` against a
`noprov` value, meets every other premise and is not a pair (`WildPairsF6.not_wildPair_noprovNil`).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open LLVM2Lean.IR (Val Module Const)
open FVM (Orc)
open Equiv.Whole.RelF3 (dvPtrs valNoprov)
open Equiv.Corr (mentionsD opdPtrOkD ConstRel CorrWith FnWit VProg)
open Equiv.Bridge (ValRel MemMap)

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The pairing clause of a constant operand**: its pointer leaves are `null`'s or a global's
(`horg`; a leaf from a local is refuted by `opdPtrOkD`), none at the wildcard provenance, and its
LLVM2Lean value has no `noprov` leaf, so `RelF6.wildPairV_of_rel` applies. -/
theorem wildPairV_const {ws : List FnWit} {q : VProg} {m : Module} {μ : MemMap}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : LLVM2Lean.IR.St}
    {l : Vellvm.Semantics.Handlers.local_env} {dt : dtyp} {e : exp dtyp} {c : Const}
    {dv : dvalue} {w : Val}
    (hC : CorrWith ws q m) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hK : ConstRel m dt e c) (hp0 : opdPtrOkD (dt, e) = true)
    (hv : ValRel μ.ι dt dv w) (hnv : valNoprov w = false)
    (horg : ∀ p ∈ dvPtrs dv, p.2 = some [] ∨
      (∃ g gv, g ∈ Equiv.Corr.globNamesD q ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v') :
    WildPairV dv w := by
  refine Equiv.Whole.RelF6.wildPairV_of_rel hv (fun p hp => ?_) hnv
  rcases horg p hp with h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hym, -, -⟩
  · rw [h]; simp
  · obtain ⟨pv, hlk', addr, aid, -, -, -, rfl, -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hG hg
    rw [hlk'] at hlk; cases hlk
    simp [dvPtrs] at hp'; subst hp'; simp
  · exfalso
    simp only [opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp0
    rcases hp0 with (hpd | hloc) | ⟨hpf, -⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        revert hpd; unfold Equiv.Corr.ptrD; split <;> simp_all
      cases hK <;> simp [mentionsD] at hym
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
    · obtain ⟨t0, ht0, -⟩ := Equiv.Bridge.ValRel.hasTy hv
      exact (Equiv.Sim.InstrF3.noPtr_of_valRel hv ht0
        (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht0 hpf)).1 p
        (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)

/-- `wildPairV_const` from the constant's evaluation (`MemF6InitF6NullCEval.constEval_noprov`
gives `valNoprov w = false`). -/
theorem wildPairV_constEval [LLVM2Lean.IR.Who] {ws : List FnWit} {q : VProg} {m : Module}
    {μ : MemMap} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : LLVM2Lean.IR.St}
    {l : Vellvm.Semantics.Handlers.local_env} {dt : dtyp} {e : exp dtyp} {c : Const}
    {dv : dvalue} {w : Val} {o : Orc} {s₀ s₁ : LLVM2Lean.IR.St}
    (hC : CorrWith ws q m) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hK : ConstRel m dt e c) (hp0 : opdPtrOkD (dt, e) = true)
    (hv : ValRel μ.ι dt dv w)
    (hev : (Const.eval c : LLVM2Lean.IR.M Val).run o s₀ = .ret [] (.ok w, s₁))
    (horg : ∀ p ∈ dvPtrs dv, p.2 = some [] ∨
      (∃ g gv, g ∈ Equiv.Corr.globNamesD q ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v') :
    WildPairV dv w :=
  wildPairV_const hC hG hK hp0 hv
    (Equiv.Whole.MemF6InitF6NullCEval.constEval_noprov hK o s₀ [] w s₁ hev) horg

/-! ## Rule 6 -/

/-- **Mutation**: without `valNoprov`, `PtrRel.noprovNil`'s pair (`null`'s provenance against a
`noprov` value) is `ValRel`-related, has no wildcard leaf, and is not a pair. -/
example (ι : Equiv.Bridge.PtrMap) (a : Z) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool) :
    ValRel ι (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer (a, some [])))
      (.ptr (.noprov (BitVec.ofInt 64 a.toInt) res sole)) ∧
    ¬ WildPairV (.DVALUE_Base (.DVALUE_Pointer (a, some [])))
      (.ptr (.noprov (BitVec.ofInt 64 a.toInt) res sole)) := by
  refine ⟨.ptr _ _ (.noprovNil a res sole), ?_⟩
  simp [WildPairV, WildPair]

end Equiv.Whole.WildPairsF6

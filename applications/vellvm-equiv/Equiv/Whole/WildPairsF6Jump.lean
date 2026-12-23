import Equiv.Whole.WildPairsF6
import Equiv.Sim.TermF5
import Equiv.Sim.TermF4Edge
import Equiv.Sim.Term

/-!
# The pairing clause across a jump

`WildPairsF6.WildPairs6` pairs every in-scope local's Vellvm value with its LLVM2Lean slot at
`wild := true`. A jump (`TermF4Edge.JumpSrc`) keeps the inherited prefix of the scope and writes the
target's φ-nodes (`Sim.Term.EnvRel.jump`). `wildPairs6_jump` gives the clause at the target's scope:

* an inherited slot keeps its local and its value (the φ-ids are not in the prefix, `hN`);
* a φ-slot whose operand on the edge is a local `y` holds `y`'s slot (`JumpSrc`), and Vellvm's
  value is `y`'s (`atomValT5` of a local), so the source clause gives it;
* a φ-slot whose operand is not a local is the premise `hK` (a constant, a global or an aggregate
  literal), which the consumer discharges from the target's `EnvRel` (`RelF6.wildPairV_of_rel`).

Consumer: the jump arm of `TermStepF6` (the `WildPairs6` goal of the masked target scope at
`wild := true`). That file imports this one, so the φ
values enter as `TermStepF6.phiVals5_fst`'s and `phiVals5_getElem`'s conclusions (`hids`, `hget`),
not as `phiVals5 … = some vs`.

Rule 6, run evidence (not a discharge): the G8.vmem tap reaches a wildcard φ
operand only in the probes `g8_phi.ll` and `g8_phi2.ll`, with 0 `WildPair` failures there; its
`--mutate jump` control puts an aid-carrying `noprov` at the same φ-slot and fails, which is the
mutation side of the pair. The population (F6p/F6q) reaches no wildcard φ operand.
The resume/jump tap reads the clause at
every jump's block parameters (`phi|`): 0 fails, with the φ pointer leaves (none, `.noprov` stamped)
on g8_phi and g8_phi2 only (2 leaves), and none on F6p/F6q all-premise rows.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open LLVM2Lean.IR (Env Val)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Equiv.Sim.TermF5 (atomValT5)
open Equiv.Sim.TermF4Edge (JumpSrc)

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `atomValT5` of a local operand is the local's value. -/
theorem atomValT5_local (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (y : local_id) :
    atomValT5 l genv t (EXP_Ident (ID_Local y)) = Maps.lookup y l := by
  cases t <;> rfl

/-- **A jump keeps the pairing clause** at the target's scope (the inherited prefix `sc.take k`,
then the φ-ids): the inherited slots from `hW`, a φ fed by a local from `hW` at that local's level
(`JumpSrc`), any other φ from `hK`. -/
theorem wildPairs6_jump {sc : Equiv.Corr.Scope} {l : local_env} {ρ ρ' : Env} {src : block_id}
    {k : Nat} {phis : Equiv.Corr.VPhis} {vs : List (local_id × dvalue)}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hW : WildPairs6 sc l ρ) (hJ : JumpSrc sc ρ src k phis ρ')
    (hids : vs.map Prod.fst = Equiv.Corr.phiIds phis)
    (hget : ∀ (i : Nat) (x : local_id) fm (dt : dtyp) args md,
      phis[i]? = some ((x, Phi fm dt args), md) →
      ∃ e v, Vellvm.Utils.Assoc.assoc src args = some e ∧ vs[i]? = some (x, v) ∧
        atomValT5 l genv (some dt) e = some v)
    (hlen : sc.length = ρ.size)
    (hN : ((sc.take k).filterMap id ++ Equiv.Corr.phiIds phis).Nodup)
    (hK : ∀ (i : Nat) (x : local_id) fm (dt : dtyp) args md (e : exp dtyp) (v : dvalue) (w : Val),
      phis[i]? = some ((x, Phi fm dt args), md) → Vellvm.Utils.Assoc.assoc src args = some e →
      (∀ y, e ≠ EXP_Ident (ID_Local y)) → vs[i]? = some (x, v) →
      ρ'[min k ρ.size + i]? = some w → WildPairV v w) :
    WildPairs6 (sc.take k ++ (Equiv.Corr.phiIds phis).map some) (Equiv.Sim.VInstr.addAll l vs) ρ' := by
  obtain ⟨ws, rfl, hws, hloc⟩ := hJ
  have hnd : (vs.map Prod.fst).Nodup := hids ▸ (List.nodup_append.1 hN).2.1
  intro lvl x dv w hx hl hw
  rw [LLVM2Lean.IR.Env.getElem?_jump] at hw
  by_cases hlt : lvl < min k ρ.size
  · simp only [hlt, ↓reduceIte] at hw
    rw [List.getElem?_append_left (by simp; omega)] at hx
    have hxt := hx
    rw [List.getElem?_take_of_lt (by omega)] at hx
    have hxn : x ∉ vs.map Prod.fst := by
      rw [hids]
      intro hm
      have hx' : x ∈ (sc.take k).filterMap id :=
        List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hxt, rfl⟩
      exact (List.nodup_append.1 hN).2.2 x hx' x hm rfl
    rw [Equiv.Sim.Term.lookup_addAll_not _ _ _ hxn] at hl
    exact hW lvl x dv w hx hl hw
  · simp only [hlt, ↓reduceIte] at hw
    have hsc : (sc.take k).length = min k ρ.size := by simp [hlen]
    rw [List.getElem?_append_right (by omega), hsc, List.getElem?_map] at hx
    simp only [Option.map_eq_some_iff, Option.some.injEq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    generalize hi_def : lvl - min k ρ.size = i at hy hw
    have hlvl : lvl = min k ρ.size + i := by omega
    -- the φ-node at `i`
    obtain ⟨⟨⟨x', ph⟩, md⟩, hp⟩ : ∃ p, phis[i]? = some p := by
      have : i < phis.length := by
        have := (List.getElem?_eq_some_iff.1 hy).1
        simpa [Equiv.Corr.phiIds] using this
      exact ⟨phis[i], List.getElem?_eq_getElem this⟩
    have hx' : x' = y := by
      have : (Equiv.Corr.phiIds phis)[i]? = some x' := by
        simp [Equiv.Corr.phiIds, hp]
      rw [hy] at this; exact (Option.some.inj this).symm
    subst hx'
    obtain ⟨fm, dt, args⟩ := ph
    obtain ⟨e, v, he, hv, hev⟩ :=
      hget i x' fm dt args md hp
    have hlk : Maps.lookup x' (Equiv.Sim.VInstr.addAll l vs) = some v :=
      Equiv.Sim.Term.lookup_addAll_mem _ _ _ _ hnd (List.mem_of_getElem? hv)
    rw [hl] at hlk
    cases hlk
    by_cases hloc' : ∃ y, e = EXP_Ident (ID_Local y)
    · obtain ⟨y, rfl⟩ := hloc'
      obtain ⟨lv, hlv, hwl⟩ := hloc i x' fm dt args md y hp he
      rw [atomValT5_local] at hev
      rw [hwl] at hw
      exact hW lv y dv w hlv hev hw
    · have hne : ∀ y, e ≠ EXP_Ident (ID_Local y) := fun y h => hloc' ⟨y, h⟩
      refine hK i x' fm dt args md e dv w hp he hne hv ?_
      rw [LLVM2Lean.IR.Env.getElem?_jump]
      simp only [show ¬ (min k ρ.size + i < min k ρ.size) by omega, ↓reduceIte,
        show min k ρ.size + i - min k ρ.size = i by omega]
      exact hw

end Equiv.Whole.WildPairsF6

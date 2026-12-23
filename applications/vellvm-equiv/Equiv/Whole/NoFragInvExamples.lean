import Equiv.Sim.LocalsLive4Examples
import Equiv.Whole.RelF4

/-!
# `InvF4`'s `NoFrag4` conjunct and the entry premise `GlueF4.NoFragG`

On `argc_f4.ll`'s real zero-oracle `mainSetupL` run (`LocalsLive4Examples.argcRun`): `@g` is block 1
and `argv`'s array, block 5, holds `argv[0]`'s pointer fragments.

* instance `argc_noFragG`: the entry premise `NoFragG` holds at the entry state `sL`;
* instance `argc_noFrag4_entry`: with it, `@main`'s entry `NoFrag4` (no local yet,
  `RelF4.noFrag4_of_noFragG`) after `enterSt` (`RelF4.noFrag4_enterSt`), as `R_F4_main_entry0`
  builds it;
* mutation `argc_not_noFragG_copy`: the same state with argv's first fragment byte copied into
  `@g`'s block (what a `store ptr` into `@g`, which F4 excludes, would do) breaks `NoFragG`,
  so the premise is not vacuous.
-/

namespace Equiv.Whole.NoFragInvExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Local
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.LocalsLive4Examples
open Equiv.Sim.InstrF4Mem (NoFrag4)

/-- **Instance**: `NoFragG` at the argc run's entry state (`argc_noFrag4`'s first clause). -/
theorem argc_noFragG : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    Equiv.Whole.GlueF4.NoFragG sL := by
  obtain ⟨sL, hrun, hN⟩ := argc_noFrag4
  exact ⟨sL, hrun, fun b o q j as hf => (hN μ5 b o q j as hf).1⟩

/-- **Instance**: `@main`'s entry `NoFrag4`, as `R_F4_main_entry0` builds it from `NoFragG` (empty
locals, `enterSt`). -/
theorem argc_noFrag4_entry : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ∀ μ : Equiv.Bridge.MemMap, NoFrag4 μ
      (sL.setMem (haveI : Who := Who.main; enterSt {} 0 {} sL).mem) none
      (Maps.empty : local_env) := by
  obtain ⟨sL, hrun, hG⟩ := argc_noFragG
  refine ⟨sL, hrun, fun μ => ?_⟩
  letI : Who := Who.main
  exact Equiv.Whole.RelF4.noFrag4_enterSt
    (Equiv.Whole.RelF4.noFrag4_of_noFragG hG fun i v hv => by
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp))

/-- **Mutation**: copying argv's fragment byte (block 5, offset 0) into `@g`'s block 1 breaks
`NoFragG`. -/
theorem argc_not_noFragG_copy : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ Equiv.Whole.GlueF4.NoFragG (sL.setMem (sL.mem.writeBytes 1 0 [sL.mem.byteAt 5 0])) := by
  obtain ⟨pl, sL, hrun, -, hg, -, hb⟩ := argcRun
  refine ⟨sL, ⟨pl, hrun⟩, fun h => ?_⟩
  have hg0 : ∃ p, sL.addrs.globals[0]? = some p ∧ p.blk = 1 := by
    cases e : sL.addrs.globals.toList with
    | nil => rw [e] at hg; cases hg
    | cons p t =>
      rw [e] at hg
      simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hg
      refine ⟨p, ?_, hg.1⟩
      rw [← Array.getElem?_toList, e]; rfl
  obtain ⟨p, hp, hp1⟩ := hg0
  revert hb
  cases e : sL.mem.byteAt 5 0 with
  | frag q j as =>
    intro _
    exact h 1 0 q j as (by simp [StG.setMem, e]) 0 p (by simpa [StG.setMem] using hp) hp1
  | _ => intro hb; cases hb

end Equiv.Whole.NoFragInvExamples

import Equiv.Whole.NoFragInvExamples
import Equiv.Sim.NoFrag4Code
import Equiv.Sim.NoFrag4CodeExamples
import Equiv.Whole.RelF4Walk

/-!
# Rule 6 for `GlueF4.CalleeKeep4`

`CalleeKeep4` is `StepF3G`'s `keepG` at F4 and `InvF4`'s 5th conjunct. On `argc_f4.ll`'s real
zero-oracle `mainSetupL` run (`LocalsLive4Examples.argcRun`): `@g` is block 1 and `argv`'s array,
block 5, holds `argv[0]`'s pointer fragments.

* instance `argc_calleeKeep4_entry`: from the entry state `sL` to `@main`'s entry after `enterSt`,
  as `R_F4_main_entry0`/`R_F4_callee_entry` build `InvF4`'s conjunct (`RelF4.calleeKeep4_enterSt`);
* mutation `argc_not_calleeKeep4_frag`: a callee that creates a fragment byte, here argv's first
  fragment byte copied into `@g`'s block 1 (what a `store ptr` into `@g`, which F4 excludes, would
  do), breaks `CalleeKeep4`'s first clause, so a resume with `keepG := CalleeKeep4` is not vacuous;
* mutation `argc_not_calleeKeep4_hide`: a callee that hides `@g`'s block 1 (live, visible, `global`
  on this run) breaks the `GlobsKept` clause.

* instance `argc_noFrag4_resume4` and mutation `argc_not_noFrag4_resume_unmapped` for
  `RelF4.noFrag4_resume4` (the caller's `NoFrag4` across the callee's run): the mutation shows
  the `LocalsLive4` premise is needed (a caller leaf `μ` does not map, mapped by the callee to a
  block of fragment bytes).

`calleeKeep4_iff` pins `CalleeKeep4`'s inline first clause to `NoFrag4Code.NoNewFrag` (`Iff.rfl`),
against drift.

* `GlueF4.CalleeKeep4Os` is `StepF4`'s `keepG`:
  `CalleeKeep4` and the OS clause `s1.os.started = false → s2.os.started = false`, pinned by
  `calleeKeep4Os_iff` (`Iff.rfl`); `InvF4`'s 5th conjunct stays `CalleeKeep4`. Instance
  `calleeKeep4Os_refl`; mutation `not_calleeKeep4Os_start`: a callee that starts the OS (its state
  after the run has `started = true` from `started = false`) breaks the OS clause, so a resume with
  `keepG := CalleeKeep4Os` reads it. `CalleeKeepFrExamples.calleeKeep4Os_fr` puts both on the argc
  run's real setup state.
-/

namespace Equiv.Whole.CalleeKeepExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.LocalsLive4Examples

/-- `CalleeKeep4`'s first clause is `NoFrag4Code.NoNewFrag`, verbatim (`GlueF4` cannot import it). -/
theorem calleeKeep4_iff (s1 s2 : St) :
    Equiv.Whole.GlueF4.CalleeKeep4 s1 s2 ↔
      Equiv.Sim.NoFrag4Code.NoNewFrag s1.mem s2.mem ∧ s2.addrs.globals = s1.addrs.globals ∧
        Equiv.Whole.GlueF4.GlobsKept s1.mem s2.mem := Iff.rfl

/-- `CalleeKeep4Os` is `CalleeKeep4` and the OS clause, verbatim. -/
theorem calleeKeep4Os_iff (s1 s2 : St) :
    Equiv.Whole.GlueF4.CalleeKeep4Os s1 s2 ↔
      Equiv.Whole.GlueF4.CalleeKeep4 s1 s2 ∧ (s1.os.started = false → s2.os.started = false) :=
  Iff.rfl

/-- **Instance**: `CalleeKeep4` from the argc run's entry state to `@main`'s entry. -/
theorem argc_calleeKeep4_entry : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    Equiv.Whole.GlueF4.CalleeKeep4 sL
      (sL.setMem (haveI : Who := Who.main; enterSt {} 0 {} sL).mem) := by
  obtain ⟨sL, hrun, -⟩ := Equiv.Whole.NoFragInvExamples.argc_noFragG
  letI : Who := Who.main
  exact ⟨sL, hrun, Equiv.Whole.RelF4.calleeKeep4_enterSt⟩

/-- **Mutation**: a callee run ending with argv's fragment byte (block 5, offset 0) copied into
`@g`'s block 1 adds a fragment byte, so `CalleeKeep4` fails. -/
theorem argc_not_calleeKeep4_frag : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ Equiv.Whole.GlueF4.CalleeKeep4 sL (sL.setMem (sL.mem.writeBytes 1 0 [sL.mem.byteAt 5 0])) := by
  obtain ⟨sL, hrun, hG⟩ := Equiv.Whole.NoFragInvExamples.argc_noFragG
  obtain ⟨sL', hrun', hN⟩ := Equiv.Whole.NoFragInvExamples.argc_not_noFragG_copy
  -- both runs are the same deterministic run
  have he : sL' = sL := by
    obtain ⟨pl, h1⟩ := hrun; obtain ⟨pl', h2⟩ := hrun'
    rw [h1] at h2; injection h2 with _ h2; injection h2 with _ h3
    exact h3.symm
  subst he
  refine ⟨sL', hrun', fun hK => hN ?_⟩
  intro b o q j as hf g pl hg
  exact hG b o q j as (hK.1 b o q j as hf) g pl (by simpa [StG.setMem] using hg)

/-- **Mutation**: a callee run ending with `@g`'s block 1 hidden (what a callee that hid or freed a
global would leave) breaks `CalleeKeep4`'s `GlobsKept` clause: on the argc run block 1 is a live,
visible `global` block. -/
theorem argc_not_calleeKeep4_hide : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    ¬ Equiv.Whole.GlueF4.CalleeKeep4 sL
      (sL.setMem (sL.mem.modifyMeta 1 (fun k => { k with hidden := true }))) := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val _)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) &&
          (match s.mem.meta? 1 with
            | some k => decide (k.kind = .global) && decide (k.live = .alive) && !k.hidden
            | none => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hk⟩ := h
    refine ⟨s, ⟨p, heq⟩, fun hK => ?_⟩
    cases e : s.mem.meta? 1 with
    | none => rw [e] at hk; cases hk
    | some k =>
      rw [e] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
      obtain ⟨⟨hg, hl⟩, hh⟩ := hk
      obtain ⟨k', hk', -, -, hh'⟩ := hK.2.2 1 k e (.inl hg) hl hh
      have : (s.mem.modifyMeta 1 (fun k => { k with hidden := true })).meta? 1 = some { k with hidden := true } := by
        unfold Mem.modifyMeta Mem.meta? at *
        simp [Array.getElem?_modify, e]
      simp only [StG.setMem] at hk'
      rw [this] at hk'
      cases hk'
      simp at hh'
  · cases h

/-! ## The caller's resume (`RelF4.noFrag4_resume4`, ret pop) -/

open Equiv.Sim.InstrF4Mem (NoFrag4)
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `CalleeKeep4` is reflexive (a call whose callee changes nothing). -/
theorem calleeKeep4_refl (s : St) : Equiv.Whole.GlueF4.CalleeKeep4 s s :=
  ⟨fun _ _ _ _ _ h => h, rfl, Equiv.Whole.GlueF4.GlobsKept.refl _⟩

/-- **Instance**: `CalleeKeep4Os` is reflexive (a call whose callee changes nothing). -/
theorem calleeKeep4Os_refl (s : St) : Equiv.Whole.GlueF4.CalleeKeep4Os s s :=
  ⟨calleeKeep4_refl s, fun h => h⟩

/-- **Mutation**: a callee that starts the OS (state otherwise unchanged) from an unstarted one breaks
`CalleeKeep4Os`'s OS clause, though `CalleeKeep4` (memory and address table only) still holds. -/
theorem not_calleeKeep4Os_start (s : St) (hos : s.os.started = false) :
    Equiv.Whole.GlueF4.CalleeKeep4 s (s.setOs { s.os with started := true }) ∧
    ¬ Equiv.Whole.GlueF4.CalleeKeep4Os s (s.setOs { s.os with started := true }) :=
  ⟨calleeKeep4_refl s, fun h => by have := h.2 hos; simp [StG.setOs] at this⟩

/-- **Instance**: at the argc run's entry, `main`'s `NoFrag4` under `μ5` (argv's allocation mapped
to block 5) survives a resume (`CalleeKeep4`, `μ5 ≤ μ5`); `LocalsLive4` holds since `%argv` is
`ex`. -/
theorem argc_noFrag4_resume4 : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lA := by
  obtain ⟨sL, hrun, hN⟩ := argc_noFrag4
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ5 sL.mem (some argv) lA #[] :=
    ⟨fun x v hx hex => absurd (congrArg some (lA_lookup hx)).symm hex, fun w hw => by simp at hw⟩
  exact ⟨sL, hrun, Equiv.Whole.RelF4.noFrag4_resume4 (hN μ5) hLL (Equiv.Bridge.MemMap.Le.refl _)
    (calleeKeep4_refl sL)⟩

/-- The empty map. -/
def μ0 : Equiv.Bridge.MemMap :=
  ⟨⟨fun _ => none⟩, fun _ => 0, fun _ _ => false, fun _ => false⟩

theorem μ0_le_μ5 : μ0.Le μ5 :=
  ⟨fun _ _ h => by simp [μ0] at h, fun _ _ h => by simp [μ0] at h, rfl,
    fun _ h => by simp [μ0, Equiv.Bridge.VOnly] at h⟩

/-- **Mutation** (`LocalsLive4` is needed): a caller local `%p` holding `argv`'s pointer
`(8, [1])`, an allocation the caller's map `μ0` does not map (so `LocalsLive4` fails and `NoFrag4`
holds vacuously for it), with a callee whose `μ5` maps it to argv's block 5 of fragment bytes: the
callee keeps everything (`CalleeKeep4` reflexive), yet `NoFrag4` fails after the resume. -/
theorem argc_not_noFrag4_resume_unmapped : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ0 sL (some argv)
      (Maps.add Equiv.Sim.NoFrag4CodeExamples.p
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) lA) ∧
    Equiv.Whole.GlueF4.CalleeKeep4 sL sL ∧ μ0.Le μ5 ∧
    ¬ NoFrag4 μ5 sL (some argv)
      (Maps.add Equiv.Sim.NoFrag4CodeExamples.p
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) lA) := by
  obtain ⟨sL, hrun, -, hnot⟩ := Equiv.Sim.NoFrag4CodeExamples.argc_not_noFrag4_copy
  obtain ⟨sL', hrun', hN⟩ := argc_noFrag4
  have he : sL' = sL := by
    obtain ⟨pl, h1⟩ := hrun; obtain ⟨pl', h2⟩ := hrun'
    rw [h1] at h2; injection h2 with _ h2; injection h2 with _ h3
    exact h3.symm
  subst he
  refine ⟨sL', hrun', fun b o q j as hf => ⟨(hN μ0 b o q j as hf).1, ?_⟩, calleeKeep4_refl _,
    μ0_le_μ5, hnot⟩
  intro x v hx hex p hp addr aid base hpe hab
  simp [μ0] at hab

/-- **Instance** of `RelF4.noFrag4_resume4_of` (`call_step4_def`'s shape): the resume binds `%y` to
the call's integer result `1`; every local after it is an old one or the result. -/
theorem argc_noFrag4_resume4_of : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv)
      (Maps.add Equiv.Sim.NoFrag4CodeExamples.y (DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) lA) := by
  obtain ⟨sL, hrun, hN⟩ := argc_noFrag4
  have hLL : Equiv.Sim.LocalsLive4.LocalsLive4 μ5 sL.mem (some argv) lA #[] :=
    ⟨fun x v hx hex => absurd (congrArg some (lA_lookup hx)).symm hex, fun w hw => by simp at hw⟩
  refine ⟨sL, hrun, Equiv.Whole.RelF4.noFrag4_resume4_of (hN μ5) hLL (Equiv.Bridge.MemMap.Le.refl _)
    (calleeKeep4_refl sL) (v := DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) (by rfl) ?_⟩
  intro i u hi
  rw [Equiv.Sim.RMLaw.lookup_add] at hi
  split at hi
  · exact .inr (Option.some.inj hi).symm
  · exact .inl hi

end Equiv.Whole.CalleeKeepExamples

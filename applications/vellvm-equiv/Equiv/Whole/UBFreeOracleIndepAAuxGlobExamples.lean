import Equiv.Whole.UBFreeOracleIndepAAuxGlob
import Equiv.Whole.PutsF4Examples

/-!
# Rule 6 for `GlobOk` / `StartInv`

Part (1). Corpus program
`docs/hypotheses/f4-examples/putsglobal.ll` (`@s = global [3 x i8] c"hi\00"`, `puts(@s)` from
`i32 @main()`):

* **Instance, evaluated.** `setup_global` runs `mainSetupG` at the zero oracle in the kernel and
  checks the Boolean `startInvB` (sound for `StartInv`, `startInv_of_startInvB`) and that the
  address table has one global. `globOk_global` turns it into `GlobOk` of the reached state.
  `globStartCase_global` cross-checks that `globStartCase` applies there: the program is in
  `InSetting` (`inSetting_global`).
* **Mutations.** At the reached state, `@s`'s block made `.dead` (`not_globOk_dead`), or owned by a
  pushed memory frame (`not_globOk_frame`), fails `GlobOk`; `mutations_global` instantiates both.
* `akeeps_envStep_global`: `akeeps_envStep`'s `DeclsBuiltin` premise holds on this module
  (its `DeclsBuiltin` instances and mutation are `FragmentF4Examples`').

Part (2) covers `MemGlobKeep`/`GlobMemStep`'s instance and mutation for that Prop's
`GlobMemStep`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAuxGlobExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepAAux
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.PutsF4Examples (globalP globalM inF4_global corrP_global)

set_option autoImplicit false

/-! ## A decidable `StartInv` -/

/-- Block 0 and every global's block have a non-dead record, and there is no memory frame. -/
def startInvB (s : St) : Bool :=
  (0 :: s.addrs.globals.toList.map (·.blk)).all (fun b => match s.mem.meta? b with
    | some k => k.live != .dead
    | none => false) && s.mem.frames.isEmpty

theorem startInv_of_startInvB {s : St} (h : startInvB s = true) : StartInv s := by
  unfold startInvB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨hA, hF⟩ := h
  refine ⟨fun b hb => ?_, hF⟩
  have hm : b ∈ 0 :: s.addrs.globals.toList.map (·.blk) := by
    rcases hb with rfl | ⟨g, p, hp, rfl⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (List.mem_map.2 ⟨p, Array.mem_toList_iff.2 (Array.mem_of_getElem? hp), rfl⟩)
  have := hA b hm
  split at this
  · rename_i k hk
    exact ⟨k, hk, by simpa using this⟩
  · cases this

/-! ## The program -/

/-- `putsglobal.ll`'s `@main`, `i32 ()`. -/
def gFn : Func := globalM.funcs[0]'(by decide +kernel)

theorem gFn_get : globalM.funcs[0]? = some gFn := Array.getElem?_eq_getElem _

theorem start_global : startL globalM "todo" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := gFn) (by decide +kernel) gFn_get (by decide +kernel)

theorem setting_global : UBFreeF4.Setting globalP globalM "todo" :=
  ⟨inF4_global, by decide +kernel, corrP_global, by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_todo globalM⟩

theorem inSetting_global (o : Orc) (ho : LibOk globalM "todo" o) :
    InSetting globalM 0 (pure []) o :=
  ⟨globalP, "todo", setting_global, start_global, ho⟩

/-! ## Instance -/

/-- `true` when a set-up run returns with `startInvB` and an address table of one global. -/
def setupOk {E ε : Type} (r : T E (Except ε CallTarget × St)) : Bool :=
  match r with
  | .ret _ (.ok _, s) => startInvB s && s.addrs.globals.size == 1
  | _ => false

/-- The set-up of `putsglobal.ll` at the zero oracle (kernel-evaluated). -/
theorem setup_global :
    setupOk ((mainSetupG globalM 0 (pure [])).run Orc.zero St.init) = true := by
  decide +kernel

/-- **Instance.** The set-up returns a state with one global that satisfies `GlobOk`. -/
theorem globOk_global :
    ∃ l c s, (mainSetupG globalM 0 (pure [])).run Orc.zero St.init = .ret l (.ok c, s) ∧
      s.addrs.globals.size = 1 ∧ StartInv s ∧ GlobOk s := by
  have h := setup_global
  revert h
  unfold setupOk
  split
  · rename_i l c s hr
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hS := startInv_of_startInvB h.1
    exact ⟨l, c, s, hr, h.2, hS, hS.globOk⟩
  · intro h; cases h

/-- `globStartCase` applies to the same run. -/
theorem globStartCase_global :
    ∃ l c s, (mainSetupG globalM 0 (pure [])).run Orc.zero St.init = .ret l (.ok c, s) ∧
      GlobOk s := by
  obtain ⟨l, c, s, hr, -⟩ := globOk_global
  exact ⟨l, c, s, hr,
    globStartCase _ _ _ _ (inSetting_global _ (libOk_zero _ _)) l c s hr⟩

/-- `akeeps_envStep`'s premise holds on `putsglobal.ll`. -/
theorem akeeps_envStep_global (e : EnvFrame) :
    letI : Who := Who.main
    Fixes StG.addrs (envStep {} globalM e : M StepRes) :=
  akeeps_envStep {} (Equiv.Corr.declsBuiltin_of_corr corrP_global.1
    (Equiv.Corr.lower_F4 globalP inF4_global)) e

/-! ## Mutations -/

/-- **Mutation (dead).** A global's block made `.dead` fails `GlobOk`. -/
theorem not_globOk_dead {s : St} {g : Nat} {p : Ptr} (hg : s.addrs.globals[g]? = some p)
    (hl : p.blk < s.mem.blocks.size) : ¬ GlobOk (s.setMem (s.mem.setLive p.blk .dead)) := by
  intro h
  obtain ⟨⟨k, hk, hne⟩, -⟩ := h p.blk (Or.inr ⟨g, p, hg, rfl⟩)
  simp only [StG.setMem, Mem.setLive, Mem.modifyMeta, Mem.meta?, Array.getElem?_modify,
    Array.getElem?_eq_getElem hl, Option.map_some, ite_true, Option.some.injEq] at hk
  subst hk
  exact hne rfl

/-- **Mutation (frame).** A global's block owned by a memory frame fails `GlobOk`. -/
theorem not_globOk_frame {s : St} {g : Nat} {p : Ptr} (hg : s.addrs.globals[g]? = some p) :
    ¬ GlobOk (s.setMem { s.mem with frames := { usedAt := 0, blks := [p.blk] } :: s.mem.frames }) :=
  fun h => (h p.blk (Or.inr ⟨g, p, hg, rfl⟩)).2 _ List.mem_cons_self List.mem_cons_self

/-- Both mutations at `putsglobal.ll`'s reached state, at `@s`. -/
theorem mutations_global :
    ∃ l c s p, (mainSetupG globalM 0 (pure [])).run Orc.zero St.init = .ret l (.ok c, s) ∧
      GlobOk s ∧ s.addrs.globals[0]? = some p ∧
      ¬ GlobOk (s.setMem (s.mem.setLive p.blk .dead)) ∧
      ¬ GlobOk (s.setMem
        { s.mem with frames := { usedAt := 0, blks := [p.blk] } :: s.mem.frames }) := by
  obtain ⟨l, c, s, hr, h1, -, hG⟩ := globOk_global
  have h0 : 0 < s.addrs.globals.size := by omega
  have hg : s.addrs.globals[0]? = some s.addrs.globals[0] := Array.getElem?_eq_getElem h0
  obtain ⟨⟨k, hk, -⟩, -⟩ := hG _ (Or.inr ⟨0, _, hg, rfl⟩)
  have hl : s.addrs.globals[0].blk < s.mem.blocks.size := by
    simp only [Mem.meta?] at hk
    exact (Array.getElem?_eq_some_iff.1 hk).1
  exact ⟨l, c, s, _, hr, hG, hg, not_globOk_dead hg hl, not_globOk_frame hg⟩

end Equiv.Whole.UBFreeOracleIndepAAuxGlobExamples

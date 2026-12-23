import Equiv.Whole.ArgvStrLowNewRestTerm
import Equiv.Whole.ArgvStrLowNewWfExamples
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples
import Equiv.Whole.MemPtrsEntryF6Examples
import Equiv.Whole.F6Corpus

/-!
# Rule 6 for `sizeTermArm`

`sizeTermArm : SizeTermArmStmt` (`ArgvStrLowNewRestTerm`).

* **Instance** (`sizeTerm_mainargs`): the corpus program `mainargs.ll` (`ret i32 %argc`, an F6
  program: `inF6_mainargs`, `corrP_mainargs`). Its `"todo"` run at `oracleOf6`'s shape
  `ArgvStrSimExamples.oM` reaches, one machine step after the set-up (`ReachL`, `reachL_stepsL`),
  `@main`'s frame at its only block's terminator (`pc = 0`, the block has no instruction). The memory
  there is well-formed (`wf_start6`, then `init`'s `wfK`) and has five blocks. `fnStep` returns there
  (kernel evaluation), and `sizeTermArm`, with every premise discharged, bounds the block count of the
  returned state.
* **Mutation** (`not_sizeAnyPc`, `sizeGrows_dangle_load`): drop the premise `b.insts[fr.pc]? =
  none`. At the same reached memory, the F6 corpus program `dangle_load.ll` (`inF6_dangle_load`,
  `corrP_dangle_load`) steps its `@main`'s head instruction `alloca ptr`, and the block count grows
  (`growsAt`, kernel evaluation). So the statement without its terminator premise
  (`SizeAnyPcStmt`) is false.

**Status:** proved; kernel evaluation only (`decide +kernel`), no `native_decide`, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.TermSizeEx

open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrEq.LockEx (start? reach_start)
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ExamplesRunF1 (mainargsM mainargsP corrP_mainargs)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.UBFreeOracleIndepAReach (machineT_inl run_map_ok)
open Equiv.Whole.F6Corpus (dangle_loadP dangle_loadM inF6_dangle_load corrP_dangle_load)

/-- `mainargs.ll`'s `"todo"` run at `oM`, one machine step after the set-up. -/
def x1? : Option MCfg := (start? mainargsM "todo" oM).bind (stepsL mainargsM oM 1)

/-- The function frame of a configuration, if any. -/
def frOf : MCfg → Option FnFrame
  | (.exec (.fn fr) _, _) => some fr
  | _ => none

/-- A run that returns. -/
def retOk {α : Type} : T Event (Except Outcome α × St) → Bool
  | .ret _ (.ok _, _) => true
  | _ => false

theorem retOk_sound {α : Type} {t : T Event (Except Outcome α × St)} (h : retOk t = true) :
    ∃ l y s', t = .ret l (.ok y, s') := by
  unfold retOk at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · cases h

/-- `mainargs.ll`'s `@main` and its only block. -/
def fnM : Func := mainargsM.funcs[0]'(by decide +kernel)
def bM : Block := fnM.blocks[0]'(by decide +kernel)

theorem fnM_get : mainargsM.funcs[0]? = some fnM := Array.getElem?_eq_getElem _
theorem bM_get : fnM.blocks[0]? = some bM := Array.getElem?_eq_getElem _
/-- The block has no instruction: `pc = 0` is its terminator (`ret i32 %argc`). -/
theorem bM_term : bM.insts[0]? = none := by decide +kernel

/-- The reached configuration is `@main`'s frame at block 0, `pc = 0`, its memory has five blocks,
and `fnStep` returns there. -/
theorem x1_facts : x1?.all (fun x => (match frOf x with
    | some fr => fr.fn == 0 && fr.blk == 0 && fr.pc == 0 &&
        retOk ((letI : Who := Who.main; (fnStep {} mainargsM fr : M StepRes)).run oM x.2)
    | none => false) && x.2.mem.blocks.size == 5) = true := by
  decide +kernel

/-- One machine step from a `.call` configuration keeps `Mem.Wf` (`init`'s `wfK`, as in
`wf_reach6`'s call arm). -/
theorem wf_step_call {m : Module} {o : Orc} {cc : CallTarget} {st : List CallFrame} {s : St}
    {x' : MCfg} {l : List Event} (hw : s.mem.Wf)
    (h : machineT {} m o (.call cc st, s) = .ret l (.inl x')) : x'.2.mem.Wf := by
  letI : Who := Who.main
  have h := machineT_inl h
  obtain ⟨fr, h1, -⟩ := run_map_ok h
  change (init {} m cc : M CallFrame).run _ s = _ at h1
  have := ((viewK_init (w := Who.main) {} m cc).wfK).run (o := o) (s := s) hw
  rw [h1] at this
  exact this

/-- The start configuration of a returning set-up is a `.call`. -/
theorem start?_call {m : Module} {file : String} {o : Orc} {x : MCfg}
    (h : start? m file o = some x) : ∃ cc st, x.1 = .call cc st := by
  unfold start? at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

/-- `x1?`'s configuration is `ReachL`-reached and well-formed (`wf_start6`, then `init`'s `wfK`). -/
theorem reached_of_x1 {x : MCfg} (hx1 : x1? = some x) :
    ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ x.2.mem.Wf := by
  unfold x1? at hx1
  cases h0 : start? mainargsM "todo" oM with
  | none => rw [h0] at hx1; cases hx1
  | some x0 =>
    rw [h0] at hx1
    have h1 : stepsL mainargsM oM 1 x0 = some x := hx1
    refine ⟨reachL_stepsL 1 (reach_start h0) h1, ?_⟩
    obtain ⟨l0, c0, hr⟩ := Equiv.Whole.ArgvStrEq.WfEx.run_of_start? h0
    have hw0 : x0.2.mem.Wf := wf_start6 hr
    obtain ⟨cc, st, hc⟩ := start?_call h0
    obtain ⟨c, s⟩ := x0
    simp only at hc hw0
    subst hc
    unfold stepsL at h1
    split at h1
    · rename_i l x' hs
      simp only [stepsL] at h1
      cases h1
      exact wf_step_call hw0 hs
    · cases h1

theorem x1_some : ∃ x, x1? = some x := by
  cases h : x1? with
  | none => exact absurd h (by decide +kernel)
  | some x => exact ⟨x, rfl⟩

/-- **Instance**: at a reached configuration of `mainargs.ll`'s `"todo"` run (`@main`'s frame at
its block's terminator, a well-formed memory with five blocks), `fnStep` returns, and `sizeTermArm`
(every premise discharged: `inF6_mainargs`, `corrP_mainargs`, the frame's function and block, the
terminator position, `Mem.Wf`) bounds the returned block count. -/
theorem sizeTerm_mainargs : ∃ x fr st, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧
    x.1 = .exec (.fn fr) st ∧ x.2.mem.Wf ∧ x.2.mem.blocks.size = 5 ∧
    ∃ l y s', (letI : Who := Who.main; (fnStep {} mainargsM fr : M StepRes).run oM x.2) =
      .ret l (.ok y, s') ∧ s'.mem.blocks.size ≤ x.2.mem.blocks.size := by
  obtain ⟨x, hx1⟩ := x1_some
  obtain ⟨hx, hw⟩ := reached_of_x1 hx1
  have hb := x1_facts
  rw [hx1] at hb
  obtain ⟨c, s⟩ := x
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨hf, h5⟩ := hb
  cases c with
  | exec fr' st =>
    cases fr' with
    | fn fr =>
      simp only [frOf, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨hfn, hblk⟩, hpc⟩, hrun⟩ := hf
      obtain ⟨l, y, s', hr⟩ := retOk_sound hrun
      refine ⟨_, fr, st, hx, rfl, hw, h5, l, y, s', hr, ?_⟩
      exact sizeTermArm _ _ Equiv.Whole.MemPtrsEntryF6Examples.inF6_mainargs corrP_mainargs
        fr fnM bM (hfn ▸ fnM_get) (hblk ▸ bM_get) (hpc ▸ bM_term) oM s s' l y hw hr
    | env e => simp [frOf] at hf
  | call _ _ => simp [frOf] at hf
  | ret _ _ => simp [frOf] at hf

/-! ## Mutation: without the terminator premise -/

/-- `SizeTermArmStmt` without its premise `b.insts[fr.pc]? = none`: every `fnStep` of a module of
the setting, from a well-formed memory, adds no block. -/
def SizeAnyPcStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
    ∀ (fr : FnFrame) (o : Orc) (s s' : St) (l : List Event) (y : StepRes), s.mem.Wf →
      (letI : Who := Who.main; (fnStep {} m fr : M StepRes).run o s) = .ret l (.ok y, s') →
      s'.mem.blocks.size ≤ s.mem.blocks.size

/-- `dangle_load.ll`'s `@main` at its head instruction (`alloca ptr`). -/
def frD : FnFrame := { fn := 0, blk := 0, pc := 0, env := #[] }

/-- `frD` is not at a terminator: its head is an instruction. -/
theorem frD_inst : (dangle_loadM.funcs[frD.fn]?.bind (·.blocks[frD.blk]?)).map
    (·.insts[frD.pc]?.isSome) = some true := by decide +kernel

/-- The `alloca` step returns with more blocks than it started with. -/
def growsAt (s : St) : Bool :=
  match (letI : Who := Who.main; (fnStep {} dangle_loadM frD : M StepRes).run oM s) with
  | .ret _ (.ok _, s') => decide (s.mem.blocks.size < s'.mem.blocks.size)
  | _ => false

theorem x1_grows : x1?.all (fun x => growsAt x.2) = true := by decide +kernel

theorem growsAt_sound {s : St} (h : growsAt s = true) :
    ∃ l y s', (letI : Who := Who.main; (fnStep {} dangle_loadM frD : M StepRes).run oM s) =
      .ret l (.ok y, s') ∧ s.mem.blocks.size < s'.mem.blocks.size := by
  unfold growsAt at h
  split at h
  · next l y s' heq => exact ⟨l, y, s', heq, of_decide_eq_true h⟩
  · exact absurd h Bool.false_ne_true

/-- **Mutation at the reached memory**: at the reached well-formed memory of `sizeTerm_mainargs`
(`x1?`), the F6 program `dangle_load.ll`'s `alloca` step returns with more blocks. -/
theorem sizeGrows_dangle_load : ∃ x, ReachL mainargsM 0 (argcArgsL "todo") oM x ∧ x.2.mem.Wf ∧
    ∃ l y s', (letI : Who := Who.main; (fnStep {} dangle_loadM frD : M StepRes).run oM x.2) =
      .ret l (.ok y, s') ∧ x.2.mem.blocks.size < s'.mem.blocks.size := by
  obtain ⟨x, hx1⟩ := x1_some
  obtain ⟨hx, hw⟩ := reached_of_x1 hx1
  have hg := x1_grows
  rw [hx1] at hg
  exact ⟨x, hx, hw, growsAt_sound hg⟩

/-- **Mutation**: `SizeTermArmStmt` without its terminator premise is false. -/
theorem not_sizeAnyPc : ¬ SizeAnyPcStmt := by
  intro h
  obtain ⟨x, -, hw, l, y, s', hr, hlt⟩ := sizeGrows_dangle_load
  have := h _ _ inF6_dangle_load corrP_dangle_load frD oM x.2 s' l y hw hr
  omega

end Equiv.Whole.ArgvStrEq.TermSizeEx

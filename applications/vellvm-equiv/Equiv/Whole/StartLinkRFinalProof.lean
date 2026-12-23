import Equiv.Whole.StartLinkRFinalRetNoPtr
import Equiv.Whole.UBFreeOracleIndepAEnvFacts

/-!
# Proofs (startlink)

Proofs of the statements in `StartLinkRFinal.lean`:

- `finish_renRet : finish_renRet_stmt`;
- `runLinked_from_main : silent_iter_stmt → runLinked_from_main_stmt`;
- `sameRun_of_rel_ret : silent_iter_stmt → epilogueRet_stmt → epilogueUnwind_stmt →
  sameRun_of_rel_ret_stmt`.

The statements `StartLinkPrologue.silent_iter_stmt`, `epilogueRet_stmt` and
`epilogueUnwind_stmt` are **named hypotheses** here; the assembly discharges them with
`StartLinkPrologue`'s theorems (one proof of each).

Route for `sameRun_of_rel_ret`:
- the unlinked `.ret r rootStack` returns an `.int` (`retNoPtr_reach`), so `r' = renRet ren r = r`;
- the linked frames end with the start frame (`MemRen.frames`), so `popFrame` succeeds;
- the linked epilogue (2 silent steps for `.ret`, 1 for `.unwind`) reaches `.ret r rootStack`;
- from `.ret _ rootStack` both sides halt with no event: `EnvFrame.resume` with `exit := some .main`,
  then `exitStep` with no atexit handler (`handlers_reach'` on the unlinked side, `StRen.atexit` on the
  linked side). Both `Exec.finish` results are equal, so `SameRun`'s `.ret` arm holds with trace `[]`.

`handlers_reach'` is `handlers_of_reach` under `DeclsBuiltin m` and `startL` only (no `InSetting`).
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf startDraws runLinked)

namespace Equiv.Whole.StartLinkRFinal
set_option autoImplicit false

/-! ## Machine facts -/

/-- Exit processing with no handler returns `main`'s value. -/
theorem exitStep_nil (m : Module) (o : Orc) (e : EnvFrame) (v : Val) (s : St)
    (hs : s.atexit.handlers = []) :
    (haveI : Who := Who.main; (exitStep m e (.ret v) : M StepRes)).run o s =
      .ret [] (.ok (.inr (.inl (.ret v))), s) := by
  letI : Who := Who.main
  unfold exitStep
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp only [T.ret_bind, T.prepend_nil, hs]
  rfl

/-- **The start frame's exit, a returned value, no handler**: 3 steps to the result. -/
theorem iter_root_ret (m : Module) (o : Orc) (v : Val) (s : St) (hs : s.atexit.handlers = []) :
    FVM.iter (machineT {} m o) (.ret (.ret v) rootStack, s) =
      .ret [] (.ok (.ret v), s.setAtexit { s.atexit with exiting := true }) := by
  have h1 : machineT {} m o (.ret (.ret v) rootStack, s) =
      .ret [] (.inl (.exec (.env { EnvFrame.start with exit := some (.ret v) }) [],
        s.setAtexit { s.atexit with exiting := true })) := rfl
  have h2 : machineT {} m o (.exec (.env { EnvFrame.start with exit := some (.ret v) }) [],
      s.setAtexit { s.atexit with exiting := true }) =
      .ret [] (.inl (.ret (.ret v) [], s.setAtexit { s.atexit with exiting := true })) := by
    unfold machineT SemM.cstep
    simp only [mstep_exec, sem, envStep]
    rw [SemM.run_map, exitStep_nil m o _ v _ (by simpa [StG.setAtexit] using hs)]
    rfl
  have h3 : machineT {} m o (.ret (.ret v) [], s.setAtexit { s.atexit with exiting := true }) =
      .ret [] (.inr (.ok (.ret v), s.setAtexit { s.atexit with exiting := true })) := rfl
  rw [FVM.iter_unfold, h1, T.ret_bind, T.prepend_nil, kont_inl,
    FVM.iter_unfold, h2, T.ret_bind, T.prepend_nil, kont_inl,
    FVM.iter_unfold, h3, T.ret_bind, T.prepend_nil]
  rfl

/-- **An unwinding out of `main` through the start frame terminates**, as `std::terminate` does:
signal 6, then a trap, with no state change (llvm2lean 0.4.1, `EnvFrame.resume`). -/
theorem iter_root_unwind (m : Module) (o : Orc) (e : Val) (s : St) :
    FVM.iter (machineT {} m o) (.ret (.unwind e) rootStack, s) =
      .ret [.signaled 6] (.error .trap, s) := by
  rw [FVM.iter_unfold]
  rfl

/-- An integer is a plain value (no attribute changes it). -/
theorem plainVS_int (o : Orc) (s : St) (w : Nat) (b : PVal w) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s (.int w b)) := by
  letI : Who := Who.main
  refine Equiv.Sim.CallF3.plainVS_of_plainV ?_
  intro what _
  unfold checkAttrsAll
  cases b <;>
  · simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
      ValMd.applyLeaf]
    intro h; exact absurd rfl h

/-- **No exit handler along `ReachL`** (`UBFreeOracleIndepAEnvFacts.handlers_of_reach`'s
induction under `DeclsBuiltin` and `startL` only, so without `InSetting`). -/
theorem handlers_reach' {m : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (hdb : Equiv.Corr.DeclsBuiltin m) (hst : startL m file = some (f, args)) {x : MCfg}
    (hx : ReachL m f args o x) : x.2.atexit.handlers = [] := by
  open UBFreeOracleIndepAEnvFacts UBFreeOracleIndepAReach UBFreeOracleIndepAEnv
    UBFreeOracleIndepARoute UBFreeOracleIndepAFrame UBFreeOracleIndepAEnvCase in
  induction hx with
  | start h =>
    obtain ⟨fn, -, -, ha⟩ := UBFreeOracleIndepB.startL_inv hst
    have := (UBFreeOracleIndepB.setup_code m f ha).run (o := o) (s := St.init) rfl
    rw [h] at this
    simp only at this ⊢
    rw [this.2]; rfl
  | @step x x' l hx hm ih =>
    letI : Who := Who.main
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    have P := fun {α : Type} (x : M α) (hP : Preserves (fun s => s.atexit.handlers = []) x)
      {a : α} {l} (hr : x.run o s = .ret l (.ok a, s')) => Preserves.ok hP ih hr
    match c, h with
    | .call cc st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_init {} m cc) (fun a => a.handlers = [])) h1
    | .exec (.fn fr) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnStep {} m fr) (fun a => a.handlers = [])) h1
    | .exec (.env e) st, h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (UBFreeVCNoHandlers.envStep_noHandlersLib {} hdb e) h1
    | .ret r [], h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])) h1
    | .ret r (.env e :: st), h =>
      obtain ⟨_, h1, -⟩ := run_map_ok h
      exact P _ (envResume_noHandlers e r) h1

/-! ## `finish_renRet_stmt` -/

theorem finish_renRet : finish_renRet_stmt := by
  intro ren a a' s s' hN ha
  subst ha
  rcases a with e | r
  · rfl
  · rcases r with v | e
    · obtain ⟨w, b, rfl⟩ := hN _ rfl
      simp [Except.map, renRet, renVal_int, Exec.finish]
    · rfl

/-! ## `runLinked_from_main_stmt` -/

theorem runLinked_from_main (hSI : StartLinkPrologue.silent_iter_stmt) :
    runLinked_from_main_stmt := by
  intro m lm file o c1 s1 N xL hset hsil
  unfold runLinked runSetup
  rw [SemM.run_bind, hset, T.ret_bind, T.prepend_nil]
  dsimp only
  unfold FVM.runM
  rw [SemM.run_iter]
  exact congrArg _ (hSI _ _ N _ _ hsil)

/-! ## `sameRun_of_rel_ret_stmt` -/

/-- `poppedSt` keeps the exit state. -/
theorem poppedSt_atexit (s : St) (mem' : Mem) :
    (StartLinkPrologue.poppedSt s mem').atexit = s.atexit := rfl

/-- A memory with a frame pops. -/
theorem popFrame_ok_of_ne {mm : Mem} (h : mm.frames ≠ []) : ∃ mem', mm.popFrame = .ok mem' := by
  unfold Mem.popFrame
  cases hf : mm.frames with
  | nil => exact absurd hf h
  | cons fr frs => exact ⟨_, rfl⟩

/-- From the two epilogue statements in `StartLinkPrologue` (named hypotheses). -/
theorem sameRun_of_rel_ret (hSI : StartLinkPrologue.silent_iter_stmt) (hER : StartLinkPrologue.epilogueRet_stmt)
    (hEU : StartLinkPrologue.epilogueUnwind_stmt) : sameRun_of_rel_ret_stmt := by
  intro p m lm file f args o hp hi hc _hR4 _hF _hG _hrf _hl hst _hlib δ Z sf r r' sU sL hsusp
    hpair hrel
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp)
  have hhU : sU.atexit.handlers = [] := handlers_reach' hdb hst hpair.1
  have hhL : sL.atexit.handlers = [] := by
    rw [hrel.st.atexit]; simp [hhU]
  obtain ⟨hr', -⟩ := hrel.cfg
  obtain ⟨sf0, -, -, hfr⟩ := hrel.st.mem.frames
  obtain ⟨mem', hpop⟩ : ∃ mem', sL.mem.popFrame = .ok mem' :=
    popFrame_ok_of_ne (by rw [hfr]; simp)
  have hN := retNoPtr_reach p m file f args _ hp hi hc hst r sU hpair.1
  have hhP : (StartLinkPrologue.poppedSt sL mem').atexit.handlers = [] := by
    rw [poppedSt_atexit]; exact hhL
  left
  rcases r with v | e
  · obtain ⟨w, b, rfl⟩ := hN _ rfl
    have hr'' : r' = .ret (.int w b) := by rw [hr']; simp [renRet, renVal_int]
    subst hr''
    have hsil := hER lm (withStart (startOf m lm file) o) sf (.int w b) sL mem' hsusp
      (plainVS_int _ sL w b) hpop
    rw [hSI _ _ 2 _ _ hsil, iter_root_ret _ _ _ _ hhP, iter_root_ret _ _ _ _ hhU]
    exact ⟨[], _, _, rfl, rfl, rfl⟩
  · have hr'' : r' = .unwind (renVal (Cut.ofLink m lm).ren e) := hr'
    subst hr''
    have hsil := hEU lm (withStart (startOf m lm file) o) sf (renVal (Cut.ofLink m lm).ren e) sL mem' hsusp hpop
    rw [hSI _ _ 1 _ _ hsil, iter_root_unwind, iter_root_unwind]
    exact ⟨_, _, _, rfl, rfl, rfl⟩

/-- `runLinked_from_main` closed: `silent_iter` is proved in `StartLinkPrologue`. -/
theorem runLinked_from_main' : runLinked_from_main_stmt :=
  runLinked_from_main StartLinkPrologue.silent_iter

/-- The three epilogue statements are proved in `StartLinkPrologue`. -/
theorem sameRun_of_rel_ret' : sameRun_of_rel_ret_stmt :=
  sameRun_of_rel_ret StartLinkPrologue.silent_iter StartLinkPrologue.epilogueRet
    StartLinkPrologue.epilogueUnwind

end Equiv.Whole.StartLinkRFinal

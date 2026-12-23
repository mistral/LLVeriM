import Equiv.Whole.StartLinkLockNoPtr
import Equiv.Whole.StartLinkObsPrepend
import Equiv.Whole.StartLinkRFinalProof
import Equiv.Whole.StartLinkRelOrc
import Equiv.Whole.StartLinkRInitAF
import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkC4

/-!
# The start link's composition under option (4)

**Not a proof of `StartLink.startLink_stmt`.** `startLink_of_pieces` derives the
`startLink_stmt` (StartLink.lean:189) from the open pieces bundled in `Pieces`. Until every field of
`Pieces` is proved, nothing here proves the start-link result.

**The open pieces (`Pieces`): exactly six `Prop`s, as stated on the base.**
* `stepSim_stmt .mem`: the class-level wrapper `StartLinkStepMem.stepSim_mem_of_cases`
  (StartLinkStepMem.lean:234). Inside it are the
  `MemCase` arms QAlloca/QLoad/QStore/QIntr and RoomU (Hyp + ArgcFileOk). FramesU and ExtraBound are
  discharged inside.
* `stepSim_stmt .ctl`, `.call` and `.ret`: the c4/optnone arms and TopNPReachU are
  inside.
* `stepSim_stmt .env`: `StartLinkStepEnv.stepSim_env_of_cases`. FreeOff0U, MallocRoomU
  and the kit Props are inside.
* `StartLinkRInitAF.rel_init_stmt`: the address-free `memRen_argv` (proved,
  `StartLinkRInitArgvAF`), MemInit and `orcRel_ofLink` are inside.

Each piece takes `GlueF3.ArgcFileOk m file` from `startLink_stmt`'s premise (h), never as a fresh
binder. The facts (S1/S2 transfer, `placedU`/`placedL`), ExtraBound and `errno_step` are
consumed inside the class instances, not here.

**Proved inputs used here.**
* `StartLinkRefusal.refusal_none_of_F6fr`, `StartLinkC4.linkOk` and `StartLinkInit.linkedInit_noOom`.
* `StartLinkRel.orcRel_ofLink`. The witness oracle is `o' := o` itself (address-free).
* `StartLinkLock.lockstep_retNoPtr`.
* `StartLinkRFinal.sameRun_of_rel_ret'`, `runLinked_from_main'` and `finish_renRet`.
* `StartLinkObsDiv.sameRun_prepend`, `obsSame_of_sameRun` and `obsSame_symm`.

**Route.**
1. R-init relates the unlinked call of `main` (`.call cU rootStack`) to the linked configuration
   `xL` that the start prologue's `N` silent steps reach.
2. The lock-step loop then either halts inside `main`, with the result renamed and no pointer (so
   `Exec.finish` equalises them), or diverges with one stream.
3. Otherwise it exits `main` after common events `l`. There `¬ InMain` and `StackRel` force the
   pair `.ret r rootStack` / `.ret r' (.fn sf :: rootStack)`, which is R-final's input.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Fragment
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf runLinked startLink_stmt startLinkCore_stmt)

namespace Equiv.Whole.StartLinkCompose
set_option autoImplicit false

/-- **The open pieces of the start-link result under option (4)** (module docstring): the five
class-level step simulations and R-init. -/
structure Pieces : Prop where
  mem : stepSim_stmt .mem
  ctl : stepSim_stmt .ctl
  call : stepSim_stmt .call
  ret : stepSim_stmt .ret
  env : stepSim_stmt .env
  relInit : StartLinkRInitAF.rel_init_stmt

/-- Every class, from the pieces. -/
theorem Pieces.stepSim (h : Pieces) : ∀ cls, stepSim_stmt cls
  | .mem => h.mem
  | .ctl => h.ctl
  | .call => h.call
  | .ret => h.ret
  | .env => h.env

/-- The linked set-up returns with no event (`linkedInit_noOom`, then `mainSetupG`'s `pure`). -/
theorem linkedSetup_ok {p : Prog} {m lm : Module} {o : Orc} (hp : InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∃ c1 s1, (mainSetupG lm (Start.startFn lm) (pure [])).run o St.init = .ret [] (.ok c1, s1) := by
  letI : Who := Who.main
  obtain ⟨s, hs⟩ := StartLinkInit.linkedInit_noOom p m lm o hp hc hl
  refine ⟨⟨.fn (Start.startFn lm), [], [], {}⟩, s, ?_⟩
  unfold mainSetupG
  rw [SemM.run_bind, hs]
  simp

/-- `runL` is `Exec.finish` of the machine from `main`'s call, after a set-up with no event. -/
theorem runL_from_call {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cU : CallTarget}
    {sU : St} (h : (mainSetupG m f args).run o St.init = .ret [] (.ok cU, sU)) :
    runL m f args o = Exec.finish <$> FVM.iter (machineT {} m o) (.call cU rootStack, sU) := by
  unfold runL runSetup
  rw [SemM.run_bind, h, T.ret_bind, T.prepend_nil]
  dsimp only
  unfold FVM.runM
  rw [SemM.run_iter]
  rfl

/-- **The exit pair is R-final's input**: a `Rel`-related pair outside `main` is `main`'s return
into the start frame, renamed onto the suspended start frame. -/
theorem exit_shape {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {startFn : FnId}
    {sf : FnFrame} {xU xL : MState CallTarget CallFrame Ret} {tU tL : St}
    (hn : ¬ InMain (xU, tU)) (hR : Rel c k δ Z startFn sf (xU, tU) (xL, tL)) :
    ∃ r r', xU = .ret r rootStack ∧ xL = .ret r' (.fn sf :: rootStack) := by
  have hc : MRel c.ren sf xU xL := hR.cfg
  cases xU with
  | call _ _ => exact (hn trivial).elim
  | exec fr st =>
    cases xL with
    | exec _ _ =>
      obtain ⟨-, pre, h1, -⟩ := hc
      have : st = [] := by simpa [InMain] using hn
      subst this
      simp [rootStack] at h1
    | call _ _ => exact hc.elim
    | ret _ _ => exact hc.elim
  | ret r st =>
    cases xL with
    | ret r' st' =>
      obtain ⟨-, pre, h1, h2⟩ := hc
      have hl : ¬ 1 < st.length := by simpa [InMain] using hn
      subst h1 h2
      cases pre with
      | nil => exact ⟨r, r', rfl, rfl⟩
      | cons _ _ => simp [rootStack] at hl
    | call _ _ => exact hc.elim
    | exec _ _ => exact hc.elim

/-- `Exec.finish` after a common prefix. -/
theorem finish_prepend (l : List Event) (t : T Event MEnd) :
    Exec.finish <$> T.prepend l t = T.prepend l (Exec.finish <$> t) :=
  GlueF4.G3.map_prepend _ l t

/-- **The start-link result from its open pieces** (module docstring). Not a proof of
`startLink_stmt` until every field of `Pieces` is proved. -/
theorem startLink_of_pieces (hP : Pieces) : startLink_stmt := by
  refine StartLink.startLink_of_core ?_ StartLinkRefusal.refusal_none_of_F6fr
  intro p m file hp hi hc hrun hf hg ha href
  obtain ⟨⟨lm, hl⟩, f, args, hst⟩ := StartLinkC4.linkOk p m file hp hi hc hrun hf hg ha href
  refine ⟨lm, f, args, hl, hst, fun o hlib => ⟨o, hlib, ?_⟩⟩
  obtain ⟨c1, s1, hset⟩ := linkedSetup_ok (o := withStart (startOf m lm file) o) hp hc hl
  obtain ⟨-, cU, sU, hsetU, N, xL, δ, Z, sf, hsil, hsusp, hpair, hrel⟩ :=
    hP.relInit p m lm file f args o hp hi hc hrun hf hg ha href hl hst hlib _ c1 s1 hset
  rw [StartLinkRFinal.runLinked_from_main' m lm file o c1 s1 N xL hset hsil, runL_from_call hsetU]
  refine StartLinkObsDiv.obsSame_symm _ _ (StartLinkObsDiv.obsSame_of_sameRun _ _ ?_)
  have hS : ∀ cls, StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm)
      (Off.ofLink m lm file) (Start.startFn lm)
      (ReachPair m lm f args o (withStart (startOf m lm file) o)) cls :=
    fun cls => hP.stepSim cls p m lm file f args o hp hi hc hrun hf hg ha href hl hst hlib
  have hO := orcRel_ofLink p m lm file o hp hc hl
  have hPk : ∀ xU xL yU yL l, ReachPair m lm f args o (withStart (startOf m lm file) o) xU xL →
      machineT {} m o xU = .ret l (.inl yU) →
      machineT {} lm (withStart (startOf m lm file) o) xL = .ret l (.inl yL) →
      ReachPair m lm f args o (withStart (startOf m lm file) o) yU yL :=
    fun _ _ _ _ _ hr h1 h2 => ⟨.step hr.1 h1, .step hr.2 h2⟩
  rcases StartLinkLock.lockstep_retNoPtr m lm o _ _ _ _ _ hS hO hPk δ Z sf _ xL hpair trivial
      hrel with ⟨l, a, a', h1, h2, ha, hN⟩ | ⟨l, Z', yU, yL, hn, hpy, hRy, h1, h2⟩ | ⟨s, h1, h2⟩
  · -- halt inside `main`
    rw [← StartLinkLock.loopT_eq, ← StartLinkLock.loopT_eq, h1, h2, T.map_ret, T.map_ret]
    refine .inl ⟨l, _, _, rfl, rfl, ?_⟩
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := a'
    exact (StartLinkRFinal.finish_renRet _ a1 b1 a2 b2 hN ha).symm
  · -- `main` returned: R-final after the common events
    obtain ⟨xU', tU⟩ := yU
    obtain ⟨xL', tL⟩ := yL
    obtain ⟨r, r', rfl, rfl⟩ := exit_shape hn hRy
    rw [← StartLinkLock.loopT_eq, ← StartLinkLock.loopT_eq, h1, h2, finish_prepend,
      finish_prepend, StartLinkLock.loopT_eq, StartLinkLock.loopT_eq]
    refine StartLinkObsDiv.sameRun_prepend l ?_
    exact StartLinkRFinal.sameRun_of_rel_ret' p m lm file f args o hp hi hc hrun hf hg href hl hst
      hlib δ Z' sf r r' tU tL hsusp hpy hRy
  · -- divergence with one stream
    rw [← StartLinkLock.loopT_eq, ← StartLinkLock.loopT_eq, h1, h2]
    simp only [GlueF4.G3.map_div']
    exact .inr ⟨s, s, rfl, rfl, fun k => ⟨k, rfl⟩, fun k => ⟨k, rfl⟩⟩

end Equiv.Whole.StartLinkCompose

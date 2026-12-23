import Equiv.Whole.StartLinkRetEnvResume
import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.StartLinkByteReadReach
/-!
# StartLink R, `.ret` class: the instance from its two arms

A configuration of class `.ret` is a result `.ret r st` being returned (`clsOf`). While `main` runs
(`InMain`: `1 < st.length`), `st = susp :: st'` with `st' ≠ []`, and the machine resumes `susp`
(`mstep`'s `.ret r (susp :: st)` arm, `retK st' <$> F.resume susp r`, Frame.lean:186). The resumed
frame is one of two kinds, so the class splits into two arms:

* **environment frame** (`EnvFrame.resume`): proved by
  `StartLinkRetEnvResume.stepSim_ret_env`. Its frame fact (`e.exit = some (.status w)`, so
  neither the start frame nor a callback) is a reach fact proved there (`exit_status_of_reach`).
* **function frame** (`fnResume`, Step.lean:1268): the named arm Prop `RetFnCase` below
  Its internal facts (the suspended frame's F4 shape `FrameF4`, `r ≠ .unwind`,
  the `tail` hide's memory law) are obligations of its proof, not premises here.

`stepSim_ret_of_fn : RetFnCase → stepSim_stmt .ret` is the class-level instance (the `Pieces.ret`
field of `StartLinkCompose`), as `StartLinkStepMem.stepSim_mem_of_cases`: the `stepSim_stmt` binders
build `Hyp`, and `ArgcFileOk` is `startLink_stmt`'s premise (h). `RetFnCase` receives the `PairEB`
form of the pair (`ExtraBound` is proved, `StartLinkExtra.extraBound_reach`), as `MemCase` does.
-/
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkStepMem
namespace Equiv.Whole.StartLinkStepRet
set_option autoImplicit false

/-- **The function-frame arm of `.ret`**: `StepSim`'s conclusion at an unlinked
configuration returning `r` into a suspended function frame `fr` above `main`'s caller part of the
stack (`st ≠ []`). The shape is `MemCase`'s (StartLinkStepMem.lean), with the configuration pinned to
`.ret r (.fn fr :: st)`. -/
def RetFnCase : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg)
    (r : Ret) (fr : FnFrame) (st : List CallFrame),
    PairEB m lm file f args o xU xL → xU.1 = .ret r (.fn fr :: st) → st ≠ [] →
    OrcRel (Off.ofLink m lm file) (oU m lm file o) (oL m lm file o) →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    (∀ l yU, machineT {} m (oU m lm file o) xU = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm (oL m lm file o) xL = .ret l (.inl yL) ∧
        Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z' (Start.startFn lm) sf yU yL) ∧
    (∀ l r', machineT {} m (oU m lm file o) xU = .ret l (.inr r') →
      ∃ r'', machineT {} lm (oL m lm file o) xL = .ret l (.inr r'') ∧
        r''.1 = r'.1.map (renRet (Cut.ofLink m lm).ren)) ∧
    (∀ d, machineT {} m (oU m lm file o) xU = .div d → machineT {} lm (oL m lm file o) xL = .div d)

/-- No instruction is of class `.ret`. -/
theorem instCls_ne_ret (i : Inst) : instCls i ≠ .ret := by
  unfold instCls
  split
  all_goals first | (intro h; cases h) | (split <;> intro h <;> cases h)

/-- A configuration of class `.ret` returns a result. -/
theorem ret_of_clsOf_ret {m : Module} {x : MCfg} (h : clsOf m x = .ret) :
    ∃ r st, x.1 = .ret r st := by
  obtain ⟨mc, s⟩ := x
  cases mc with
  | call c st => simp [clsOf] at h
  | ret r st => exact ⟨r, st, rfl⟩
  | exec fr st =>
    cases fr with
    | env e => simp [clsOf] at h
    | fn fr =>
      simp only [clsOf] at h
      split at h
      · split at h
        · split at h
          · exact absurd h (instCls_ne_ret _)
          · cases h
        · cases h
      · cases h

/-- **`stepSim_stmt .ret` from the function-frame arm**, class level. The environment-frame arm is
the `stepSim_ret_env` (proved), at `inSetting_of_hyp` and the unlinked half of the pair. -/
theorem stepSim_ret_of_fn (hF : RetFnCase) : stepSim_stmt .ret := by
  intro p m lm file f args o h1 h2 h3 h4 h5 h6 hAc h7 h8 h9 h10
  have h : Hyp p m lm file f args o := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  intro δ Z sf xU xL hP hIn hcls hO hR
  obtain ⟨r, st, hx⟩ := ret_of_clsOf_ret hcls
  obtain ⟨mc, sU⟩ := xU
  simp only at hx
  subst hx
  simp only [InMain] at hIn
  match st, hIn with
  | .fn fr :: st', hIn =>
    have hst : st' ≠ [] := by
      intro he; subst he; simp at hIn
    exact hF p m lm file f args o h hAc δ Z sf _ xL r fr st'
      ⟨hP, extraBound_reach ExtraReach.extraBound_init ExtraReach.extraBound_step h1 h2 h3 h4 h5
        h6 h7 h8 h9 h10 hP.2⟩ rfl hst hO hR
  | .env e :: st', hIn =>
    have hst : st' ≠ [] := by
      intro he; subst he; simp at hIn
    exact StartLinkRetEnvResume.stepSim_ret_env
      (StartLinkByteReadReach.inSetting_of_hyp h hAc) hP.1 hst hR

end Equiv.Whole.StartLinkStepRet

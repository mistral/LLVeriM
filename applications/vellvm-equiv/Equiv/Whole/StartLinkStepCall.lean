import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.StartLinkRelCtlArms
import Equiv.Whole.StartLinkCallEnvFrame

/-!
# `stepSim_stmt .call`, the call steps of R

The statement
`stepSim_stmt .call` (StartLinkRel.lean:376) is used verbatim. This file does not change it.

A step of class `.call` (`clsOf`, StartLinkRel.lean:322) is one of two shapes:

* **(a) the machine state `.call ct st`**, where `mstep` runs `init {} m ct` (Frame.lean:1499).
  `Rel` gives `CallRel` on the targets and `StackRel` on the stacks.
* **(b) a function frame whose next instruction is `.call cl`** with a non-intrinsic callee
  (`instCls`). This is `fnStep`'s `beginCall` branch (Step.lean:1160-1173). `stepSim_of_RRAt`
  (StartLinkRelCtlArms.lean:79) already pushes the suspended frame onto `StackRel`'s `pre`, so
  this shape needs only `RRAt` of `fnStep`.

* **A1**: (a), `.decl` / `.block` callee; `StartLinkCallEnvFrame.rr_init_decl` /
  `rr_init_block` (proved); StartLinkCallEnvFrame.lean.
* **A2**: (a), `.fn` callee: `initFn`; `InitFnArm_stmt`; StartLinkCallInitFn.lean.
* **A3**: (b), `beginCall`; `BeginCallArm_stmt`; StartLinkCallBegin.lean.
* **A4a**: (a), the reached callee exists; `callCodeReach_stmt`; StartLinkCallCode.lean.
* **A4**: glue; `stepSim_call_of_cases` (this file, proved from the arms); here.

The arms are stated at a reached pair (`PairEB`) under `stepSim_stmt`'s binders (`Hyp`) and
premise (h) (`GlueF3.ArgcFileOk`). Every reach fact they read (`SizeGeU` for `pushAct`'s
`mark_ge`, `TopNPReachU_stmt` for the operands, `FramesU`, the F4 shape of the module) is
therefore derivable inside the arm. **No arm statement adds a hypothesis.** The `hideFrame`
`MemRen` law for tail calls (A3) may be taken by A3 as a lemma premise of an internal lemma,
but not of `BeginCallArm_stmt`.

## Status

Skeleton. The arm `Prop`s and the case split (`stepSimCallAt_of_cases`) are proved, and so is the
class-level closer `stepSim_call_of_cases`. The open inputs are `InitFnArm_stmt`,
`BeginCallArm_stmt` and `callCodeReach_stmt`. There is no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkStepCall
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkStepMem (Hyp oU oL PairEB)
set_option autoImplicit false

/-- **`StepSim .call` at one instance, with `ExtraBound`**: the core this file proves. -/
def StepSimCallAt (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) :
    Prop :=
  StepSim m lm (oU m lm file o) (oL m lm file o)
    (Cut.ofLink m lm) (Off.ofLink m lm file) (Start.startFn lm) (PairEB m lm file f args o) .call

/-! ## The arms -/

/-- **A2: entering a defined function** (`init`'s `.fn` arm: `norecurse`, `initFn`, i.e.
`checkAttrs`, `enterActive`, `pushAct`, `bindRoots`, `pushFrame`) at a reached pair of `.call`
configurations. The callee exists in `m` (`hg`, from `callCodeReach_stmt`). The arm proves `RRAt`
of `init` on both sides at the pinned states. `StartLinkCallEnvFrame.stepSim_of_RRAt_call` turns
that into the machine step. -/
def InitFnArm_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (ct ct' : CallTarget) (st stL : List CallFrame)
    (sU sL : St) (g : FnId) (fn : Func),
    PairEB m lm file f args o (.call ct st, sU) (.call ct' stL, sL) →
    ct.code = .fn g → m.funcs[g]? = some fn →
    OrcRel (Off.ofLink m lm file) (oU m lm file o) (oL m lm file o) →
    CallRel (Cut.ofLink m lm).ren ct ct' →
    StRen (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sU sL →
    (letI : Who := Who.main
     RRAt SInv.top (Cut.ofLink m lm) (Off.ofLink m lm file) δ (Start.startFn lm)
       (oU m lm file o) (oL m lm file o) (fun cf cf' => cf' = renCallFrame (Cut.ofLink m lm).ren cf)
       (IR.init (H := Mem) {} m ct : M CallFrame) (IR.init (H := Mem) {} lm ct') Z sU sL)

/-- **A3: `fnStep`'s `beginCall` branch**: a reached function frame `fr` at a call instruction
`.call cl` of class `.call` (callee `.defined` or `.external`; F4 has no `.indirect`, `callL4`,
FragmentF4.lean:628). The arm proves `RRAt` of `fnStep` on both sides at the pinned states
(`SR`: the call target up to `CallRel`, and the suspended frame renamed). `stepSim_of_RRAt`
(StartLinkRelCtlArms.lean:79) turns that into the machine step. -/
def BeginCallArm_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg)
    (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (cl : Call),
    PairEB m lm file f args o xU xL → InMain xU → xU.1 = .exec (.fn fr) st →
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some (.call cl) →
    Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.call cl) = true →
    instCls (.call cl) = .call →
    OrcRel (Off.ofLink m lm file) (oU m lm file o) (oL m lm file o) →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    (letI : Who := Who.main
     RRAt SInv.top (Cut.ofLink m lm) (Off.ofLink m lm file) δ (Start.startFn lm)
       (oU m lm file o) (oL m lm file o) (StartLinkRelCtlArms.SR (Cut.ofLink m lm))
       (fnStep {} m fr : M StepRes) (fnStep {} lm (renFnFrame (Cut.ofLink m lm).ren fr)) Z xU.2 xL.2)

/-- **The callee of a reached `.call` configuration exists in `m`**: a defined function of `m`,
a declaration of `m`, or a block address (UB on both sides, `rr_init_block`). The run's first call
is `main` (`mainSetupG`), and every later one comes from `beginCall`, whose `codeTy` reads the
callee (Step.lean:114). This is an internal reach fact of the unlinked run, not a hypothesis. -/
def CallCodeReach (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) :
    Prop :=
  ∀ (xU : MCfg) (ct : CallTarget) (st : List CallFrame),
    ReachL m f args (oU m lm file o) xU → xU.1 = .call ct st →
    (∃ g fn, ct.code = .fn g ∧ m.funcs[g]? = some fn) ∨
      (∃ d dc, ct.code = .decl d ∧ m.decls[d]? = some dc) ∨ ∃ g l, ct.code = .block g l

/-- **A4a**: `CallCodeReach` at `stepSim_stmt`'s binders. -/
def callCodeReach_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
    CallCodeReach m lm file f args o

/-! ## The case split -/

/-- A function frame of class `.call` runs a call instruction of class `.call`. -/
theorem exec_fn_of_clsOf_call {m : Module} {fr : FnFrame} {st : List CallFrame} {s : St}
    (h : clsOf m (.exec (.fn fr) st, s) = .call) :
    ∃ fn b cl, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      b.insts[fr.pc]? = some (.call cl) ∧ instCls (.call cl) = .call := by
  simp only [clsOf] at h
  split at h
  · rename_i fn hfn
    split at h
    · rename_i b hb
      split at h
      · rename_i i hi
        cases i with
        | call cl => exact ⟨fn, b, cl, hfn, hb, hi, h⟩
        | _ => simp [instCls] at h
      · cases h
    · cases h
  · cases h

/-- **The case split**: A1 (proved), A2, A3 and A4a give `StepSimCallAt`. -/
theorem stepSimCallAt_of_cases (hA2 : InitFnArm_stmt) (hA3 : BeginCallArm_stmt)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAc : GlueF3.ArgcFileOk m file)
    (hCC : CallCodeReach m lm file f args o) :
    StepSimCallAt m lm file f args o := by
  intro δ Z sf xU xL hP hIn hcls hO hR
  letI : Who := Who.main
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  obtain ⟨mcU, sU⟩ := xU
  obtain ⟨mcL, sL⟩ := xL
  cases mcU with
  | call ct st =>
    rcases hCC _ ct st hP.1.1 rfl with ⟨g, fn, hg, hfn⟩ | ⟨d, dc, hd, hdc⟩ | ⟨g, l, hb⟩
    · cases mcL with
      | call ct' stL =>
        obtain ⟨hc, hst⟩ := hR.cfg
        exact StartLinkCallEnvFrame.stepSim_of_RRAt_call hst
          (hA2 p m lm file f args o h hAc δ Z ct ct' st stL sU sL g fn hP hg hfn hO hc hR.st)
      | exec _ _ => exact hR.cfg.elim
      | ret _ _ => exact hR.cfg.elim
    · exact StartLinkCallEnvFrame.stepSim_call_env hext hR (.inl ⟨d, dc, hd, hdc⟩)
    · exact StartLinkCallEnvFrame.stepSim_call_env hext hR (.inr ⟨g, l, hb⟩)
  | ret r st => simp [clsOf] at hcls
  | exec cf st =>
    cases cf with
    | env e => simp [clsOf] at hcls
    | fn fr =>
      obtain ⟨fn, b, cl, hfn, hb, hi, hc⟩ := exec_fn_of_clsOf_call hcls
      have hm : Equiv.Corr.InF4L m :=
        Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p h.inF4) h.inF4 h.sp h.corr
      have hbl := (UBFreeOracleIndepAFnStep.blockL4_of hm (Array.mem_of_getElem? hfn)
        (Array.mem_of_getElem? hb)).1
      have hl4 : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.call cl) = true :=
        List.all_eq_true.mp hbl _ (List.mem_of_getElem? hi)
      have hrr := hA3 p m lm file f args o h hAc δ Z sf _ _ fr st fn b cl hP hIn rfl hfn hb hi
        hl4 hc hO hR
      cases mcL with
      | exec cfL stL =>
        obtain ⟨hfr, hst⟩ := hR.cfg
        subst hfr
        exact StartLinkRelCtlArms.stepSim_of_RRAt hst hrr
      | call _ _ => exact hR.cfg.elim
      | ret _ _ => exact hR.cfg.elim

/-! ## Removing `ExtraBound` -/

/-- **The `.call` step simulation at one instance** (the assembly's form). -/
theorem stepSimCall_inst (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAt : StepSimCallAt m lm file f args o) :
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) .call := by
  intro δ Z sf xU xL hP hIn hcls hO hR
  exact hAt δ Z sf xU xL
    ⟨hP, extraBound_reach hI hS h.inF4 h.sp h.corr h.run h.fileOk h.gep h.refusal h.link h.start
      h.lib hP.2⟩ hIn hcls hO hR

/-- **`stepSim_stmt .call` from the cases**, at the class level (as
`StartLinkStepMem.stepSim_mem_of_cases`). The `ExtraBound` statements are discharged inside
(`ExtraReach.extraBound_init`/`extraBound_step`). The open `.call` inputs are exactly A2
(`InitFnArm_stmt`), A3 (`BeginCallArm_stmt`) and A4a (`callCodeReach_stmt`). -/
theorem stepSim_call_of_cases (hA2 : InitFnArm_stmt) (hA3 : BeginCallArm_stmt)
    (hCC : callCodeReach_stmt) : stepSim_stmt .call := by
  intro p m lm file f args o h1 h2 h3 h4 h5 h6 hAc h7 h8 h9 h10
  have h : Hyp p m lm file f args o := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact stepSimCall_inst ExtraReach.extraBound_init ExtraReach.extraBound_step h
    (stepSimCallAt_of_cases hA2 hA3 h hAc (hCC p m lm file f args o h hAc))

end Equiv.Whole.StartLinkStepCall

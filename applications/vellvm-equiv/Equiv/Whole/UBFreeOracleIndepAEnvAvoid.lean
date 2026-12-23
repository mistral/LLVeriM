import Equiv.Whole.UBFreeOracleIndepAStepMemArgv
import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepAEnvFacts
import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepAExecAvoid
import Equiv.Whole.UBFreeOracleIndepAStepMemAddrs
import Equiv.Whole.UBFreeOracleIndepANoFragIntr

/-!
# Oracle independence (A): registers avoid the argv blocks

`EnvAvoidReach` (`UBFreeOracleIndepAStepMemAcc`) is proved by induction on
`ReachL`, in the same six cases as `UBFreeOracleIndepAReach.invOwn4_of_reach`, for a machine-wide
invariant `EnvAvoidAt` that holds at the start (`ArgvBlocks`' third conjunct) and that each
continuing machine step keeps.

**No `noFrag` premise**: `NoFragIntrCase` consumes
`EnvAvoidReach`, so nothing here assumes `NoFragReach` or `MemJ4.noFrag`. Values reach registers
from operands (`keeps_exec`: leaf blocks of registers, of block `0` and of the address table), from
loads at `memTyL` types (no pointer, `FragmentF3:627`), from `alloca`/`malloc` (a fresh block, `≥`
the block count) and from call results; none reads a pointer out of memory.

**The block bound.** A fresh block is not an argv block only if every argv block is below the block
count. Without that bound `EnvAvoidReach` is false: `ArgvBlocks A` would be closed under adding the
id `N` of the first block the run allocates after the set-up (`MemJ4`'s `noFrag` only weakens, the
address table and the arguments are below `N`), and `main`'s first `alloca` then puts
`.ptr (.val ⟨N, 0, []⟩)` in a register that is no `ArgvL` level. `ArgvBlocks`
carries the bound as its fourth conjunct, and `startCase` reads
it there.

* `EnvAvoidAt m A x`: every argv block is below `x`'s block count, the pending call's arguments
  avoid `A` except `@main`'s `argv` (`ArgvC`), and every function frame's registers (`EnvAvoidL`)
  and pending call arguments, every environment frame's arguments and held result, and a returning
  result, avoid `A`.
* Six case Props (`StartCase` ... `EnvResumeCase`), each at a reached configuration of a run in the
  setting.
* `envAvoidAt_of_reach`: the six cases give `EnvAvoidAt` at every reached configuration.
* `envAvoidReach_of_cases : EnvAvoidReach`, and the environment frame clause
  `envArgsReach_of_cases : EnvArgsReach`
  (`∀ v ∈ e.args, VAvoid A v` at a reached `.exec (.env e) st`, for `EnvMemJ4Stmt`).

Rule 6: `vAvoid_newBlock` (a fresh block avoids `A` below the bound) at `A = []`, and its
mutation at `A` = the next block id, where the fresh pointer does not avoid `A`.

Status: the assembly, `startCase`, `initCase`, `envStepCase`, `envResumeCase`, `fnResumeCase`
and `vAvoid_newBlock` are proved. `envAvoidReach_of_fnStep` and `envArgsReach_of_fnStep` take
`FnStepCase` as their one premise; `fnStepCase_of` (proved) reduces it to six arm Props
(`FnStepCallCase`, `FnStepAllocaCase`, `FnStepLoadCase`, `FnStepStoreCase`, `FnStepOpCase`,
`FnStepTermCase`), instances of `FnStepAt`. This file proves `fnStepOpCase`, `fnStepCallCase` and
`fnStepStoreCase`; `UBFreeOracleIndepAEnvAvoidStep` proves the load, `alloca` and
terminator arms, and `UBFreeOracleIndepAEnvAvoidProof` assembles `fnStepCase`, `envAvoidReach`
and `envArgsReach`, all proved.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnvAvoid

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAStepMem
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting machineT_inl run_map_ok)
open Equiv.Whole.UBFreeOracleIndepAReachInit (rets_mapM_idx)
open Equiv.Whole.UBFreeOracleIndepAReachResume (mfix_checkAttrsAll)

set_option autoImplicit false

/-! ## The invariant -/

/-- **A machine frame that avoids `A`**: a function frame's registers (all but `@main`'s `argv`
level, `EnvAvoidL`) and pending call arguments; an environment frame's arguments and the entry
function's result it holds during exit processing. It is (B)'s `CFAvoid` without `FrameF4` and
without `NotMallocD` (F4 calls `malloc`). -/
def CFAv (m : Module) (A : List BlockId) : CallFrame → Prop
  | .fn fr => (∀ fn, m.funcs[fr.fn]? = some fn → EnvAvoidL A fn fr.env) ∧
      ∀ v ∈ fr.callArgs, VAvoid A v
  | .env e => (∀ v ∈ e.args, VAvoid A v) ∧ ∀ v, e.exit = some (.ret v) → VAvoid A v

/-- **The machine part**: the call about to start (its arguments avoid `A` but `@main`'s `argv`),
the running frame, or the result on its way back, and every suspended frame. -/
def MAv (m : Module) (A : List BlockId) : MState CallTarget CallFrame Ret → Prop
  | .call c st => (∀ i v, c.args[i]? = some v → VAvoid A v ∨ ArgvC m c i) ∧ ∀ fr ∈ st, CFAv m A fr
  | .exec fr st => CFAv m A fr ∧ ∀ fr' ∈ st, CFAv m A fr'
  | .ret r st => RetAvoid A r ∧ ∀ fr ∈ st, CFAv m A fr

/-- **The invariant of `EnvAvoidReach`**: every argv block is below the block count, and the
machine avoids `A` (`MAv`). -/
def EnvAvoidAt (m : Module) (A : List BlockId) (x : MCfg) : Prop :=
  (∀ b ∈ A, b < x.2.mem.blocks.size) ∧ MAv m A x.1

/-! ## The cases -/

/-- **The set-up**: the call `mainSetupG` returns, above the start frame. -/
def StartCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      EnvAvoidAt m A (.call c rootStack, s)

/-- **A call starts** (`init`). -/
def InitCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ c st s, ReachL m f args o (.call c st, s) → EnvAvoidAt m A (.call c st, s) →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        EnvAvoidAt m A (.exec fr st, s')

/-- **A defined function's frame steps** (`fnStep`). -/
def FnStepCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → EnvAvoidAt m A (.exec (.fn fr) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → EnvAvoidAt m A (x', s')

/-- **`FnStepCase` restricted to the frames whose current instruction (or, past the last
instruction, terminator) satisfies `P`**: `FnStepCase` with one more premise, the current
instruction `b.insts[fr.pc]?` and terminator `b.term` of the frame's block satisfy `P`. The
arm Props below are its instances; `fnStepCase_of` reassembles `FnStepCase` from them. -/
def FnStepAt (P : Option Inst → Term → Prop) : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → EnvAvoidAt m A (.exec (.fn fr) st, s) →
      (∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → P b.insts[fr.pc]? b.term) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → EnvAvoidAt m A (x', s')

/-- Arm (d): a call. -/
def FnStepCallCase : Prop := FnStepAt fun i _ => ∃ c, i = some (.call c)

/-- Arm (c): an `alloca`. -/
def FnStepAllocaCase : Prop := FnStepAt fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd)

/-- Arm (b): a load. -/
def FnStepLoadCase : Prop :=
  FnStepAt fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp)

/-- Arm (b'): a store. -/
def FnStepStoreCase : Prop :=
  FnStepAt fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp)

/-- Arm (a): any other instruction (no call, `alloca`, load or store). -/
def FnStepOpCase : Prop :=
  FnStepAt fun i _ => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
    (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
    (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
    (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp)

/-- Arm (e): the terminator (past the block's last instruction). -/
def FnStepTermCase : Prop := FnStepAt fun i _ => i = none

/-- **An environment frame steps** (`envStep`). -/
def EnvStepCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → EnvAvoidAt m A (.exec (.env e) st, s) →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → EnvAvoidAt m A (x', s')

/-- **A result comes back to a defined function's frame** (`fnResume`). -/
def FnResumeCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      EnvAvoidAt m A (.ret r (.fn fr :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → EnvAvoidAt m A (x', s')

/-- **A result comes back to an environment frame** (`EnvFrame.resume`). -/
def EnvResumeCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) →
      EnvAvoidAt m A (.ret r (.env e :: st), s) →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        ∀ x', FVM.retK st y = .inl x' → EnvAvoidAt m A (x', s')

/-! ## The fresh block (the step fact the bound is for) -/

/-- **A fresh block avoids `A` below the block count**: `newBlock` returns block
`mm.blocks.size`, which is no block of `A` when every block of `A` is below it. -/
theorem vAvoid_newBlock {A : List BlockId} {mm : Mem} (hA : ∀ b ∈ A, b < mm.blocks.size)
    (k : BlockMeta) : VAvoid A (.ptr (.val (mm.newBlock k).1)) :=
  .ptr _ (PAvoid.val fun h => Nat.lt_irrefl _ (hA _ h))

/-! ## The start case -/

/-- **The set-up** (proved): the bound and the arguments are `ArgvBlocks`' fourth and third
conjuncts; the start frame holds no value. -/
theorem startCase : StartCase := by
  intro m f args o A _ hB l c s h
  refine ⟨(hB o l c s h).2.2.2, (hB o l c s h).2.2.1, fun fr hfr => ?_⟩
  simp only [rootStack, List.mem_singleton] at hfr
  subst hfr
  exact ⟨fun v hv => by simp [EnvFrame.start] at hv, fun v hv => by simp [EnvFrame.start] at hv⟩

/-! ## The two resume cases

Block counts: `escapeVal` and `St.hideMem` only rewrite block records (`modifyMeta`), so the bound
is kept. Values: the entry function's result moves into the start frame's `exit` (`RetAvoid`), and a
result returned into a defined function is pushed after the F4 result check (`checkAttrsAll` at the
empty attributes keeps a pointer leaf or poisons it), so it avoids `A` when the result does. The
caller is F4-shaped by `UBFreeOracleIndepAStack.resumeF4_of_reach`. -/

theorem size_escapeVal (mm : Mem) (v : Val) : (mm.escapeVal v).blocks.size = mm.blocks.size := by
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons]; rw [ih]; simp [Mem.escape]


theorem envResumeCase : EnvResumeCase := by
  intro m f args o A _ _ r e st s _ hI l y s' hrun x' hk
  obtain ⟨hb, hR, hS⟩ := hI
  have hE := hS _ (List.mem_cons_self ..)
  have hst : ∀ fr' ∈ st, CFAv m A fr' := fun fr' h => hS _ (List.mem_cons_of_mem _ h)
  cases r with
  | ret v =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_modify] at h1; cases h1
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      refine ⟨hb, ⟨hE.1, fun w hw => ?_⟩, hst⟩
      simp at hw; subst hw; exact hR
    · rw [SemM.run_pure] at hrun; cases hrun
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨hb, hE, hst⟩
    · simp only [wholeMem_mem] at hrun
      obtain ⟨l1, a, s1, l2, h1, h2⟩ := run_bind_ok_inv hrun
      rw [run_get] at h1; cases h1
      obtain ⟨l1, a, s2, l3, h1, h3⟩ := run_bind_ok_inv h2
      have hs2 : s2 = s := by
        split at h1
        · simp only [unsupported, SemM.run_throw] at h1; cases h1
        · rw [SemM.run_pure] at h1; cases h1; rfl
      subst hs2
      obtain ⟨_, _, _, _, h1, h4⟩ := run_bind_ok_inv h3
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, _, _, h1, h5⟩ := run_bind_ok_inv h4
      rw [run_modify] at h1; cases h1
      obtain ⟨_, _, s3, _, h1, h6⟩ := run_bind_ok_inv h5
      rw [run_memWrite] at h1; cases h1
      rw [SemM.run_pure] at h6; cases h6
      simp only [FVM.retK_inl, Sum.inl.injEq] at hk; subst hk
      refine ⟨fun b hb' => ?_, hE, hst⟩
      have := hb b hb'
      show b < (Mem.escapeVal _ v).blocks.size
      rw [size_escapeVal]; exact this
  | unwind _ =>
    simp only [EnvFrame.resume] at hrun
    split at hrun
    · obtain ⟨_, _, _, _, _, h2⟩ := run_bind_ok_inv hrun
      rw [SemM.run_throw] at h2; cases h2
    · simp only [unsupported, SemM.run_throw] at hrun; cases hrun

section
variable [Who]
theorem rets_applyLeaf_av (A : List BlockId) (v : Val) :
    Rets (fun w => VAvoid A v → VAvoid A w) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Rets.pure id
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    intro o s l a s' h hv
    rw [run_memRead] at h
    cases h
    split
    · exact hv
    · exact .ptr _ (PAvoid.poison A)
  | _ => exact Rets.pure id

theorem rets_applyPoison_av (A : List BlockId) (v : Val) :
    Rets (fun w => VAvoid A v → VAvoid A w) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine Rets.bind_of (rets_mapM_idx (rets_applyLeaf_av A) vs) fun ws hws => Rets.pure ?_
    intro hv
    cases hv with
    | vec _ hvs =>
      refine .vec _ fun w hw => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      obtain ⟨a, ha, haw⟩ := hws i w hi
      exact haw (hvs a (List.mem_of_getElem? ha))
  | _ => simp only [ValMd.applyPoison]; exact rets_applyLeaf_av A _

theorem rets_checkAttrsAll_av (A : List BlockId) (v : Val) :
    Rets (fun w => VAvoid A v → VAvoid A w) (checkAttrsAll "call result" [{}, {}] {} v : M Val) := by
  rw [UBFreeOracleIndepB.R.checkAttrsAll_empty]
  exact Rets.bind_of (rets_applyPoison_av A v) fun a ha => Rets.bind_of (rets_applyPoison_av A a)
    fun b hb => fun o s l c s' h hv => rets_applyPoison_av A b o s l c s' h (hb (ha hv))
end

theorem size_hideMem (s : St) (h : Bool) : (s.hideMem h).blocks.size = s.mem.blocks.size := by
  have hfold : ∀ (bs : List BlockId) (mm : Mem), (mm.setNoModRef bs h).blocks.size = mm.blocks.size := by
    intro bs
    induction bs with
    | nil => intro mm; rfl
    | cons b bs ih => intro mm; unfold Mem.setNoModRef at *; simp only [List.foldl_cons]; rw [ih]; simp
  unfold St.hideMem
  dsimp only
  rw [hfold]
  rw [MemInst.setFrameHidden_eq]; split
  · rfl
  · exact MemInst.hideAll_size _ _ _

theorem fnResumeCase : FnResumeCase := by
  intro m f0 args0 o A hS _ r fr st s hR h l y s' hr x' hx
  letI : Who := Who.main
  obtain ⟨hF, hnu⟩ := UBFreeOracleIndepAStack.resumeF4_of_reach m f0 args0 o hS r fr st s hR
  obtain ⟨hk, hsa, hsr, hmd, harg, hcc, hcr, hcl⟩ := hF
  obtain ⟨hb, hRv, hS'⟩ := h
  have hfr := hS' _ (List.mem_cons_self ..)
  have hst : ∀ fr' ∈ st, CFAv m A fr' := fun fr' h => hS' _ (List.mem_cons_of_mem _ h)
  have hk' : fr.k = .inst := by
    cases e : fr.k with
    | inst => rfl
    | invoke n u => exact absurd e (hk n u)
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hS
  unfold fnResume at hr
  rw [hcc, releaseCopies_zero, pure_bind] at hr
  cases hf : m.funcs[fr.fn]? with
  | none =>
    simp only [Module.func?, hf] at hr
    obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
    cases h1
  | some fn =>
    rw [func?_of hf, pure_bind] at hr
    cases r with
    | unwind e => exact absurd rfl (hnu e)
    | ret v =>
      dsimp only at hr
      rw [hcr, hcl, UBFreeOracleIndepB.R.callResult_plain v hsa hsr hmd harg, hk'] at hr
      have key : ∀ {s0 : St} {l0 : List Event} (g : Val → M (CallFrame ⊕ Ret)),
          (∀ w o1 s1 l1 y1 s2, (g w).run o1 s1 = .ret l1 (.ok y1, s2) → s2 = s1 ∧
            ∃ fr' : FnFrame, y1 = .inl (.fn fr') ∧ fr'.fn = fr.fn ∧ fr'.env = fr.env.push w ∧
              fr'.callArgs = []) →
          ((checkAttrsAll "call result" [{}, {}] {} v : M Val) >>= g).run o s0 = .ret l0 (.ok y, s') →
          s0.mem.blocks.size = s.mem.blocks.size → EnvAvoidAt m A (x', s') := by
        intro s0 l0 g hg hr0 hk0
        obtain ⟨l1, w, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        have hm1 : s1.mem = s0.mem := (mfix_checkAttrsAll v).run h1
        have hw : VAvoid A w := rets_checkAttrsAll_av A v o s0 l1 w s1 h1 hRv
        obtain ⟨hs2, fr', rfl, hfn, henv, hca⟩ := hg w o s1 l2 y s' h2
        subst hs2
        simp only [retK, Sum.inl.injEq] at hx
        subst hx
        refine ⟨fun b hb' => by rw [hm1, hk0]; exact hb b hb', ⟨fun fn' hfn' k u hu => ?_, by simp [hca]⟩, hst⟩
        rw [hfn, hf] at hfn'; cases hfn'
        rw [henv, Array.getElem?_push] at hu
        split at hu
        · cases hu; exact .inl hw
        · exact hfr.1 fn hf k u hu
      have hg : ∀ (fr' : FnFrame), ∀ (o1 : Orc) (s1 : St) (l1 : List Event) (y1 : CallFrame ⊕ Ret) (s2 : St),
          ((pure (Sum.inl (CallFrame.fn fr')) : M (CallFrame ⊕ Ret))).run o1 s1 = .ret l1 (.ok y1, s2) →
          s2 = s1 ∧ y1 = .inl (.fn fr') := by
        intro fr' o1 s1 l1 y1 s2 h2
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        exact ⟨h2.2.2.symm, h2.2.1.symm⟩
      have hbv : fn.paramAttrs.all (·.byval.isNone) = true :=
        List.all_eq_true.mpr fun a ha => by
          rw [UBFreeOracleIndepB.paramAttrs_of_InF4L hm (Array.mem_of_getElem? hf) a ha]; rfl
      simp only at hr
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
        rw [Equiv.Sim.L.run_hideFrame hbv] at h1
        simp only [T.ret.injEq, Prod.mk.injEq] at h1
        obtain ⟨-, -, rfl⟩ := h1
        refine key _ ?_ h2 (size_hideMem s false)
        intro w o1 s1 l1 y1 s2 h
        exact (hg _ o1 s1 l1 y1 s2 h).imp id fun e => ⟨{ fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := Array.push fr.env w }, e, rfl, rfl, rfl⟩
      · refine key _ ?_ hr rfl
        intro w o1 s1 l1 y1 s2 h
        exact (hg _ o1 s1 l1 y1 s2 h).imp id fun e => ⟨{ fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := Array.push fr.env w }, e, rfl, rfl, rfl⟩


/-! ## Entering a call -/

open Equiv.Whole.UBFreeOracleIndepAReachInit (rets_mapM_mem fixes_mapM_mem
  checkAttrs_forEntry_empty mfix_checkAttrs mfix_enterActive mfix_pushAct mfix_bindRoots)

/-- `rootArgs` per index keeps avoidance (a re-tagged pointer stays in its block). -/
theorem rootArgs_av (A : List BlockId) (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (j : Nat) (pairs : List (Val × ParamAttrs)) (i : Nat) (w : Val),
      (rootArgs cfg kinds acts act j pairs).1[i]? = some w →
        ∃ x : Val × ParamAttrs, pairs[i]? = some x ∧ (VAvoid A x.1 → VAvoid A w)
  | _, [], i, w, h => by simp [rootArgs] at h
  | j, (v, a) :: rest, i, w, h => by
    have ih := rootArgs_av A cfg kinds acts act (j + 1) rest
    have hd : ∀ (r : List Val), (v :: r)[i]? = some w → (∀ (k : Nat) (u : Val), r[k]? = some u →
        ∃ x : Val × ParamAttrs, rest[k]? = some x ∧ (VAvoid A x.1 → VAvoid A u)) →
        ∃ x : Val × ParamAttrs, ((v, a) :: rest)[i]? = some x ∧ (VAvoid A x.1 → VAvoid A w) := by
      intro r hr hrest
      cases i with
      | zero => cases hr; exact ⟨_, rfl, id⟩
      | succ i => exact hrest i w hr
    unfold rootArgs at h
    split at h
    · split at h
      · cases i with
        | zero =>
          cases h
          refine ⟨_, rfl, fun hv => ?_⟩
          cases hv with
          | ptr _ hp =>
            have hq := hp.1 _ rfl
            exact .ptr _ (PAvoid.val hq)
        | succ i => exact ih i w h
      · exact hd _ h ih
    · exact hd _ h ih

section
variable [Who]

omit [Who] in
theorem rets_bindRoots_av (A : List BlockId) (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    Rets (fun r : List Val => ∀ (i : Nat) (w : Val), r[i]? = some w →
        ∃ v, args[i]? = some v ∧ (VAvoid A v → VAvoid A w)) (bindRoots cfg eff ps args : M (List Val)) := by
  have hid : ∀ (i : Nat) (w : Val), args[i]? = some w → ∃ v, args[i]? = some v ∧ (VAvoid A v → VAvoid A w) :=
    fun i w h => ⟨w, h, id⟩
  unfold bindRoots
  dsimp only
  split
  · refine Rets.bind fun s => ?_
    -- a second `unless` on `eff.rootKinds (s.errnoArg args)` (llvm2lean
    -- `IR/Sem/Frame.lean:383-385`)
    split
    · split
      · refine Rets.bind fun _ => Rets.pure fun i w hw => ?_
        obtain ⟨x, hx, hxw⟩ := rootArgs_av A cfg _ _ _ 0 _ i w hw
        obtain ⟨h1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, h1, hxw⟩
      · exact Rets.pure hid
    · exact Rets.pure hid
  · exact Rets.pure hid

theorem rets_checkAttrs_av (A : List BlockId) (v : Val) :
    Rets (fun w => VAvoid A v → VAvoid A w)
      (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val) := by
  rw [checkAttrs_forEntry_empty]; exact rets_applyPoison_av A v

/-- **A finished `initFn` at F4's parameter attributes, for avoidance**: the block count is kept,
and register `i` avoids `A` when argument `i` does. -/
theorem initFn_av (A : List BlockId) (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) {args : List Val}
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    s'.mem.blocks.size = s.mem.blocks.size ∧ fr.fn = f ∧
      (∀ (i : Nat) (w : Val), fr.env[i]? = some w → ∃ v, args[i]? = some v ∧ (VAvoid A v → VAvoid A w)) ∧
      fr.callArgs = [] := by
  unfold initFn at h
  simp only [func?_of hf, pure_bind] at h
  split at h
  · obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
    obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
    obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
    obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hpairs : ∀ x ∈ args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)),
        x.2 = {} := fun x hx => by
      obtain ⟨_, h2⟩ := List.of_mem_zip hx
      rcases List.mem_append.mp h2 with h2 | h2
      · exact hpa _ h2
      · exact List.eq_of_mem_replicate h2
    have hm1 : s1.mem = s.mem :=
      (fixes_mapM_mem (F := StG.mem) _ fun x hx => by
        obtain ⟨v, a⟩ := x
        cases (hpairs _ hx : a = {})
        exact mfix_checkAttrs v).run h1
    have hm3 : s3.mem = s1.mem := (mfix_enterActive m f).run h3
    have hm5 : s5.mem = s3.mem := (mfix_pushAct _).run h5
    have hm7 : s7.mem = s5.mem := (mfix_bindRoots cfg _ _ args1).run h7
    have hr1 := rets_mapM_mem (R := fun x w => VAvoid A x.1 → VAvoid A w) _ (fun x hx => by
        obtain ⟨v, a⟩ := x
        cases (hpairs _ hx : a = {})
        exact rets_checkAttrs_av A v) o s l1 args1 s1 h1
    have hr7 := rets_bindRoots_av A cfg _ fn.paramAttrs args1 o s5 l7 args2 s7 h7
    have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
    rw [e, run_memWrite] at h9
    split at h9
    · rename_i m1 hm1'
      simp only [T.ret.injEq, Prod.mk.injEq] at h9
      obtain ⟨-, -, rfl⟩ := h9
      refine ⟨?_, rfl, fun i v hi => ?_, rfl⟩
      · rw [hm7, hm5, hm3, hm1] at hm1'
        obtain rfl := MemInst.charge_ok hm1'
        rfl
      · rw [Env.getElem?_jump] at hi
        simp only [Array.size_empty, Nat.min_self, ite_false, Nat.sub_zero,
          Nat.not_lt_zero] at hi
        obtain ⟨u, hu, huv⟩ := hr7 i v hi
        obtain ⟨x, hx, hxu⟩ := hr1 i u hu
        obtain ⟨hx1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, hx1, fun h => huv (hxu h)⟩
    · simp at h9
  · obtain ⟨l1, u1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    have : (throwIllFormed "call: argument count" : M Unit).run o s =
        .ret [] (.error (.illFormed "call: argument count"), s) := rfl
    rw [this] at h1; cases h1

end

/-- **`InitCase`**: entering a call keeps `EnvAvoidAt` (`initFn` keeps the block count and binds
register `i` to argument `i`, perhaps poisoned or re-tagged in its block). -/
theorem initCase : InitCase := by
  intro m f0 args0 o A hS _ c st s _ h l fr s' hr
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hS
  obtain ⟨hb, ⟨hca, hst⟩⟩ := h
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init at hr
    dsimp only at hr
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf] at hr
      obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
      cases h1
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, UBFreeOracleIndepB.varargs_of_InF4L hm hfn,
        Bool.false_eq_true, ite_false] at hr
      have key : ∀ {o' : Orc} {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m f args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o' s0 = .ret l0 (.ok fr, s') → s0.mem = s.mem →
          EnvAvoidAt m A (MState.exec fr st, s') := by
        intro o' s0 l0 hr0 hs0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, rfl, rfl⟩ := h2
        obtain ⟨hsz, hfn0, henv, hca0⟩ := initFn_av A {} m f fn site hf
          (UBFreeOracleIndepB.paramAttrs_of_InF4L hm hfn) h1
        refine ⟨fun b hb' => by rw [hsz, hs0]; exact hb b hb', ⟨fun fn' hfn' k w hw => ?_, by simp [hca0]⟩, hst⟩
        rw [hfn0, hf] at hfn'; cases hfn'
        obtain ⟨v, hv, hvw⟩ := henv k w hw
        rcases hca k v hv with h1 | ⟨f', fn'', hc, hf', hA⟩
        · exact .inl (hvw h1)
        · cases hc; rw [hf] at hf'; cases hf'; exact .inr hA
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
        cases h1
      · exact key hr rfl
  | decl d =>
    unfold IR.init at hr
    dsimp only at hr
    obtain ⟨l1, dc, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
    obtain ⟨-, rfl, rfl⟩ := h2
    have hs1 : s1 = s := by
      unfold Module.decl? at h1
      split at h1
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h1
        exact h1.2.2.symm
      · cases h1
    subst hs1
    refine ⟨hb, ⟨fun v hv => ?_, fun v hv => by simp at hv⟩, hst⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
    rcases hca i v hi with h1 | ⟨f', fn'', hc, -, -⟩
    · exact h1
    · cases hc
  | block _ _ =>
    unfold IR.init at hr
    cases hr

/-! ## The environment step

Block counts: one `envStep` keeps `CallKept` (`CallKept.keepsR_envStep`), whose rely only grows the
block count (`GRel.count`, `MemInst.count_glob`), so the bound is kept whatever the built-in does.
Values: exit processing with no handler (`handlers_of_reach`) returns the result the frame held; a
started frame, `.hang` and `exit`'s `beginExit` keep the frame's arguments and hold no new result;
a built-in's `.ret v` is `malloc`'s pointer (null, block `0 ∉ A` by `AddrsA`, or the fresh block
`s.mem.blocks.size`, above every argv block), `free`'s `void`, or an output call's `int`. -/

open Equiv.Whole.UBFreeOracleIndepAEnvCase (mk_prelude mk_acc_actMark mk_exitLimits mk_br
  mk_pending mk_beginExit rets_beginExit)
open Equiv.Whole.UBFreeOracleIndepAEnvFacts (handlers_of_reach malloc_run free_run)

/-- A reached configuration comes from a set-up run at the same oracle. -/
theorem start_of_reach {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x : MCfg}
    (hx : ReachL m f args o x) :
    ∃ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) := by
  induction hx with
  | start h => exact ⟨_, _, _, h⟩
  | step _ _ ih => exact ih

/-- `0 ∉ A` at every reached configuration (`ArgvBlocks`' `AddrsA`). -/
theorem null_notMem {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {A : List BlockId}
    (hB : ArgvBlocks m f args A) {x : MCfg} (hx : ReachL m f args o x) : (0 : BlockId) ∉ A := by
  obtain ⟨l, c, s, h⟩ := start_of_reach hx
  exact (hB o l c s h).2.1.null

section
variable [Who]

omit [Who] in
theorem rets_outEnd_av (A : List BlockId) (e : EnvFrame) :
    Rets (fun x : Option Libc.Res => ∀ r, x = some r → ∀ v, r = .ret v → VAvoid A v)
      (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?
  refine Rets.bind fun k => ?_
  split <;> exact Rets.pure (by intro r hr v hv; simp_all)

/-- An output call returns an `int`. -/
theorem rets_stdio_av (A : List BlockId) (e : EnvFrame) (dc : Decl) (f : Libc.Fn) (as : List Val)
    (hf : f = .puts ∨ f = .putchar) :
    Rets (fun r : Libc.Res => ∀ v, r = .ret v → VAvoid A v) (Libc.execStdio {} f e dc as : M Libc.Res) := by
  unfold Libc.execStdio
  split
  · refine Rets.bind fun _ => Rets.bind fun bs => Rets.bind_of (rets_outEnd_av A e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact .int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact .int _ _
  · refine Rets.bind fun _ => Rets.bind_of (rets_outEnd_av A e) fun x hx => ?_
    cases x with
    | some r => exact Rets.pure (hx r rfl)
    | none =>
      refine Rets.bind fun y => ?_
      split
      · exact Rets.pure fun v hv => by cases hv; exact .int _ _
      · exact Rets.bind fun _ => Rets.pure fun v hv => by cases hv; exact .int _ _
  · exfalso; simp at hf
  · exact Rets.throw _

/-- **An F4 built-in's own run returns a value that avoids `A`**, when null's block and every
block above the count are outside `A`. -/
theorem exec_av {m : Module} {A : List BlockId} {fn : Libc.Fn} (hf : fn = .malloc ∨ fn = .free ∨ fn = .puts ∨
      fn = .putchar) (e : EnvFrame) (dc : Decl) (as : List Val) {o : Orc} {s1 s2 : St} {mm : Mem}
    {l : List Event} {r : Libc.Res} (h0 : (0 : BlockId) ∉ A) (hm : s1.mem = mm)
    (hA : ∀ b ∈ A, b < mm.blocks.size)
    (h : (Libc.exec {} m fn e dc as : M Libc.Res).run o s1 = .ret l (.ok r, s2)) :
    ∀ v, r = .ret v → VAvoid A v := by
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hq, -, rfl⟩ := malloc_run e dc as h
    intro v hv
    cases hv
    refine .ptr _ (PAvoid.val ?_)
    by_cases hn : q = Ptr.null
    · subst hn; exact h0
    · rw [(Mem.malloc_fresh hq hn).1, hm]
      exact fun hb => Nat.lt_irrefl _ (hA _ hb)
  · obtain ⟨-, rfl⟩ := free_run e dc as h
    intro v hv; cases hv; exact .unit
  · exact rets_stdio_av A e dc .puts as (.inl rfl) o s1 l r s2 h
  · exact rets_stdio_av A e dc .putchar as (.inr rfl) o s1 l r s2 h
end

/-- **An environment frame step only grows the block count** (`CallKept.keepsR_envStep`). -/
theorem size_envStep [Who] (m : Module) (e : EnvFrame) {o : Orc} {s s' : St} {l : List Event}
    {y : StepRes} (h : (envStep {} m e : M StepRes).run o s = .ret l (.ok y, s')) :
    s.mem.blocks.size ≤ s'.mem.blocks.size := by
  have hK := CallKept.KT.run (CallKept.keepsR_envStep (w := ‹Who›) {} m e s) (o := o) (s := s) rfl
  rw [h] at hK
  dsimp only at hK
  rw [MemInst.count_glob s.mem, MemInst.count_glob s'.mem]
  exact hK.2.grel.count

/-- **`EnvStepCase`** (proved). -/
theorem envStepCase : EnvStepCase := by
  intro m f args o A hC hB e st s hx hI l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨hb, hcur, hS⟩ := hI
  have hb' : ∀ b ∈ A, b < s'.mem.blocks.size :=
    fun b h => Nat.lt_of_lt_of_le (hb b h) (size_envStep m e hrun)
  have h0 := null_notMem hB hx
  obtain ⟨p, file, hs, -, -⟩ := id hC
  cases hex : e.exit with
  | some how =>
    have hE : (envStep {} m e : M StepRes) = exitStep m e how := by
      unfold envStep; simp only [hex]
    rw [hE] at hrun
    unfold exitStep at hrun
    obtain ⟨_, a, s1, _, h1, h2⟩ := run_bind_ok_inv hrun
    rw [run_get] at h1; cases h1
    have hh : s.atexit.handlers = [] := handlers_of_reach hC hx
    simp only [hh] at h2
    cases how with
    | main =>
      simp only [throwIllFormed] at h2
      exact absurd (show (throw _ : M StepRes).run o s = _ from h2) (by rw [SemM.run_throw]; simp)
    | status c => simp only at h2; exact absurd h2 (by rw [SemM.run_throw]; simp)
    | ret v =>
      rw [SemM.run_pure] at h2; cases h2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨hb', hcur.2 v hex, hS⟩
  | none =>
    obtain ⟨hp4, h2, hc, h4, h5⟩ := hs
    have hdb : Equiv.Corr.DeclsBuiltin m :=
      Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
    have hat := UBFreeOracleIndepB.declAttrsNilL_of_setting ⟨hp4, h2, hc, h4, h5⟩
    cases hd : m.decls[e.decl]? with
    | none =>
      exfalso
      simp only [envStep, hex, Module.decl?, hd] at hrun
      obtain ⟨_, _, _, _, h1, -⟩ := run_bind_ok_inv hrun
      exact absurd (show (throw _ : M Decl).run o s = _ from h1) (by rw [SemM.run_throw]; simp)
    | some dc =>
      obtain ⟨fn, hbi, hf⟩ := hdb _ _ hd
      have hmem : dc ∈ m.decls.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
      have hpa := (hat dc hmem).1
      have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
      simp only [envStep, hex, Module.decl?, hd, hbi, hr, pure_bind] at hrun
      cases hst : e.started with
      | true =>
        simp only [hst, ↓reduceIte] at hrun
        rw [SemM.run_pure] at hrun; cases hrun
        simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
        exact ⟨hb', hcur, hS⟩
      | false =>
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨_, as, s1, _, h1, hrun⟩ := run_bind_ok_inv hrun
        have e1 : s1.mem = s.mem := (mk_prelude fn e dc).run h1
        obtain ⟨_, s0, s2, _, hg, hrun⟩ := run_bind_ok_inv hrun
        rw [run_get] at hg; cases hg
        obtain ⟨_, r, s5, _, hw, hrun⟩ := run_bind_ok_inv hrun
        unfold withLimits at hw
        obtain ⟨_, mk, s3, _, ha, hw⟩ := run_bind_ok_inv hw
        have e3 : s3.mem = s1.mem := (mk_acc_actMark _).run ha
        obtain ⟨_, _, s3', _, hm, hw⟩ := run_bind_ok_inv hw
        rw [run_modify] at hm; cases hm
        obtain ⟨_, r', s4, _, hxr, hw⟩ := run_bind_ok_inv hw
        obtain ⟨_, _, s6, _, hel, hw⟩ := run_bind_ok_inv hw
        rw [SemM.run_pure] at hw; cases hw
        have hV := exec_av hf e dc as h0 (by simp only [StG.setActs]; rw [e3, e1]) hb hxr
        cases r with
        | ret v =>
          simp only at hrun
          obtain ⟨_, v1, s7, _, hbr, hr2⟩ := run_bind_ok_inv hrun
          have hv1 : v1 = v := by
            unfold builtinResult at hbr
            rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hpa] at hbr
            split at hbr
            · obtain ⟨_, _, _, _, hu, _⟩ := run_bind_ok_inv hbr
              exact absurd (show (throw _ : M Unit).run o s5 = _ from hu)
                (by rw [SemM.run_throw]; simp)
            · simp only [pure_bind, SemM.run_pure] at hbr; cases hbr; rfl
          subst hv1
          obtain ⟨_, _, s8, _, hpe, hr3⟩ := run_bind_ok_inv hr2
          rw [SemM.run_pure] at hr3; cases hr3
          simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
          exact ⟨hb', hV v1 rfl, hS⟩
        | exit c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hr2⟩ := run_bind_ok_inv hrun
          have hy := rets_beginExit e (.status c) _ _ _ _ _ hr2
          subst hy
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨hb', ⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩
        | trap =>
          exfalso
          simp only at hrun
          obtain ⟨_, _, s8, _, -, hr2⟩ := run_bind_ok_inv hrun
          exact absurd (show (throw _ : M StepRes).run o s8 = _ from hr2)
            (by rw [SemM.run_throw]; simp)
        | hang =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨hb', ⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩
        | next c =>
          simp only at hrun
          obtain ⟨_, _, s8, _, hpe, hrun⟩ := run_bind_ok_inv hrun
          rw [SemM.run_pure] at hrun; cases hrun
          simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
          exact ⟨hb', ⟨hcur.1, fun v hv => absurd hv (by simp)⟩, hS⟩

/-! ## Arm (a): a non-memory instruction -/

/-- **Arm (a)** (proved): an instruction that is no call, `alloca`, load or store keeps the
memory and the address table, and its value avoids `A` (`keeps_exec_vAvoid`, at the reached
table's `AddrsA A` from `addrsReach`; the instruction reads no `argv` level, `instUsesLoc_argv`). -/
theorem fnStepOpCase : FnStepOpCase := by
  intro m f args o A hC hB fr st s hx hE hP l y s' hrun x' hk
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hA : AddrsA A s.addrs := addrsReach m f args o A hC hB _ hx
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  rw [e2, e1] at hr2
  clear hrun hr1 h1 h2
  obtain ⟨i, hi, hnc, hna, hnl, hns⟩ := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc; exact absurd rfl (hnc c)
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc; exact absurd rfl (hna t cw count al sd)
  · rename_i i' _ _ hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
      (List.mem_of_getElem? hi)
    have hK := keeps_exec_vAvoid (mm := s.mem) {} m _ fn fr.blk fr.env i hiL hnc hnl hns hA hρ hu
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) >>= fun v =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨-, hm3, hv⟩ := hK o s _ _ _ rfl rfl h3
    refine ⟨fun b' hb' => by rw [hm3]; exact hE.1 b' hb', ⟨fun fn' hfn' => ?_, hE.2.1.2⟩, hE.2.2⟩
    rw [hfe] at hfn'; cases hfn'
    exact hρ.push (hv v rfl)
  · rename_i hc; rw [hi] at hc; cases hc

/-! ## Arm (d): a call -/

section
variable [Who] {A : List BlockId} {a : Addrs} {mm : Mem}
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepANoFragIntr (ArgOK keeps_opdEval_avoid keeps_checkArg_avoid
  keeps_evalCallArgs_avoid)

omit [Who] in
/-- The arguments of an F4 call (`callL4`) that does not read `@main`'s `argv` are `ArgOK`. -/
theorem argOK_of_callL4 {fn : Func} {c : Call} {ha : Bool} (hc : Equiv.Corr.callL4 ha c = true)
    (hu : ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k (.call c) = false) :
    ∀ x ∈ c.args, ArgOK fn x := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  intro x hx
  refine ⟨(hargs x hx).1.2, (hargs x hx).2, fun k hk => ?_⟩
  have := hu k hk
  simp only [Equiv.Corr.instUsesLoc, Inst.opdTys, Call.opdTys, List.any_append, List.any_map,
    Bool.or_eq_false_iff, List.any_eq_false] at this
  simpa using this.2 x hx

/-- The check pass of an F4 call's arguments against a callee side without attributes, from
registers that avoid `A` but for `argv`, which the call does not read: plain values that avoid
`A` (`ANoFragIntr`'s `keeps_checkCallArgs_avoid` at any such `ps`). -/
theorem keeps_checkCallArgs_av {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a)
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, ArgOK fn x) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧ ∀ v ∈ vs, VAvoid A v)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl, by simp⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat, hu⟩ := h _ List.mem_cons_self
    simp only at ho hat hu; subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Keeps.bind' (keeps_opdEval_avoid hρ hA o ho hu) fun v hv => ?_
    refine Keeps.bind' (keeps_checkArg_avoid _ hv) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_av hρ hA hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨ws, rfl, hws⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hws u hu⟩

/-- `evalCallArgs` of an F4 call without copies, at any pending refusal: values that avoid `A`. -/
theorem keeps_evalCallArgs_av (cfg : SemCfg) {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ)
    (hA : AddrsA A a) {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, ArgOK fn x) (pend : Option String) :
    Keeps a mm (fun vs => ∀ v ∈ vs, VAvoid A v) (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_av hρ hA hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_raiseRefused _ _)
    (mkeeps_raiseRefused _ _)) fun _ _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' hvs

/-- A refused call target: the arguments' check pass, then `unsupported` (no value). -/
theorem keeps_refusedTail_av {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a)
    {β : Type} {P : β → Prop} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    (args : List Arg) (h : ∀ x ∈ args, ArgOK fn x) (why : String) :
    Keeps a mm P (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β) := by
  refine Keeps.bind' (keeps_checkCallArgs_av hρ hA hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, _⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact Keeps.throw' _

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain: the target
refusal, or a call target whose arguments avoid `A`. -/
theorem keeps_beginTail_av (cfg : SemCfg) {fn : Func} {ρ : Env} (hρ : EnvAvoidL A fn ρ)
    (hA : AddrsA A a) {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    {args : List Arg} (h : ∀ x ∈ args, ArgOK fn x)
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ ∀ v ∈ tgt.args, VAvoid A v)
      (match tr with
        | some why => do
          let pre ← checkCallArgs ρ ps 0 args
          checkStoreBacks pre
          unsupported why
        | none => do
          let vs ← evalCallArgs cfg 0 ρ ps 0 args pend
          k vs
          pure (Sum.inl { code := code, args := vs, argTys := args.map (·.ty) }) :
        M (CallTarget ⊕ Val)) := by
  cases tr with
  | some why => exact keeps_refusedTail_av hρ hA hps args h why
  | none =>
    refine Keeps.bind' (keeps_evalCallArgs_av cfg hρ hA hps args h pend) fun vs hvs => ?_
    rw [hk, pure_bind]
    exact Keeps.pure' ⟨_, rfl, hvs⟩

/-- **`beginCall` at a defined or declared callee keeps the memory, and its call target's
arguments avoid `A`**: `UBFreeOracleIndepABeginCall.keeps_beginCall_callee` with `VAvoid A` (from
`EnvAvoidL` and `AddrsA`, at a call that does not read `argv`) in place of `VOwned`. -/
theorem keeps_beginCall_callee_av (cfg : SemCfg) (m : Module) (hm : Equiv.Corr.InF4L m)
    (hdecl : DeclAttrsNilL m) (fn : Func) {ρ : Env} (c : Call) (ha : Bool)
    (hc : Equiv.Corr.callL4 ha c = true) (hci : ∀ i, c.callee ≠ .intrinsic i)
    (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a) (hok : ∀ x ∈ c.args, ArgOK fn x) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ ∀ v ∈ tgt.args, VAvoid A v)
      (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hgetD : ∀ {ps : List ParamAttrs}, (∀ x ∈ ps, x = {}) → ∀ i, ps.getD i {} = {} := by
    intro ps h i
    simp only [List.getD_eq_getElem?_getD]
    cases hi : ps[i]? with
    | none => rfl
    | some a => exact h a (List.mem_of_getElem? hi)
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  cases callee with
  | intrinsic i => exact absurd rfl (hci i)
  | indirect _ => simp at hcal
  | defined f =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.funcs[f]? with
    | none =>
      simp only [codeTy, Module.func?, hg]
      exact Keeps.bind' (Q := fun _ => False) (Keeps.bind' (Q := fun _ => False)
        (Keeps.bind' (Q := fun _ => False) (Keeps.throw' _) fun _ h => h.elim) fun _ h => h.elim)
        fun _ h => h.elim
    | some g =>
      have hgm : g ∈ m.funcs := Array.mem_of_getElem? hg
      obtain ⟨hpa, hgr, -⟩ := UBFreeOracleIndepAFnStep.attrs_of hm hgm
      have hpa : ∀ x ∈ g.paramAttrs, x = {} := fun x hx => by
        simpa using List.all_eq_true.mp hpa x hx
      have hgv := UBFreeOracleIndepAFnStep.varargs_of hm hgm
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.func?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr, hgv, Bool.false_eq_true, ↓reduceIte]
        have hps' : ∀ i, (g.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          refine hgetD fun x hx => ?_
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          rw [hpa y hy]; rfl
        have hmis : abiMismatch (args.map (·.attrs)) {} (g.paramAttrs.map ParamAttrs.valueChecks) {}
            g.ty.params.length = none := by
          simp only [abiMismatch]
          rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
            simp only [List.all_eq_true] at hsite ⊢
            exact fun x hx => hsite x (List.mem_of_mem_take hx))]
          rfl
        have hrd := abiMismatchReads_none hmis
        have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hps' 0 args hat
        have hch : Call.copyCharge ⟨.defined f, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, Equiv.Sim.Call.siteAddrRefusal_nil 0 args hat, hch]
        exact keeps_beginTail_av cfg hρ hA hps' hok _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact keeps_refusedTail_av hρ hA (fun _ => rfl) args hok _
  | external d =>
    simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.decls[d]? with
    | none =>
      simp only [codeTy, Module.decl?, hg]
      exact Keeps.bind' (Q := fun _ => False) (Keeps.bind' (Q := fun _ => False)
        (Keeps.bind' (Q := fun _ => False) (Keeps.throw' _) fun _ h => h.elim) fun _ h => h.elim)
        fun _ h => h.elim
    | some dc =>
      obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.decl?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr]
        have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          rw [hpa a ha]; rfl
        have hps' := hgetD hps0
        have hpsV : ∀ i, (if dc.ty.varargs = true then
            varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
            else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          split
          · refine hgetD fun x hx => ?_
            simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
            rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
            · exact hps0 x (List.mem_map.mpr hx)
            · rfl
            · rw [(hok a (List.mem_of_mem_drop ha)).2.1]
          · exact hps'
        have hmis : abiMismatch (args.map (·.attrs)) {} (dc.paramAttrs.map ParamAttrs.valueChecks) {}
            dc.ty.params.length = none := by
          simp only [abiMismatch]
          rw [Equiv.Sim.HeapCallSim4.abiMismatchArgs_plain' hps' 0 _ (by
            simp only [List.all_eq_true] at hsite ⊢
            exact fun x hx => hsite x (List.mem_of_mem_take hx))]
          rfl
        have hrd := abiMismatchReads_none hmis
        have href := Equiv.Sim.HeapCallSim4.argsRefusal_plain' hpsV 0 args hat
        have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, none⟩ cfg = 0 := by
          simp only [Call.copyCharge, byvalBytes]
          refine Equiv.Sim.L.byvalBytes_plain _ _ 0 ?_
          simpa [List.all_map] using hat
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, hch]
        have hva' : ∀ vs : List Val, (fun _ : List Val => vaNoteCall dc.ty (Code.decl d) args) vs =
            (pure () : M Unit) := fun _ => by
          unfold vaNoteCall; split <;> rfl
        exact keeps_beginTail_av cfg hρ hA hpsV hok _ _ _ _ hva'
      · simp only [pure_bind]
        exact keeps_refusedTail_av hρ hA (fun _ => rfl) args hok _

/-- **`beginCall` at an F4 memory-intrinsic call** without the interpreter cap is a copy whose
result is `unit` (`UBFreeOracleIndepAMem.copyRun_beginCall_intr`), from registers that avoid `A`
but for `argv`, which the call does not read, in place of `NoNoprov` registers. -/
theorem copyRun_beginCall_intr_av (cfg : SemCfg) (hb : cfg.bulkLimit = none)
    (m : Module) (fn : Func) {ρ : Env} (c : Call) (ha : Bool) (hc : Equiv.Corr.callL4 ha c = true)
    (hci : ∃ i, c.callee = .intrinsic i) (hρ : EnvAvoidL A fn ρ) (hA : AddrsA A a)
    (hok : ∀ x ∈ c.args, ArgOK fn x) :
    CopyRun a mm (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨i, hci⟩ := hci
  subst hci
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hi : i = .memcpy ∨ i = .memmove ∨ i = .memset := by
    cases i <;> simp at hcal ⊢
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | ⟨rfl, _⟩ | rfl
    · decide
    · simp at hin
    · decide
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hR, vaTailTag, pure_bind, hb]
  refine CopyRun.keeps_bind' (keeps_evalCallArgs_avoid cfg hρ hA args hok) fun vs _ => ?_
  refine CopyRun.bind' (copyRun_intrExec i vs fty cfg hb hi) fun v mm₁ _ hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact CopyRun.pure' rfl

omit [Who] in
/-- A copy (`MemCopyOk`) keeps the block count: it keeps every block's record. -/
theorem size_of_memCopyOk {mm mm' : Mem} (h : MemCopyOk mm mm') :
    mm'.blocks.size = mm.blocks.size := by
  rw [show mm'.blocks = mm.blocks from Array.ext_getElem? fun i => h.metaEq i]

end

/-- **Arm (d)** (proved): a call. An intrinsic (`llvm.memcpy`/`memmove`/`memset`) is a copy
(`copyRun_beginCall_intr_av`), which keeps the block count, and pushes `unit`. A defined or
declared callee keeps the memory (`keeps_beginCall_callee_av`), the `tail` hide keeps the block
count (`size_hideMem`), and the new pending call's arguments, which are the suspended frame's
`callArgs`, avoid `A`. -/
theorem fnStepCallCase : FnStepCallCase := by
  intro m f args o A hC hB fr st s hx hE hP l y s' hrun x' hk
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hA : AddrsA A s.addrs := addrsReach m f args o A hC hB _ hx
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  rw [e2, e1] at hr2
  clear hrun hr1 h1 h2
  obtain ⟨c, hi⟩ := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
  have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
    (List.mem_of_getElem? hi)
  have hok := argOK_of_callL4 hiL hu
  obtain ⟨p, file, hs, -, -⟩ := id hC
  have hdecl : DeclAttrsNilL m := UBFreeOracleIndepB.declAttrsNilL_of_setting hs
  split at hr2
  · rename_i c' hc; rw [hi] at hc; cases hc
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    by_cases hci : ∃ i, c.callee = .intrinsic i
    · obtain ⟨-, hk3, hr⟩ := copyRun_beginCall_intr_av (a := s.addrs) (mm := s.mem) {} rfl m fn c _
        hiL hci hρ hA hok o s _ _ s3 rfl rfl h3
      cases hr _ rfl
      dsimp only at h4; rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      refine ⟨fun b' hb' => by rw [size_of_memCopyOk hk3]; exact hE.1 b' hb',
        ⟨fun fn' hfn' => ?_, hE.2.1.2⟩, hE.2.2⟩
      rw [hfe] at hfn'; cases hfn'
      exact hρ.push (.unit)
    · obtain ⟨-, hm3, hv⟩ := keeps_beginCall_callee_av (a := s.addrs) (mm := s.mem) {} m hm hdecl
        fn c _ hiL (fun i h => hci ⟨i, h⟩) hρ hA hok o s _ _ s3 rfl rfl h3
      obtain ⟨tgt, rfl, hargs⟩ := hv _ rfl
      obtain ⟨-, -, hbv⟩ := UBFreeOracleIndepAFnStep.attrs_of hm hfn
      have hcall : ∀ i v, tgt.args[i]? = some v → VAvoid A v ∨ ArgvC m tgt i :=
        fun i v hv => .inl (hargs v (List.mem_of_getElem? hv))
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        refine ⟨fun b' hb' => ?_, hcall, ?_⟩
        · show b' < (St.hideMem s3 true).blocks.size
          rw [size_hideMem, hm3]; exact hE.1 b' hb'
        · intro fr' hfr'
          rcases List.mem_cons.mp hfr' with rfl | hfr'
          · exact ⟨fun fn' hfn' => hE.2.1.1 fn' hfn', hargs⟩
          · exact hE.2.2 fr' hfr'
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        refine ⟨fun b' hb' => by rw [hm3]; exact hE.1 b' hb', hcall, ?_⟩
        intro fr' hfr'
        rcases List.mem_cons.mp hfr' with rfl | hfr'
        · exact ⟨fun fn' hfn' => hE.2.1.1 fn' hfn', hargs⟩
        · exact hE.2.2 fr' hfr'
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' hnc _ hc; rw [hi] at hc; cases hc; exact absurd rfl (hnc c)
  · rename_i hc; rw [hi] at hc; cases hc

/-! ## Arm (b'): a store -/

section
variable [Who] {A : List BlockId} {a : Addrs} {mm : Mem}
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepANoFragIntr (keeps_opdEval_avoid)

/-- **A store of F4 is a copy whose result is `unit`** (`UBFreeOracleIndepAMem.copyRun_store`),
from registers that avoid `A` but for `argv`, which the store does not read, in place of
`NoNoprov` registers. -/
theorem copyRun_store_av (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {ρ : Env} (t : Ty)
    (v p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true) (hρ : EnvAvoidL A fn ρ)
    (hA : AddrsA A a) (hv : Equiv.Corr.opdL4 v = true) (hp : Equiv.Corr.opdL4 p = true)
    (huv : ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k v = false)
    (hup : ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k p = false) :
    CopyRun a mm (· = Val.unit) (do
        let (ur, pz) ← checkInstEffect ρ (.store t v p al false none {})
        let w ← (Inst.store t v p al false none {}).exec ρ ur cfg.fp ((Inst.store t v p al false none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.store t v p al false none {}) w
        poisonInits pz
        nosyncLate m (.store t v p al false none {})
        pure w : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO := keeps_opdEval_avoid (a := a) (mm := mm) hρ hA
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false) (mkeeps_resolveR q n al false)
  refine CopyRun.get_bind' fun s _ _ => CopyRun.keeps_bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' (hO p hp hup) fun _ hw => Keeps.bind' (keeps_asPtr_avoid hw) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkWrite _ _) (mkeeps_checkWrite _ _)
  refine CopyRun.keeps_bind' (hO v hv huv) fun w _ => CopyRun.keeps_bind' (hO p hp hup) fun u hu =>
    CopyRun.keeps_bind' (keeps_asPtr_avoid hu) fun q _ => CopyRun.keeps_bind' (hR _ _ _) fun r _ => ?_
  refine CopyRun.bind' (CopyRun.memWrite' _ fun mm' h => memCopyOk_storeVia hmt h) fun _ mm₁ _ _ => ?_
  exact CopyRun.ofKeeps (Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' rfl)

end

/-- **Arm (b')** (proved): a store. It is a copy (`copyRun_store_av`), which keeps the block
count (`size_of_memCopyOk`) and the address table, and pushes `unit`. -/
theorem fnStepStoreCase : FnStepStoreCase := by
  intro m f args o A hC hB fr st s hx hE hP l y s' hrun x' hk
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hA : AddrsA A s.addrs := addrsReach m f args o A hC hB _ hx
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  rw [e2, e1] at hr2
  clear hrun hr1 h1 h2
  obtain ⟨t, v, p, al, vol, atm, sp, hi⟩ := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.store t v p al vol atm sp) = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
  have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
    (List.mem_of_getElem? hi)
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Option.isNone_iff_eq_none] at hiL
  obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hiL
  have huv : ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k v = false := fun k hk => by
    have := hu k hk
    simp only [Equiv.Corr.instUsesLoc, Inst.opdTys, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff] at this
    exact this.1
  have hup : ∀ k, ArgvL fn k → Equiv.Corr.opdIsLoc k p = false := fun k hk => by
    have := hu k hk
    simp only [Equiv.Corr.instUsesLoc, Inst.opdTys, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_false_iff] at this
    exact this.2
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t' cw count al' sd hc; rw [hi] at hc; cases hc
  · rename_i i' _ _ hc
    rw [hi] at hc; cases hc
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env (.store t v p al false none {})
        let w ← (Inst.store t v p al false none {}).exec fr.env ur ({} : SemCfg).fp
          ((Inst.store t v p al false none {}).i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env (.store t v p al false none {}) w
        poisonInits pz
        nosyncLate m (.store t v p al false none {})
        pure w : M Val) >>= fun w =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push w })) : M StepRes)).run o s
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, w, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨-, hk3, hw⟩ := copyRun_store_av (a := s.addrs) (mm := s.mem) {} m fn fr.blk t v p al
      hmt hρ hA hv hp huv hup o s _ _ _ rfl rfl h3
    cases hw w rfl
    refine ⟨fun b' hb' => by rw [size_of_memCopyOk hk3]; exact hE.1 b' hb',
      ⟨fun fn' hfn' => ?_, hE.2.1.2⟩, hE.2.2⟩
    rw [hfe] at hfn'; cases hfn'
    exact hρ.push (.unit)
  · rename_i hc; rw [hi] at hc; cases hc

/-! ## `FnStepCase` from its arms -/

/-- **`FnStepCase` from the six arms**: the frame's function and block are the ones `fnStep`
fetches (`func?_run`, `block?_run`), and its current instruction is a call, an `alloca`, a load,
a store, another instruction, or absent (the terminator). -/
theorem fnStepCase_of (hC : FnStepCallCase) (hAl : FnStepAllocaCase) (hL : FnStepLoadCase)
    (hS : FnStepStoreCase) (hO : FnStepOpCase) (hT : FnStepTermCase) : FnStepCase := by
  intro m f args o A hset hB fr st s hx hE l y s' hrun x' hk
  letI : Who := Who.main
  have hrun0 := hrun
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, -⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, _, h2, -⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, -⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  have hP : ∀ {P : Option Inst → Term → Prop}, P b.insts[fr.pc]? b.term →
      ∀ fn' b', m.funcs[fr.fn]? = some fn' → fn'.blocks[fr.blk]? = some b' →
        P b'.insts[fr.pc]? b'.term := by
    intro P h fn' b' h1' h2'
    rw [hfe] at h1'; cases h1'; rw [hb] at h2'; cases h2'; exact h
  have hgen : ∀ i' : Inst, b.insts[fr.pc]? = some i' → (∀ c, i' ≠ .call c) →
      (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) →
      (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) →
      (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp) → EnvAvoidAt m A (x', s') :=
    fun i' hi h1 h2 h3 h4 =>
      hO m f args o A hset hB fr st s hx hE (hP (P := fun i _ => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
        (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
        (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
        (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp)) ⟨i', hi, h1, h2, h3, h4⟩) l y s' hrun0 x' hk
  cases hi : b.insts[fr.pc]? with
  | none => exact hT m f args o A hset hB fr st s hx hE (hP (P := fun i _ => i = none) hi) l y s' hrun0 x' hk
  | some i =>
    cases i with
    | call c => exact hC m f args o A hset hB fr st s hx hE (hP (P := fun i _ => ∃ c, i = some (.call c)) ⟨c, hi⟩) l y s' hrun0 x' hk
    | alloca t cw n al sd =>
      exact hAl m f args o A hset hB fr st s hx hE (hP (P := fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd)) ⟨t, cw, n, al, sd, hi⟩) l y s' hrun0 x' hk
    | load t p al vol md atm sp =>
      exact hL m f args o A hset hB fr st s hx hE (hP (P := fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp))
        ⟨t, p, al, vol, md, atm, sp, hi⟩) l y s' hrun0 x' hk
    | store t v p al vol atm sp =>
      exact hS m f args o A hset hB fr st s hx hE (hP (P := fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp))
        ⟨t, v, p, al, vol, atm, sp, hi⟩) l y s' hrun0 x' hk
    | _ =>
      exact hgen _ hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)

/-! ## The assembly -/

/-- **The induction**: the six cases give `EnvAvoidAt` at every reached configuration. -/
theorem envAvoidAt_of_reach (hS : StartCase) (hI : InitCase) (hF : FnStepCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) {m : Module} {f : FnId} {args : M (List Val)}
    {o : Orc} {A : List BlockId} (hC : InSetting m f args o) (hB : ArgvBlocks m f args A)
    {x : MCfg} (hx : ReachL m f args o x) : EnvAvoidAt m A x := by
  induction hx with
  | start h => exact hS m f args o A hC hB _ _ _ h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, h2⟩ := run_map_ok h
      cases h2
      exact hI m f args o A hC hB cc st s hx ih l fr s' h1
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hF m f args o A hC hB fr st s hx ih l y s' h1 c' h2
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hE m f args o A hC hB e st s hx ih l y s' h1 c' h2
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hR m f args o A hC hB r fr st s hx ih l y s' h1 c' h2
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, h2⟩ := run_map_ok h
      exact hER m f args o A hC hB r e st s hx ih l y s' h1 c' h2

/-- **The environment frame clause** of the same invariant: a reached environment frame's
arguments avoid `A` (for `EnvMemJ4Stmt`; `EnvArgsAvoidReach` has this
text). -/
def EnvArgsReach : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o →
    ArgvBlocks m f args A → ∀ (e : EnvFrame) (st : List CallFrame) (s : St),
      ReachL m f args o (.exec (.env e) st, s) → ∀ v ∈ e.args, VAvoid A v

/-- **`EnvAvoidReach`** from the five step cases (the start case is `startCase`). -/
theorem envAvoidReach_of_cases (hI : InitCase) (hF : FnStepCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) : EnvAvoidReach :=
  fun _ _ _ _ _ hC hB _ _ _ hx =>
    (envAvoidAt_of_reach startCase hI hF hE hR hER hC hB hx).2.1.1

/-- **`EnvArgsReach`** from the same five step cases. -/
theorem envArgsReach_of_cases (hI : InitCase) (hF : FnStepCase) (hE : EnvStepCase)
    (hR : FnResumeCase) (hER : EnvResumeCase) : EnvArgsReach :=
  fun _ _ _ _ _ hC hB _ _ _ hx =>
    (envAvoidAt_of_reach startCase hI hF hE hR hER hC hB hx).2.1.1

/-- **`EnvAvoidReach` from `FnStepCase` alone** (every other case is proved). -/
theorem envAvoidReach_of_fnStep (hF : FnStepCase) : EnvAvoidReach :=
  envAvoidReach_of_cases initCase hF envStepCase fnResumeCase envResumeCase

/-- **`EnvArgsReach` from `FnStepCase` alone.** -/
theorem envArgsReach_of_fnStep (hF : FnStepCase) : EnvArgsReach :=
  envArgsReach_of_cases initCase hF envStepCase fnResumeCase envResumeCase

/-! ## Rule 6 -/

namespace UBFreeOracleIndepAEnvAvoidExamples

/-- **Instance**: below the bound (here `A = []` at the empty memory), the fresh block avoids
`A`. -/
example (k : BlockMeta) : VAvoid [] (.ptr (.val (Mem.empty.newBlock k).1)) :=
  vAvoid_newBlock (by simp) k

/-- **Mutation**: without the bound, the fresh block can be an argv block. With `A` the id of the
block `newBlock` returns next (`Mem.empty.blocks.size = 1`), the pointer to it does not avoid
`A`, which is the counterexample to `EnvAvoidReach` without `ArgvBlocks`' fourth conjunct. -/
example (k : BlockMeta) : ¬ VAvoid [Mem.empty.blocks.size] (.ptr (.val (Mem.empty.newBlock k).1)) := by
  intro h
  cases h with
  | ptr _ hp => exact hp.1 _ rfl (by simp [Mem.newBlock])

end UBFreeOracleIndepAEnvAvoidExamples

end Equiv.Whole.UBFreeOracleIndepAEnvAvoid

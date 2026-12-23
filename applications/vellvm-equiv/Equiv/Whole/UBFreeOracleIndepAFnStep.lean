import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepAOps
import Equiv.Whole.UBFreeOracleIndepAAux
import Equiv.Whole.UBFreeOracleIndepAMemRun
import Equiv.Sim.LCfg
import Equiv.Sim.EntryA
import Equiv.Ops.MemAllocaStep
import Equiv.Ops.HeapCallSite
import LLVM2Lean.IR.Concurrency.Bind.StepShape

/-!
# Helpers for `FnStepCase`

Status: **proved modulo two named hypotheses**. `fnStep_case_of` gives `FnStepCase`
(`UBFreeOracleIndepAReach`) from `UBFreeOracleIndepAAux.auxReach_stmt` and two named Props:

* `BeginCallOwnCase`: at a reached F4 call of a definition or declaration, `beginCall` returns a
  call target, keeps the memory (`MemKeeps`) and its arguments are owned at the caller's depth.
* `RetOwnCase`: at a reached `ret op` of an F4 definition, `op`'s value is owned at the depth the
  frame returns to ((R); in F4 a defined function's result is `tyL2`, so it holds no pointer).

Arms closed outright (no hypothesis): the two fetches (`func?_run`, `block?_run`), every non-call
instruction (`copyRun_exec_vOwned`, `.mem`), `alloca` (`allocaStep_ok`, `UBFreeOracleIndepAFrame`'s
`invOwn4_alloca` after the stack charge), intrinsic calls (`copyRun_beginCall_intr`,
`invOwn4_pushReg`), `br`/`condBr`/`switch` (`takeJump_ok`, `invOwn4_jump`), `ret void`
(`leave_ret_ok`, `invOwn4_leave`), `unreachable`, and the terminators outside F4 (contradiction
with `blockL4_of`). The defined/declared call arm uses `BeginCallOwnCase` then `invOwn4_callOut`;
the `ret op` arm uses `RetOwnCase` then `invOwn4_leave`.

**F4 clauses behind `leave`'s byte effects.** `leave` writes bytes only
through `exitParams` (`poisonParam`/`poisonRecorded` for `dead_on_return`/`dead_on_unwind`,
`finalizeInit` for `initializes`), the `noalias`/outer-attribute checks and `vaExit`. In
`leave_ret_ok` each is the identity by an F4 clause: `funcL4` (`attrs_of`: every parameter
attribute is `{}`, so `exitParams_plain` and `capRestr_plain`; `retAttrs = {}`, so no `noalias`
or outer check) and `sigL3?` (`varargs_of`: not varargs, so `leaveU_ret_eq` has no `vaExit`). The
only memory change left is `popFrame`. `initFn`'s (`checkAttrs`, `bindRoots`) are discharged in
`UBFreeOracleIndepAReachInit` (`paramAttrs_of_InF4L`, `mfix_bindRoots`) and `fnResume`'s
(`releaseCopies`/`freeCopy`, `callResult`) in `UBFreeOracleIndepAReachResume` (`FrameF4`:
`copyCharge = 0`, plain call site).
-/

namespace Equiv.Whole.UBFreeOracleIndepAFnStep
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

set_option autoImplicit false

/-- A frame change that keeps the memory frame count. -/
theorem invOwn4_frame {fr fr' : FnFrame} {st : List CallFrame} {s s' : St}
    (h : InvOwn4 (.exec (.fn fr) st, s)) (hm : s'.mem = s.mem)
    (henv : ∀ v ∈ fr'.env.toList, VOwned s.mem (fnCount (.fn fr :: st)) v)
    (hca : ∀ v ∈ fr'.callArgs, VOwned s.mem (fnCount (.fn fr :: st)) v) :
    InvOwn4 (.exec (.fn fr') st, s') := by
  obtain ⟨hM, hl, -, hS⟩ := h
  refine ⟨by rw [hm]; exact hM, by rw [hm]; exact hl, ⟨?_, ?_⟩, by rw [hm]; exact hS⟩
  · intro v hv; rw [hm]; exact henv v hv
  · intro v hv; rw [hm]; exact hca v hv

/-- Every value in the current frame's environment is owned at the frame count. -/
theorem env_owned {fr : FnFrame} {st : List CallFrame} {s : St}
    (h : InvOwn4 (.exec (.fn fr) st, s)) :
    ∀ (l : Nat) (w : Val), fr.env[l]? = some w → VOwned s.mem (fnCount (.fn fr :: st)) w :=
  fun _ _ hw => h.2.2.1.1 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hw))

/-- Setting `noModRef` on a list of blocks keeps the memory (`MemKeeps`). -/
theorem memKeeps_setNoModRef (bs : List BlockId) (v : Bool) :
    ∀ mm : Mem, MemKeeps mm (mm.setNoModRef bs v) := by
  induction bs with
  | nil => intro mm; exact memKeeps_refl mm
  | cons b bs ih =>
    intro mm
    simp only [Mem.setNoModRef, List.foldl_cons] at ih ⊢
    exact (memKeeps_modifyMeta mm b (fun k => { k with noModRef := v }) fun _ => rfl).trans (ih _)

/-- Hiding (or revealing) the innermost frame for a tail call keeps the memory. -/
theorem memKeeps_hideMem (s : St) (h : Bool) : MemKeeps s.mem (s.hideMem h) :=
  (memKeeps_setFrameHidden s.mem h).trans (memKeeps_setNoModRef _ _ _)

variable [Who]
set_option linter.unusedSectionVars false

/-- The function fetch of `fnStep` succeeds exactly at a defined function and keeps the state. -/
theorem func?_run {m : Module} {f : FnId} {o : Orc} {s s' : St} {l : List Event} {fn : Func}
    (h : (m.func? f : M Func).run o s = .ret l (.ok fn, s')) : m.funcs[f]? = some fn ∧ s' = s := by
  unfold Module.func? at h
  split at h
  · rw [run_pure] at h; cases h; exact ⟨by assumption, rfl⟩
  · unfold throwIllFormed at h; cases h

/-- The block fetch of `fnStep` succeeds exactly at a defined block and keeps the state. -/
theorem block?_run {fn : Func} {k : Label} {o : Orc} {s s' : St} {l : List Event} {b : Block}
    (h : (fn.block? k : M Block).run o s = .ret l (.ok b, s')) : fn.blocks[k]? = some b ∧ s' = s := by
  unfold Func.block? at h
  split at h
  · rw [run_pure] at h; cases h; exact ⟨by assumption, rfl⟩
  · unfold throwIllFormed at h; cases h

/-! ## Fetch facts, F4 shape facts and the step pieces -/


omit [Who] in
theorem funcL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

omit [Who] in
theorem blockL4_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

theorem allocaStep_ok {cfg : SemCfg} {ρ : Env} {st sd : Bool} {t : Ty} {cw : Nat} {count : Opd}
    {al : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (hc : Equiv.Corr.opdL4 count = true)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v)
    (h : (allocaStep cfg ρ st sd t cw count al : M Val).run o s = .ret l (.ok v, s')) :
    ∃ (B : Option Nat) (n size al' c : Nat) (mm1 : Mem) (p : Ptr), s.mem.charge B n = .ok mm1 ∧
      mm1.alloca size al' sd c = .ok (p, s'.mem) ∧ v = .ptr (.val p) := by
  unfold allocaStep at h
  obtain ⟨_, w, s1, _, h1, h⟩ := run_bind_ok_inv h
  have e1 := ((keeps_opdEval (a := s.addrs) (mm := s.mem) hρ count hc) o s _ _ s1 rfl rfl h1).2.1
  obtain ⟨_, w2, s2, _, h2, h⟩ := run_bind_ok_inv h
  have e2 : s2.mem = s1.mem := (mkeeps_asInt cw w).run h2
  obtain ⟨_, n, s3, _, h3, h⟩ := run_bind_ok_inv h
  have e3 : s3.mem = s2.mem := (mkeeps_getDefined _ w2).run h3
  have hjp : ∀ {s4 : St} {l4 : List Event}, s4.mem = s.mem → (do
      let c ← chooseInt
      stackWrite (Stack.charge cfg.budget (cfg.cost.alloca st (n.toNat * t.allocSize)))
      let p ← LHeap.access ‹Who› (CReq.alloca (n.toNat * t.allocSize) (alignOr t al) sd c)
      pure (Val.ptr (PPtr.val p)) : M Val).run o s4 = .ret l4 (.ok v, s') →
      ∃ (B : Option Nat) (n size al' c : Nat) (mm1 : Mem) (p : Ptr), s.mem.charge B n = .ok mm1 ∧
        mm1.alloca size al' sd c = .ok (p, s'.mem) ∧ v = .ptr (.val p) := by
    intro s4 l4 e4 h
    obtain ⟨_, c, s5, _, h5, h⟩ := run_bind_ok_inv h
    rw [SemM.run_choose] at h5; cases h5
    obtain ⟨_, _, s6, _, h6, h⟩ := run_bind_ok_inv h
    rw [stackWrite_charge, run_memWrite] at h6
    split at h6
    · rename_i mm1 hch
      cases h6
      obtain ⟨_, p, s7, _, h7, h⟩ := run_bind_ok_inv h
      rw [access_mem, memAccess_alloca, run_liftMem] at h7
      split at h7
      · rename_i p' mm2 hal
        cases h7
        rw [run_pure] at h; cases h
        exact ⟨_, _, _, _, _, mm1, p, by rw [← e4]; exact hch, hal, rfl⟩
      · cases h7
    · cases h6
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    exact absurd hu (by simp [ub, SemM.run_throw])
  · exact hjp (by rw [e3, e2, e1]) h
theorem leave_ret_ok {fn : Func} {ρ : Env} {v : Val} {o : Orc} {s s' : St} {l : List Event}
    {y : StepRes} (hva : fn.ty.varargs = false) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hra : fn.retAttrs = {})
    (h : (leave fn ρ (.ret v) : M StepRes).run o s = .ret l (.ok y, s')) :
    y = .inr (.inl (.ret v)) ∧ s.mem.popFrame = .ok s'.mem := by
  rw [leave_eq] at h
  obtain ⟨_, u, s1, _, h1, h2⟩ := run_bind_ok_inv h
  rw [run_pure] at h2; cases h2
  refine ⟨rfl, ?_⟩
  have hw : (fn.outerWhy? ρ v).isSome = false := by
    rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl
  have hn : (fn.retAttrs.noalias && v.nonNullPtr) = false := by
    rw [hra]; rfl
  rw [leaveU_ret_eq fn ρ v hva] at h1
  split at h1
  · exact absurd h1 (by simp [ub, SemM.run_throw])
  · simp only [Equiv.Sim.L.exitParams_plain _ _ hpa, Equiv.Sim.L.capRestr_plain _ hpa, hn, hw,
      Bool.false_and, Bool.false_eq_true, ite_false, pure_bind, popFrame_mem, bind_assoc] at h1
    obtain ⟨_, _, s2, _, h3, h4⟩ := run_bind_ok_inv h1
    rw [run_memWrite] at h3
    split at h3
    · rename_i mm hp
      cases h3
      obtain ⟨_, _, s5, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [SemM.run_modify] at h5; cases h5
      rw [run_pure] at h6; cases h6
      exact hp
    · cases h3

theorem takeJump_ok {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump} {d : Nat} {o : Orc}
    {s s' : St} {l : List Event} {cf : CallFrame}
    (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned s.mem d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), s.addrs.globals[g]? = some p ∧ p.blk = b) →
      BlkLive s.mem b ∧ ∀ i, FrameOwns s.mem i b → i < d)
    (hj : Equiv.Corr.jumpL4 j = true)
    (h : (takeJump fn fr ρ [] [] j : M CallFrame).run o s = .ret l (.ok cf, s')) :
    s'.mem = s.mem ∧ ∃ fr' : FnFrame, cf = .fn fr' ∧ (∀ v ∈ fr'.env.toList, VOwned s.mem d v) ∧
      fr'.callArgs = [] := by
  unfold takeJump at h
  obtain ⟨_, tb, s1, _, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨-, rfl⟩ := block?_run h1
  obtain ⟨_, vs, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  rw [run_pure] at hB; cases hB
  have hρ' : ∀ (l : Nat) (w : Val), (ρ ++ ([] : List Val).toArray)[l]? = some w → VOwned s1.mem d w := by
    simpa using hρ
  obtain ⟨-, hm, hv⟩ := keeps_opdEvalList_vOwned hρ' hG j.args hj o _ _ _ _ rfl rfl h2
  refine ⟨hm, _, rfl, fun v hv' => ?_, rfl⟩
  simp only [Env.jump, List.nil_append, Array.toList_append, List.mem_append] at hv'
  rcases hv' with hv' | hv'
  · have hv2 : v ∈ ρ := Array.mem_toList_iff.mp (List.mem_of_mem_take (by simpa using hv'))
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv2
    exact hρ i _ (Array.getElem?_eq_getElem hi)
  · exact hv vs rfl v (by simpa using hv')

attribute [local semwalk] mkeeps_ub mkeeps_throwIllFormed mkeeps_unsupported mkeeps_asInt
  mkeeps_getDefined in
omit [Who] in
theorem mkeeps_asCond (w : Nat) (why : String) (v : Val) :
    Fixes (StG.mem (H := Mem)) (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; semwalk (disch := rfl)

omit [Who] in
theorem varargs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.ty.varargs = false := by
  have h := hm.2
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem] at h
  have h2 := h.2 fn hfn
  split at h2
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2 <;> rw [h2]
  · simp only [Bool.not_eq_true', Bool.and_eq_true] at h2
    exact h2.1.1

omit [Who] in
theorem attrs_of {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} ∧ fn.paramAttrs.all (·.byval.isNone) = true := by
  have h := funcL4_of hm hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨List.all_eq_true.mpr fun x hx => by rw [h.1.1.2 x hx]; rfl, h.1.1.1.2,
    List.all_eq_true.mpr fun x hx => by rw [h.1.1.2 x hx]; rfl⟩

omit [Who] in
/-- An `opdL` operand (`condBr`'s, `switch`'s) is an `opdL4` one. -/
theorem opdL4_of_opdL : ∀ o : Opd, Equiv.Corr.opdL o = true → Equiv.Corr.opdL4 o = true
  | .loc _, _ => rfl
  | .const (.int _ _), _ => rfl
  | .const (.undef (.int _)), _ => rfl
  | .const (.poison (.int _)), _ => rfl
  | .const (.undef (.ptr _)), h | .const (.undef (.void)), h | .const (.undef (.byte _)), h
  | .const (.undef (.fp _)), h | .const (.undef (.vec _ _)), h | .const (.undef (.arr _ _)), h
  | .const (.undef (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.poison (.ptr _)), h | .const (.poison (.void)), h | .const (.poison (.byte _)), h
  | .const (.poison (.fp _)), h | .const (.poison (.vec _ _)), h | .const (.poison (.arr _ _)), h
  | .const (.poison (.struct _ _)), h => by simp [Equiv.Corr.opdL] at h
  | .const (.null _), h | .const (.zero _), h | .const (.global _ _), h | .const (.vec _ _), h
  | .const (.arr _ _), h | .const (.struct _ _), h | .const (.func _), h | .const (.extern _), h
  | .const (.blockaddr _ _), h | .const (.bin ..), h | .const (.cast ..), h
  | .const (.gep ..), h => by simp [Equiv.Corr.opdL] at h

theorem checkAttrs_empty (w : String) (v : Val) :
    (checkAttrs w ({} : ParamAttrs) v : M Val) = ValMd.applyPoison {} v := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp

omit [Who] in
theorem decl?_run {m : Module} {d : DeclId} {o : Orc} {s s' : St} {l : List Event} {dc : Decl}
    (h : (m.decl? d : M Decl).run o s = .ret l (.ok dc, s')) : s' = s := by
  unfold Module.decl? at h
  split at h
  · rw [run_pure] at h; cases h; rfl
  · unfold throwIllFormed at h; cases h

theorem retAttrs_run {m : Module} {t : CallTarget} {o : Orc} {s s' : St} {l : List Event}
    {r : ParamAttrs} (h : (t.retAttrs m : M ParamAttrs).run o s = .ret l (.ok r, s')) : s' = s := by
  unfold CallTarget.retAttrs Code.retAttrs at h
  split at h
  · obtain ⟨_, fn, s1, _, h1, h2⟩ := run_bind_ok_inv h
    obtain ⟨-, rfl⟩ := func?_run h1
    rw [run_pure] at h2; cases h2; rfl
  · obtain ⟨_, dc, s1, _, h1, h2⟩ := run_bind_ok_inv h
    cases decl?_run h1
    rw [run_pure] at h2; cases h2; rfl
  · rw [run_pure] at h; cases h; rfl

theorem invOwn4_jump {fn : Func} {fr : FnFrame} {st : List CallFrame} {s s4 s' : St} {j : Jump}
    {o : Orc} {l : List Event} {cf : CallFrame}
    (hI : InvOwn4 (.exec (.fn fr) st, s))
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), s.addrs.globals[g]? = some p ∧ p.blk = b) →
      BlkLive s.mem b ∧ ∀ i, FrameOwns s.mem i b → i < fnCount (.fn fr :: st))
    (hm : s4.mem = s.mem) (ha : s4.addrs = s.addrs) (hj : Equiv.Corr.jumpL4 j = true)
    (h : (takeJump fn fr fr.env [] [] j : M CallFrame).run o s4 = .ret l (.ok cf, s')) :
    InvOwn4 (.exec cf st, s') := by
  have hρ := env_owned hI
  rw [← hm] at hρ; rw [← hm, ← ha] at hG
  obtain ⟨hm', fr', rfl, henv, hca⟩ := takeJump_ok hρ hG hj h
  exact invOwn4_frame hI (hm'.trans hm) (by rw [← hm]; exact henv) (by rw [hca]; simp)

/-- **The returned operand owns nothing in the returning frame** ((R), named hypothesis). At a
reached `ret` terminator of an F4 definition, the operand's value is owned at the depth the frame
returns to. In F4 it holds because a defined function's result is `tyL2` (an integer, no pointer
leaf, `sigL3?`). Its proof needs a typing invariant of the reached registers, which this file does
not have. -/
def RetOwnCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s) →
      ∀ (fn : Func) (b : Block) (op : Opd), m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
        b.term = .ret (some op) →
        ∀ l v s', (haveI : Who := Who.main; (op.eval fr.env : M Val)).run o s = .ret l (.ok v, s') →
          VOwned s.mem (fnCount st) v

/-- **`beginCall` at a defined or declared callee** (named hypothesis). At a reached F4 call of a
definition or declaration, `beginCall` gives a call target, keeps the memory (`MemKeeps`), and the
target's arguments are owned at the caller's depth. -/
def BeginCallOwnCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s) →
      ∀ (fn : Func) (c : Call), m.funcs[fr.fn]? = some fn →
        Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true → (∀ i, c.callee ≠ .intrinsic i) →
        ∀ l r s', (haveI : Who := Who.main;
            (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run o s = .ret l (.ok r, s') →
          ∃ tgt, r = .inl tgt ∧ MemKeeps s.mem s'.mem ∧
            ∀ v ∈ tgt.args, VOwned s.mem (fnCount (.fn fr :: st)) v

omit [Who] in
theorem fnStep_case_of (hAux : UBFreeOracleIndepAAux.auxReach_stmt) (hBC : BeginCallOwnCase)
    (hR : RetOwnCase) : FnStepCase := by
  intro m f args o hC fr st s hx hI l y s' hrun x' hk
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨hins, hterm⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  have hG := UBFreeOracleIndepAAux.hG_of_globOk (hAux m f args o hC _ hx).2
    (fnCount (.fn fr :: st))
  have hρ := env_owned hI
  dsimp only at hG
  split at hr2
  · rename_i c hc
    have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    have hρN : ∀ (l : Nat) (w : Val), fr.env[l]? = some w → NoNoprov w :=
      fun l w hw => noNoprov_of_vLive (hρ l w hw).1
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    by_cases hci : ∃ i, c.callee = .intrinsic i
    · obtain ⟨-, hk3, hr⟩ := copyRun_beginCall_intr {} rfl m fn fr.env c _ hiL hci hρN o s2 _ _ s3
        rfl rfl h3
      cases hr _ rfl
      dsimp only at h4; rw [run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      exact invOwn4_pushReg hI hk3 (vOwned_of_noLeaf .unit fun q hq => by cases hq)
    · obtain ⟨tgt, rfl, hk3, hargs⟩ := hBC m f args o hC fr st s2 hx hI fn c hfe hiL
        (fun i h => hci ⟨i, h⟩) _ _ _ h3
      obtain ⟨-, -, hbv⟩ := attrs_of hm hfn
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        exact invOwn4_callOut hI (hk3.trans (memKeeps_hideMem s3 true)) hargs (fun v hv => hv) rfl
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        exact invOwn4_callOut hI hk3 hargs (fun v hv => hv) rfl
  · rename_i t cw count al sd hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.alloca t cw count al sd) = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true'] at hiL
    obtain ⟨⟨-, hcnt⟩, hsd⟩ := hiL
    subst hsd
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨B, n, size, al', c, mm1, p, hch, hal, rfl⟩ :=
      allocaStep_ok hcnt (fun l w hw => noNoprov_of_vLive (hρ l w hw).1) h3
    have hI1 := invOwn4_keeps hI (s' := { s2 with mem := mm1 }) (memKeeps_charge hch)
    exact invOwn4_alloca (s := { s2 with mem := mm1 }) hI1 hal (fun v hv => by
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hv
      exact hv) rfl
  · rename_i i hnc hna hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
    have hx' := copyRun_exec_vOwned {} m _ fn fr.blk fr.env i hiL
      (fun c h => hnc c h) hρ hG
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env i
        let v ← i.exec fr.env ur ({} : SemCfg).fp (i.i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) >>= fun v =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s2
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
    rw [run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    exact invOwn4_fnStep_copy hI hx' h3
  · have hρN : ∀ (l : Nat) (w : Val), fr.env[l]? = some w → NoNoprov w :=
      fun l w hw => noNoprov_of_vLive (hρ l w hw).1
    obtain ⟨hpa, hra, -⟩ := attrs_of hm hfn
    split at hr2
    · rename_i j hj
      obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      rw [run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      rw [hj] at hterm
      exact invOwn4_jump hI hG rfl rfl hterm h3
    · rename_i c t e hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, ht⟩, he⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval (a := s2.addrs) (mm := s2.mem) hρN c
        (opdL4_of_opdL c hco) o s2 _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (mkeeps_asCond 1 _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond 1 _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      exact invOwn4_jump hI hG (hm4.trans hm3) (ha4.trans ha3) (by split <;> assumption) h7
    · rename_i w c dflt cs hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, hjd⟩, hcs⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval (a := s2.addrs) (mm := s2.mem) hρN c
        (opdL4_of_opdL c hco) o s2 _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (mkeeps_asCond w _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond w _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      have hjj : Equiv.Corr.jumpL4 (((cs.find? (·.1 == cv)).map (·.2)).getD dflt) = true := by
        cases hf : cs.find? (·.1 == cv) with
        | none => simpa using hjd
        | some p => simpa using List.all_eq_true.mp hcs p (List.mem_of_find?_eq_some hf)
      exact invOwn4_jump hI hG (hm4.trans hm3) (ha4.trans ha3) hjj h7
    · obtain ⟨rfl, hp⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra hr2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      refine invOwn4_leave hI hp fun v hv => ?_
      rcases hv with hv | hv <;> cases hv
      exact vOwned_of_noLeaf .unit fun q hq => by cases hq
    · rename_i op hc
      rw [hc] at hterm
      obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      have hv0 := hR m f args o hC fr st s2 hx hI fn b op hfe hb hc _ _ _ h3
      obtain ⟨-, hm3, -⟩ := keeps_opdEval (a := s2.addrs) (mm := s2.mem) hρN op hterm o s2 _ _ s3
        rfl rfl h3
      obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [hra, checkAttrs_empty] at h5
      have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAReachResume.mfix_applyPoison v0).run h5
      have hsub := UBFreeOracleIndepAReachResume.rets_applyPoison v0 o s3 _ _ _ h5
      obtain ⟨rfl, hp⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra h6
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      have e : s4.mem = s2.mem := hm4.trans hm3
      have hI4 : InvOwn4 (.exec (.fn fr) st, s4) := invOwn4_keeps hI (by rw [e]; exact memKeeps_refl _)
      refine invOwn4_leave hI4 hp fun w hw => ?_
      rcases hw with hw | hw <;> cases hw
      rw [e]; exact hsub _ _ hv0
    · exact absurd hr2 (by simp [ub, SemM.run_throw])
    all_goals (rename_i hc; rw [hc] at hterm; simp [Equiv.Corr.termL4] at hterm)

end Equiv.Whole.UBFreeOracleIndepAFnStep

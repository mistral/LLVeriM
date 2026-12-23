import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.UBFreeOracleIndepAFnStepRet
import Equiv.Whole.UBFreeOracleIndepAFnStepRetEnv
import Equiv.Whole.UBFreeOracleIndepAStepAlloc

/-!
# `FnStepCase0`

`FnStepCase0` is the last named hypothesis of
`UBFreeOracleIndepARootOff.rootOff0_of_reach`.

**The dispatcher** (`fnStepCase0_of_arms`): `fnStep`'s fetches, then a case split on the
instruction at `pc` (a call, an `alloca`, another instruction) or, past the last one, on the
terminator (`br`/`condBr`/`switch`, `ret`, `unreachable`; the other terminators are not F4,
`termL4`). Each arm is the whole `FnStepCase0` restricted to its shape (`ArmCase0`).

**Proved arms.**
* `ret` (`leave`, `leave_ret_ok`): the result goes back onto the suspended frames, which keep
  `FrOk`, and `rootOff0W_ret` only needs the returned value to be a `RootVal0`. A `ret void`
  returns `.unit`. A `ret op` returns `applyPoison {}` of the operand's value
  (`retAttrs = {}`, `checkAttrs_empty`), which is `IntV` at a placed frame (`intV_ret`, from
  `PlacedReachStmt`): integer-only, so a `RootVal0` (`intV_rootVal0`), kept by `rets_applyPoison0`.
  No reached-state invariant of the caller is needed.
* `unreachable`: `ub`, no successor.

* `alloca` (`allocaArm0`): the pushed value is a new block's pointer at offset 0
  (`rets_allocaStep0`, `alloca_off0`), a root value whatever its slot names.

**Open arms** (named Props): `CallArm0` (a call: intrinsic, or a call out with
`CallOk` for `free`), `InstArm0` (every non-call, non-alloca instruction `some i`; a root slot
is bound only by a `select` of roots, `select_args_roots`), and `JumpArm0`
(`takeJump`'s new environment: the inherited prefix plus φ arguments, `Scope.jump_scope`).
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFn

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep Equiv.Whole.UBFreeOracleIndepARootOff

set_option autoImplicit false

/-- An integer-only value is a root value (no pointer in it). -/
theorem intV_rootVal0 {v : Val} (h : IntV v) : RootVal0 v := by
  refine ⟨fun q hq => ?_, fun a r sl ts hq => ?_⟩ <;> cases h <;> cases hq

/-- `Mem.alloca` returns a new block's pointer at offset 0. -/
theorem alloca_off0 {mm mm' : Mem} {size align : Nat} {sd : Bool} {c : Nat} {q : Ptr}
    (h : mm.alloca size align sd c = .ok (q, mm')) : q.off = 0 := by
  unfold Mem.alloca at h
  split at h
  · cases h
  · split at h
    · cases h
    · unfold Mem.alloc at h
      split at h
      · simp only [Mem.newBlock, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        rw [← (Prod.mk.inj h).1]
      · cases h

section
variable [Who]

/-- **`alloca`'s value is a root value** (a new block at offset 0), whatever its slot. -/
theorem rets_allocaStep0 (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) : Rets RootVal0 (allocaStep cfg ρ st sd t cw count al : M Val) := by
  unfold allocaStep
  refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun n => ?_
  dsimp only
  have key : Rets RootVal0 (do
      let c ← chooseInt
      stackWrite (Stack.charge cfg.budget (cfg.cost.alloca st (n.toNat * t.allocSize)))
      let p ← LHeap.access ‹Who› (CReq.alloca (n.toNat * t.allocSize) (alignOr t al) sd c)
      pure (Val.ptr (PPtr.val p)) : M Val) := by
    refine Rets.bind fun c => Rets.bind fun _ => ?_
    intro o s l v s' h
    obtain ⟨_, q, s1, _, h1, h2⟩ := run_bind_ok_inv h
    rw [run_pure] at h2; cases h2
    rw [access_mem, memAccess_alloca, run_liftMem] at h1
    split at h1
    · rename_i q' mm2 hal
      cases h1
      exact ⟨fun q h => by cases h; exact alloca_off0 hal, fun _ _ _ _ h => by cases h⟩
    · cases h1
  split
  · exact Rets.bind fun _ => key
  · exact key

end

/-- **One arm of `FnStepCase0`**: `FnStepCase0` at the frames whose function and block satisfy
`sel` (the shape of the instruction at `pc`, or of the terminator). -/
def ArmCase0 (sel : Func → Block → FnFrame → Prop) : Prop :=
  ∀ p ws m f args o, InSetting0 p ws m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) →
      RootOff0W (Equiv.Corr.lower p) ws m (.exec (.fn fr) st, s) →
      ∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → sel fn b fr →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → RootOff0W (Equiv.Corr.lower p) ws m (x', s')

/-- The call arm. -/
def CallArm0 : Prop := ArmCase0 fun _ b fr => ∃ c, b.insts[fr.pc]? = some (.call c)

/-- The `alloca` arm. -/
def AllocaArm0 : Prop :=
  ArmCase0 fun _ b fr => ∃ t cw count al sd, b.insts[fr.pc]? = some (.alloca t cw count al sd)

/-- The arm of the other instructions. -/
def InstArm0 : Prop :=
  ArmCase0 fun _ b fr => ∃ i, b.insts[fr.pc]? = some i ∧ (∀ c, i ≠ .call c) ∧
    ∀ t cw count al sd, i ≠ .alloca t cw count al sd

/-- The jump arm (`br`, `condBr`, `switch`). -/
def JumpArm0 : Prop :=
  ArmCase0 fun _ b fr => b.insts[fr.pc]? = none ∧
    ((∃ j, b.term = .br j) ∨ (∃ c t e, b.term = .condBr c t e) ∨
      ∃ w c dflt cs, b.term = .switch w c dflt cs)

/-- **The `alloca` arm**: the pushed value is a new block's pointer at offset 0
(`rets_allocaStep0`), a root value whatever its slot names. -/
theorem allocaArm0 : AllocaArm0 := by
  intro p ws m f args o _ fr st s _ hI fn b hfe hb hs l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨t, cw, count, al, sd, hc⟩ := hs
  unfold fnStep at hrun
  obtain ⟨_, fn', s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe', rfl⟩ := func?_run h1
  rw [hfe] at hfe'; cases hfe'
  obtain ⟨_, b', s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb', rfl⟩ := block?_run h2
  rw [hb] at hb'; cases hb'
  simp only [hc] at hr2
  obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
  have hv : RootVal0 v := rets_allocaStep0 _ _ _ _ _ _ _ _ o _ _ _ _ h3
  rw [run_pure] at h4; cases h4
  simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
  refine ⟨?_, trivial, trivial⟩
  intro c hcm
  rcases List.mem_cons.1 hcm with rfl | hcm
  · exact frRootOff0_push (hI.1 (.fn fr) (List.mem_cons_self ..)) rfl rfl rfl
      fun _ _ _ _ _ => hv
  · exact hI.1 c (List.mem_cons_of_mem _ hcm)

/-- **`FnStepCase0` from its open arms**; the `alloca`, `ret` and `unreachable` arms are proved. -/
theorem fnStepCase0_of_arms (hP : UBFreeOracleIndepAFnStepRet.PlacedReachStmt)
    (hCa : CallArm0) (hIn : InstArm0) (hJ : JumpArm0) :
    FnStepCase0 := by
  intro p ws m f args o hC0 fr st s2 hx hI l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨file, hset, hst0, hlib, -⟩ := id hC0
  have hC : InSetting m f args o := ⟨p, file, hset, hst0, hlib⟩
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hst : ∀ c ∈ st, FrOk (Equiv.Corr.lower p) ws m c :=
    fun c h => hI.1 c (List.mem_cons_of_mem _ h)
  have hrun0 := hrun
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨-, hterm⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  have arm := fun (sel : Func → Block → FnFrame → Prop) (h : ArmCase0 sel) (hs : sel fn b fr) =>
    h p ws m f args o hC0 fr st s2 hx hI fn b hfe hb hs l y s' hrun0 x' hk
  split at hr2
  · rename_i c hc
    exact arm _ hCa ⟨c, hc⟩
  · rename_i t cw count al sd hc
    exact arm _ allocaArm0 ⟨t, cw, count, al, sd, hc⟩
  · rename_i i hnc hna hc
    exact arm _ hIn ⟨i, hc, hnc, hna⟩
  · rename_i hc
    obtain ⟨hpa, hra, -⟩ := attrs_of hm hfn
    split at hr2
    · rename_i j hj
      exact arm _ hJ ⟨hc, .inl ⟨j, hj⟩⟩
    · rename_i c t e hj
      exact arm _ hJ ⟨hc, .inr (.inl ⟨c, t, e, hj⟩)⟩
    · rename_i w c dflt cs hj
      exact arm _ hJ ⟨hc, .inr (.inr ⟨w, c, dflt, cs, hj⟩)⟩
    · obtain ⟨rfl, -⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra hr2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact rootOff0W_ret hst rootVal0_unit
    · rename_i op hj
      obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨fn', hfe', hpl⟩ := hP m f args o hC fr st s2 hx
      rw [hfe] at hfe'; cases hfe'
      have hv0 : IntV v0 :=
        UBFreeOracleIndepAFnStepRet.intV_ret (UBFreeOracleIndepAFnStepRet.wf_of_setting hC) hm hfe
          hpl hb hj h3
      obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [hra, checkAttrs_empty] at h5
      have hv : RootVal0 v := rets_applyPoison0 v0 o s3 _ _ _ h5 (intV_rootVal0 hv0)
      obtain ⟨rfl, -⟩ := leave_ret_ok (varargs_of hm hfn) hpa hra h6
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact rootOff0W_ret hst hv
    · exact absurd hr2 (by simp [ub, SemM.run_throw])
    all_goals (rename_i hj; rw [hj] at hterm; simp [Equiv.Corr.termL4] at hterm)

/-- **`rootOff0_stmt`** from the open arms: `rootOff0_of_reach` with the five proved cases. -/
theorem rootOff0_of_arms (hP : UBFreeOracleIndepAFnStepRet.PlacedReachStmt) (hCa : CallArm0)
    (hIn : InstArm0) (hJ : JumpArm0) : rootOff0_stmt :=
  rootOff0_of_reach startCase0 initCase0 (fnStepCase0_of_arms hP hCa hIn hJ) envStepCase0
    fnResumeCase0 envResumeCase0

/-- **`FreeArgOff0Stmt`** from the open arms. -/
theorem freeArgOff0_of_arms (hP : UBFreeOracleIndepAFnStepRet.PlacedReachStmt) (hCa : CallArm0)
    (hIn : InstArm0) (hJ : JumpArm0) : FreeArgOff0Stmt :=
  freeArgOff0_of_rootOff0 (rootOff0_of_arms hP hCa hIn hJ)

/-- **`PlacedReachStmt` discharged**: as `UBFreeOracleIndepAFinal` does,
`placedReach_of` at the proved `frameSteps_setting`. -/
theorem placedReach : UBFreeOracleIndepAFnStepRet.PlacedReachStmt :=
  UBFreeOracleIndepAFnStepRetPlaced.placedReach_of UBFreeOracleIndepAFnStepRetEnv.frameSteps_setting

/-- **`FnStepCase0` from the three open arms** (`hP` discharged by `placedReach`). -/
theorem fnStepCase0_of_arms3 (hCa : CallArm0) (hIn : InstArm0) (hJ : JumpArm0) : FnStepCase0 :=
  fnStepCase0_of_arms placedReach hCa hIn hJ

/-- `rootOff0_stmt` from the three open arms. -/
theorem rootOff0_of_arms3 (hCa : CallArm0) (hIn : InstArm0) (hJ : JumpArm0) : rootOff0_stmt :=
  rootOff0_of_arms placedReach hCa hIn hJ

/-- **`FreeArgOff0Stmt`** from the three open arms. -/
theorem freeArgOff0_of_arms3 (hCa : CallArm0) (hIn : InstArm0) (hJ : JumpArm0) : FreeArgOff0Stmt :=
  freeArgOff0_of_arms placedReach hCa hIn hJ

/-- `UBFreeOracleIndepARootOff`'s restated `FreeArgOff0Stmt` is `UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt` (same text,
two namespaces): the type that `stepSimA_alloc_of_rootOff` and
`UBFreeOracleIndepAFinal.stepSimA_of_open` take. -/
theorem freeArgOff0_stepAlloc (h : FreeArgOff0Stmt) :
    UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt := h

/-- The export at `UBFreeOracleIndepAStepAlloc`'s type, from the three open arms. -/
theorem freeArgOff0_stepAlloc_of_arms3 (hCa : CallArm0) (hIn : InstArm0) (hJ : JumpArm0) :
    UBFreeOracleIndepAStepAlloc.FreeArgOff0Stmt :=
  freeArgOff0_stepAlloc (freeArgOff0_of_arms3 hCa hIn hJ)

end Equiv.Whole.UBFreeOracleIndepARootOffFn

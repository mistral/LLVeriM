import Equiv.Whole.UBFreeOracleIndepAEnvAvoid

/-!
# Oracle independence (A): the load, `alloca` and terminator arms

It proves three of the six arm Props of
`UBFreeOracleIndepAEnvAvoid.FnStepCase`, as stated there (`FnStepAt` instances), with no
restatement:

* `fnStepLoadCase : FnStepLoadCase`: a load keeps the memory and the table and pushes a value
  without pointers (`keeps_load_av`, `vAvoid_of_intV`).
* `fnStepAllocaCase : FnStepAllocaCase`: an `alloca` charges the stack (block records unchanged)
  and appends one block, so the bound on the argv blocks is kept, and the fresh pointer is to block
  `s.mem.blocks.size`, which is above every argv block (`allocaStep_av`).
* `fnStepTermCase : FnStepTermCase`: `br`/`condBr`/`switch` keep the memory and push φ-values that
  avoid `A` (`takeJump_av`); `ret` pops the frame, which keeps the block count (`size_popFrame`),
  and its value avoids `A` (`keeps_opdEval_vAvoid`, then `rets_applyPoison_av`); `unreachable` is
  `ub`; the other terminators are not F4 (`blockL4_of`).

Operands are read through `keeps_opdEval_vAvoid` at the reached table's `AddrsA A`
(`addrsReach`): F4 reads no `@main` `argv` level (`instUsesLoc_argv`, `termUsesLoc_argv`), so each
register it reads avoids `A` (`EnvAvoidL`). `UBFreeOracleIndepAFnStep.allocaStep_ok` needs
`NoNoprov` of every register, which `EnvAvoidL` does not give at the `argv` level, hence
`allocaStep_av`; likewise `UBFreeOracleIndepAMem.keeps_load`, hence `keeps_load_av`.

**Status: proofs**, with no `sorry`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAEnvAvoid

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAStepMem
open Equiv.Whole.UBFreeOracleIndepAOps (Keeps)

set_option autoImplicit false

/-! ## Operands of a terminator -/

/-- An operand of a terminator that reads no `ArgvL` level reads a register that avoids `A`. -/
theorem envAvoidL_termOpd {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ)
    {t : Term} (hu : ∀ k, ArgvL fn k → Equiv.Corr.termUsesLoc k t = false) {o : Opd} {ty : Ty}
    (ho : (o, ty) ∈ t.opdTys .void) : ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v := by
  rintro l v rfl hv
  refine h.get hv fun hk => ?_
  have := hu l hk
  simp only [Equiv.Corr.termUsesLoc, Bool.or_eq_false_iff] at this
  have h2 := List.any_eq_false.mp this.1 _ ho
  simp [Equiv.Corr.opdIsLoc] at h2

/-- A φ-value of a jump of a terminator that reads no `ArgvL` level reads a register that avoids
`A`. -/
theorem envAvoidL_jumpArg {A : List BlockId} {fn : Func} {ρ : Env} (h : EnvAvoidL A fn ρ)
    {t : Term} (hu : ∀ k, ArgvL fn k → Equiv.Corr.termUsesLoc k t = false) {j : Jump}
    (hj : j ∈ t.jumps) : ∀ o ∈ j.args, ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v := by
  rintro o ho l v rfl hv
  refine h.get hv fun hk => ?_
  have := hu l hk
  simp only [Equiv.Corr.termUsesLoc, Bool.or_eq_false_iff] at this
  have h2 := List.any_eq_false.mp this.2 j hj
  exact h2 (List.any_eq_true.mpr ⟨_, ho, by simp [Equiv.Corr.opdIsLoc]⟩)

/-! ## Block counts -/

/-- `popFrame` ends the frame's blocks, which keeps the block count. -/
theorem size_popFrame {mm mm' : Mem} (h : mm.popFrame = .ok mm') :
    mm'.blocks.size = mm.blocks.size := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · cases h; exact Mem.size_endAll _ _

/-- The stack charge changes the byte counters only. -/
theorem blocks_charge {mm mm' : Mem} {B : Option Nat} {n : Nat} (h : mm.charge B n = .ok mm') :
    mm'.blocks = mm.blocks := by
  unfold Mem.charge at h
  split at h
  · cases h; rfl
  · cases h

/-- **A frame that moved on in place** (same function, block count not smaller, registers and
pending arguments avoiding `A`) keeps `EnvAvoidAt`, the suspended frames being unchanged. -/
theorem envAvoidAt_fn {m : Module} {A : List BlockId} {fr fr' : FnFrame} {st : List CallFrame}
    {s s' : St} {fn : Func} (hE : EnvAvoidAt m A (.exec (.fn fr) st, s))
    (hfe : m.funcs[fr.fn]? = some fn) (hsz : s.mem.blocks.size ≤ s'.mem.blocks.size)
    (hfn : fr'.fn = fr.fn) (hρ : EnvAvoidL A fn fr'.env) (hca : ∀ v ∈ fr'.callArgs, VAvoid A v) :
    EnvAvoidAt m A (.exec (.fn fr') st, s') := by
  refine ⟨fun b hb => Nat.lt_of_lt_of_le (hE.1 b hb) hsz, ⟨fun fn' hfn' => ?_, hca⟩, hE.2.2⟩
  rw [hfn, hfe] at hfn'
  cases hfn'
  exact hρ

section
variable [Who]

/-! ## `alloca` -/

/-- **`allocaStep`'s run** (`UBFreeOracleIndepAFnStep.allocaStep_ok` with the count operand
avoiding `A` in place of `NoNoprov` of every register): a stack charge, then an `alloca`, whose
pointer is the result. -/
theorem allocaStep_av {A : List BlockId} {cfg : SemCfg} {ρ : Env} {st sd : Bool} {t : Ty}
    {cw : Nat} {count : Opd} {al : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (ha : AddrsA A s.addrs) (hc : Equiv.Corr.opdL4 count = true)
    (hρ : ∀ l v, count = .loc l → ρ[l]? = some v → VAvoid A v)
    (h : (allocaStep cfg ρ st sd t cw count al : M Val).run o s = .ret l (.ok v, s')) :
    ∃ (B : Option Nat) (n size al' c : Nat) (mm1 : Mem) (p : Ptr), s.mem.charge B n = .ok mm1 ∧
      mm1.alloca size al' sd c = .ok (p, s'.mem) ∧ v = .ptr (.val p) := by
  unfold allocaStep at h
  obtain ⟨_, w, s1, _, h1, h⟩ := run_bind_ok_inv h
  have e1 := ((keeps_opdEval_vAvoid (mm := s.mem) ha count hc hρ) o s _ _ s1 rfl rfl h1).2.1
  obtain ⟨_, w2, s2, _, h2, h⟩ := run_bind_ok_inv h
  have e2 : s2.mem = s1.mem := (UBFreeOracleIndepAMem.mkeeps_asInt cw w).run h2
  obtain ⟨_, n, s3, _, h3, h⟩ := run_bind_ok_inv h
  have e3 : s3.mem = s2.mem := (UBFreeOracleIndepAMem.mkeeps_getDefined _ w2).run h3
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
        rw [SemM.run_pure] at h; cases h
        exact ⟨_, _, _, _, _, mm1, p, by rw [← e4]; exact hch, hal, rfl⟩
      · cases h7
    · cases h6
  dsimp only at h
  split at h
  · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    exact absurd hu (by simp [ub, SemM.run_throw])
  · exact hjp (by rw [e3, e2, e1]) h

/-! ## Jumps -/

/-- **`takeJump`'s run** at registers that avoid `A` but `argv`, and φ-values that read no
`argv`: the memory is kept, and the target frame is of the same function, its registers avoid `A`
but `argv` (`EnvAvoidL.jump`), and it has no pending call arguments. -/
theorem takeJump_av {A : List BlockId} {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump} {o : Orc}
    {s s' : St} {l : List Event} {cf : CallFrame}
    (ha : AddrsA A s.addrs) (hρ : EnvAvoidL A fn ρ) (hj : Equiv.Corr.jumpL4 j = true)
    (hargs : ∀ o ∈ j.args, ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v)
    (h : (takeJump fn fr ρ [] [] j : M CallFrame).run o s = .ret l (.ok cf, s')) :
    s'.mem = s.mem ∧ ∃ fr' : FnFrame, cf = .fn fr' ∧ fr'.fn = fr.fn ∧ EnvAvoidL A fn fr'.env ∧
      fr'.callArgs = [] := by
  unfold takeJump at h
  obtain ⟨_, tb, s1, _, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨-, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h1
  obtain ⟨_, vs, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  rw [SemM.run_pure] at hB; cases hB
  have e : (ρ ++ ([] : List Val).toArray) = ρ := by simp
  rw [e] at h2
  have hK : Keeps s1.addrs s1.mem (fun vs => ∀ v ∈ vs, VAvoid A v)
      (Opd.evalList ρ j.args : M (List Val)) :=
    UBFreeOracleIndepAOps.Keeps.mapM'
      (Pa := fun o => Equiv.Corr.opdL4 o = true ∧ ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v)
      (fun o ho => keeps_opdEval_vAvoid ha o ho.1 ho.2) j.args
      (fun o ho => ⟨List.all_eq_true.mp hj o ho, hargs o ho⟩)
  obtain ⟨-, hm, hv⟩ := hK o _ _ _ _ rfl rfl h2
  exact ⟨hm, _, rfl, rfl, hρ.jump _ fun v hv' => hv vs rfl v (by simpa using hv'), rfl⟩

end

/-! ## Arm (c): `alloca` -/

/-- **Arm (c)** (proved): `fnStep` at an `alloca`. The count operand reads no `argv` level
(`instUsesLoc_argv`), so `allocaStep_av` applies; the stack charge keeps the block records
(`blocks_charge`) and the `alloca` appends one block (`Mem.alloca_eq_ok`), whose pointer is to
block `s.mem.blocks.size`, above every argv block (`EnvAvoidAt`'s bound). -/
theorem fnStepAllocaCase : FnStepAllocaCase := by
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
  obtain ⟨t0, cw0, n0, al0, sd0, hi⟩ := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.alloca t0 cw0 n0 al0 sd0) =
        true := List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
      (List.mem_of_getElem? hi)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true'] at hiL
    obtain ⟨⟨-, hcnt⟩, -⟩ := hiL
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨B, n, size, al', c, mm1, p, hch, hal, rfl⟩ :=
      allocaStep_av hA hcnt (hρ.opd hu (t := .int cw0) (by simp [Inst.opdTys])) h3
    have hb1 := blocks_charge hch
    obtain ⟨_, _, _, -, -, -, hp, hm'⟩ := Mem.alloca_eq_ok hal
    subst hp
    have hsz : s'.mem.blocks.size = s.mem.blocks.size + 1 := by rw [hm', ← hb1]; simp
    refine envAvoidAt_fn hE hfe (by omega) rfl (hρ.push (.ptr _ (PAvoid.val fun h => ?_))) hE.2.1.2
    have := hE.1 _ h
    simp only [hb1] at this
    exact Nat.lt_irrefl _ this
  · rename_i i' _ hna hc; rw [hi] at hc; cases hc; exact absurd rfl (hna _ _ _ _ _)
  · rename_i hc; rw [hi] at hc; cases hc

/-! ## Arm (e): the terminator -/

/-- **Arm (e)** (proved): `fnStep` past the block's last instruction. `br`/`condBr`/`switch`:
`takeJump_av` (after `keeps_opdEval_vAvoid` and `asCond` for the condition, which keep the memory
and the table). `ret`: `leave_ret_ok` (`popFrame` keeps the block count), and the result is `unit`
or the operand's value after `applyPoison`, which avoids `A`. `unreachable`: `ub`. The other
terminators are not F4. -/
theorem fnStepTermCase : FnStepTermCase := by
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
  have hi : b.insts[fr.pc]? = none := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨-, hterm⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hu := termUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  obtain ⟨hpa, hra, -⟩ := UBFreeOracleIndepAFnStep.attrs_of hm hfn
  have hva := UBFreeOracleIndepAFnStep.varargs_of hm hfn
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' _ _ hc; rw [hi] at hc; cases hc
  · split at hr2
    · rename_i j hj
      rw [hj] at hterm hu
      obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      obtain ⟨hm3, fr', rfl, hfn', hρ', hca⟩ :=
        takeJump_av hA hρ hterm (envAvoidL_jumpArg hρ hu (by simp [Term.jumps])) h3
      exact envAvoidAt_fn hE hfe (by rw [hm3]; exact Nat.le_refl _) hfn' hρ' (by rw [hca]; simp)
    · rename_i c t e hc
      rw [hc] at hterm hu
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, ht⟩, he⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval_vAvoid (a := s.addrs) (mm := s.mem) hA c
        (UBFreeOracleIndepAFnStep.opdL4_of_opdL c hco)
        (envAvoidL_termOpd hρ hu (ty := .int 1) (by simp [Term.opdTys])) o s _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAFnStep.mkeeps_asCond 1 _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond 1 _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      have hA4 : AddrsA A s4.addrs := by rw [ha4, ha3]; exact hA
      obtain ⟨hm5, fr', rfl, hfn', hρ', hca⟩ := takeJump_av hA4 hρ (by split <;> assumption)
        (by split <;> exact envAvoidL_jumpArg hρ hu (by simp [Term.jumps])) h7
      exact envAvoidAt_fn hE hfe (by rw [hm5, hm4, hm3]; exact Nat.le_refl _) hfn' hρ'
        (by rw [hca]; simp)
    · rename_i w c dflt cs hc
      rw [hc] at hterm hu
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, hjd⟩, hcs⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨ha3, hm3, -⟩ := keeps_opdEval_vAvoid (a := s.addrs) (mm := s.mem) hA c
        (UBFreeOracleIndepAFnStep.opdL4_of_opdL c hco)
        (envAvoidL_termOpd hρ hu (ty := .int w) (by simp [Term.opdTys])) o s _ _ s3 rfl rfl h3
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAFnStep.mkeeps_asCond w _ cv0).run h5
      have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond w _ cv0).run h5
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      have hA4 : AddrsA A s4.addrs := by rw [ha4, ha3]; exact hA
      have hjj : Equiv.Corr.jumpL4 (((cs.find? (·.1 == cv)).map (·.2)).getD dflt) = true ∧
          ((cs.find? (·.1 == cv)).map (·.2)).getD dflt ∈ (Term.switch w c dflt cs).jumps := by
        cases hf : cs.find? (·.1 == cv) with
        | none => simpa [Term.jumps] using hjd
        | some p =>
          refine ⟨by simpa using List.all_eq_true.mp hcs p (List.mem_of_find?_eq_some hf), ?_⟩
          simp only [Option.map_some, Option.getD_some, Term.jumps, List.mem_cons, List.mem_map]
          exact .inr ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
      obtain ⟨hm5, fr', rfl, hfn', hρ', hca⟩ :=
        takeJump_av hA4 hρ hjj.1 (envAvoidL_jumpArg hρ hu hjj.2) h7
      exact envAvoidAt_fn hE hfe (by rw [hm5, hm4, hm3]; exact Nat.le_refl _) hfn' hρ'
        (by rw [hca]; simp)
    · obtain ⟨rfl, hp⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra hr2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨fun b' hb' => by rw [size_popFrame hp]; exact hE.1 b' hb', VAvoid.unit, hE.2.2⟩
    · rename_i op hc
      rw [hc] at hterm hu
      obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨-, hm3, hv0⟩ := keeps_opdEval_vAvoid (a := s.addrs) (mm := s.mem) hA op hterm
        (envAvoidL_termOpd hρ hu (ty := .void) (by simp [Term.opdTys])) o s _ _ s3 rfl rfl h3
      obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [hra, UBFreeOracleIndepAFnStep.checkAttrs_empty] at h5
      have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAReachResume.mfix_applyPoison v0).run h5
      have hv := rets_applyPoison_av A v0 o s3 _ _ _ h5 (hv0 v0 rfl)
      obtain ⟨rfl, hp⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra h6
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨fun b' hb' => by rw [size_popFrame hp, hm4, hm3]; exact hE.1 b' hb', hv, hE.2.2⟩
    · exact absurd hr2 (by simp [ub, SemM.run_throw])
    all_goals (rename_i hc; rw [hc] at hterm; simp [Equiv.Corr.termL4] at hterm)

/-! ## Arm (b): a load -/

section
variable [Who]
open Equiv.Whole.UBFreeOracleIndepAMem in
/-- **A load's run** (`UBFreeOracleIndepAMem.keeps_load` with the pointer operand avoiding `A` in
place of `NoNoprov` of every register): the memory and the table are kept, and the result has no
pointer (`IntV`). -/
theorem keeps_load_av (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {A : List BlockId}
    {a : Addrs} {mm : Mem} (ha : AddrsA A a)
    (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true)
    (hp : Equiv.Corr.opdL4 p = true) (hρ : ∀ l v, p = .loc l → ρ[l]? = some v → VAvoid A v) :
    Keeps a mm IntV (do
        let (ur, pz) ← checkInstEffect ρ (.load t p al false {} none {})
        let v ← (Inst.load t p al false {} none {}).exec ρ ur cfg.fp ((Inst.load t p al false {} none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.load t p al false {} none {}) v
        poisonInits pz
        nosyncLate m (.load t p al false {} none {})
        pure v : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO := keeps_opdEval_vAvoid (mm := mm) ha p hp hρ
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false) (mkeeps_resolveR q n al false)
  refine Keeps.get_bind' fun s _ _ => ?_
  refine Keeps.bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' hO fun v hv => Keeps.bind' (keeps_asPtr_avoid hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkRead _ _) (mkeeps_checkRead _ _)
  · refine Keeps.bind' hO fun v hv => Keeps.bind' (keeps_asPtr_avoid hv) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => ?_
    have hL : ∀ bar, Keeps a mm IntV (do
        let v ← memRead fun mm => (mm.maskUnread r.fst x.fst).loadViaUB bar { } t r.fst r.snd
        ({ } : ValMd).apply v : M Val) := fun bar =>
      Keeps.bind' (Keeps.memRead' _ fun v hv => intV_loadViaUB hmt hv) fun v hv => by
        rw [Equiv.Sim.InstrF3.apply_empty v hv.noPtrTop]; exact Keeps.pure' hv
    refine Keeps.bind' (Q := IntV) ?_ fun v hv => ?_
    · split
      · exact Keeps.get_bind' fun _ _ _ => hL _
      · exact hL _
    · exact Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' hv

omit [Who] in
/-- A value without pointers avoids every `A`. -/
theorem vAvoid_of_intV {A : List BlockId} {v : Val} (h : UBFreeOracleIndepAMem.IntV v) : VAvoid A v := by
  induction h with
  | int w v => exact .int w v
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
end

/-- **Arm (b)** (proved): a load keeps the memory and the table (`keeps_load_av`), so the argv
blocks stay below the block count, and pushes a value without pointers (`vAvoid_of_intV`). -/
theorem fnStepLoadCase : FnStepLoadCase := by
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
  obtain ⟨t0, p0, al0, vol0, md0, atm0, sp0, hi⟩ := hP fn b hfe hb
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  have hbm : b ∈ fn.blocks := Array.mem_of_getElem? hb
  obtain ⟨hins, -⟩ := UBFreeOracleIndepAFnStep.blockL4_of hm hfn hbm
  have hρ : EnvAvoidL A fn fr.env := hE.2.1.1 fn hfe
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' _ _ hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.load t0 p0 al0 vol0 md0 atm0 sp0) =
        true := List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    have hu := instUsesLoc_argv hm (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
      (List.mem_of_getElem? hi)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hiL
    obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hiL
    have hK := keeps_load_av (mm := s.mem) {} m fn fr.blk hA fr.env t0 p0 al0 hmt hp
      (hρ.opd hu (t := .ptr ({} : AccSpace).via) (by simp [Inst.opdTys]))
    have hr3 : ((do
        let (ur, pz) ← checkInstEffect fr.env (.load t0 p0 al0 false {} none {})
        let v ← (Inst.load t0 p0 al0 false {} none {}).exec fr.env ur ({} : SemCfg).fp
          ((Inst.load t0 p0 al0 false {} none {}).i2pSlice fn fr.blk) m.target
        checkCasWrite fr.env (.load t0 p0 al0 false {} none {}) v
        poisonInits pz
        nosyncLate m (.load t0 p0 al0 false {} none {})
        pure v : M Val) >>= fun v =>
          (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s
        = .ret l2 (.ok y, s') := by
      simpa only [bind_assoc, pure_bind] using hr2
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨-, hm3, hv⟩ := hK o s _ _ _ rfl rfl h3
    exact envAvoidAt_fn hE hfe (Nat.le_of_eq (by rw [hm3])) rfl (hρ.push (vAvoid_of_intV (hv v rfl))) hE.2.1.2
  · rename_i hc; rw [hi] at hc; cases hc

end Equiv.Whole.UBFreeOracleIndepAEnvAvoid

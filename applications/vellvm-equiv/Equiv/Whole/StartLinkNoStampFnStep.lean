import Equiv.Whole.StartLinkNoStampProof

/-! # startlink (c4): `noStamp_reach4_stmt`, the `fnStep` case

It proves `StartLinkNoStampProof.FnStepCase`, the
case Prop as stated in `StartLinkNoStampProof` (no restatement), in the six arms of
`UBFreeOracleIndepAEnvAvoid.fnStepCase_of` (call, `alloca`, load, store, other instruction,
terminator). Each arm reuses the `EnvAvoid` step lemma at `A = []`:

* `A = []` makes the address-table premise trivial (`addrsA_nil`) and the register premise
  `EnvAvoidL [] fn ρ` follows from `FnNS` (`EnvAvoidL.of_all`).
* An `alloca`'s result `.ptr (.val p)` avoids `[]` whatever `p` is, so no block bound is needed.
* A load's result has no pointer (`vAvoid_of_intV`), a store's and a memory intrinsic's is `unit`.
* A call's new pending arguments avoid `[]` (`keeps_beginCall_callee_nsB`, a copy of
  `keeps_beginCall_callee_av` over `InF4B`), and the suspended frame's `calleeLate` is `{}`
  (`calleeLate_emptyB`, a copy of `UBFreeOracleIndepAStack.calleeLate_empty` over `InF4B`).
* A jump's frame has the φ-values pushed (`takeJump_ns`) and `calleeLate = {}`; `ret`'s value
  avoids `[]` (`rets_applyPoison_av`).

The arms conclude `MNS`; `fnStepCase` adds the exit-handler clause once (`keeps_fnStep`).

The `InF4L` lemmas the arms use are re-proved from `InF4B` (they only read `bodyL4?`, or the
non-variadic signatures).
-/

namespace Equiv.Whole.StartLinkNoStampProof

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
open Equiv.Whole.UBFreeOracleIndepAStepMem (keeps_exec_vAvoid keeps_opdEval_vAvoid)
open Equiv.Whole.UBFreeOracleIndepAEnvAvoid (argOK_of_callL4 copyRun_beginCall_intr_av
  copyRun_store_av size_hideMem rets_applyPoison_av allocaStep_av keeps_load_av vAvoid_of_intV
  keeps_beginTail_av keeps_refusedTail_av)

set_option autoImplicit false

/-! ## `InF4B` facts (the `InF4L` lemmas that read only `bodyL4?` or the signatures) -/

theorem InF4B.funcL4 {m : Module} (hm : InF4B m) {fn : Func} (hfn : fn ∈ m.funcs) :
    Equiv.Corr.funcL4 false fn = true := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  exact h.2 fn hfn

theorem InF4B.blockL4 {m : Module} (hm : InF4B m) {fn : Func} (hfn : fn ∈ m.funcs)
    {b : Block} (hb : b ∈ fn.blocks) :
    b.insts.all (Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn)) = true ∧
      Equiv.Corr.termL4 b.term = true := by
  have h := hm.funcL4 hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨k, hk⟩ := Equiv.Corr.mem_zipIdx_of_mem (Array.mem_toList_iff.mpr hb)
  have h2 := h.1.2 _ hk
  simp only [Equiv.Corr.blockL4, Bool.and_eq_true] at h2
  exact ⟨h2.1.2, h2.2⟩

theorem InF4B.attrs {m : Module} (hm : InF4B m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} ∧
      fn.paramAttrs.all (·.byval.isNone) = true := by
  have h := hm.funcL4 hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨List.all_eq_true.mpr fun x hx => by rw [h.1.1.2 x hx]; rfl, h.1.1.1.2,
    List.all_eq_true.mpr fun x hx => by rw [h.1.1.2 x hx]; rfl⟩

theorem InF4B.paramAttrs {m : Module} (hm : InF4B m) {fn : Func} (hfn : fn ∈ m.funcs) :
    ∀ a ∈ fn.paramAttrs, a = {} := by
  have h := hm.funcL4 hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

theorem InF4B.argvUnused {m : Module} (hm : InF4B m) {fn : Func} (hfn : fn ∈ m.funcs.toList) :
    Equiv.Corr.argvUnusedL fn = true := by
  have h := hm.funcL4 (Array.mem_toList_iff.mp hfn)
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true] at h
  exact h.2

theorem InF4B.blockUsesLoc_argv {m : Module} (hm : InF4B m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) {b : Block} (hb : b ∈ fn.blocks.toList) :
    ∀ k, ArgvL fn k → Equiv.Corr.blockUsesLoc k b = false := by
  rintro k ⟨rfl, hn, hl⟩
  have h := hm.argvUnused hfn
  simp only [Equiv.Corr.argvUnusedL, hn, hl, bne_self_eq_false, Bool.false_or, Bool.not_eq_true',
    List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h b hb)

theorem InF4B.instUsesLoc_argv {m : Module} (hm : InF4B m) {fn : Func}
    (hfn : fn ∈ m.funcs.toList) {b : Block} (hb : b ∈ fn.blocks.toList) {i : Inst} (hi : i ∈ b.insts) :
    ∀ k, ArgvL fn k → Equiv.Corr.instUsesLoc k i = false := by
  intro k hk
  have h := hm.blockUsesLoc_argv hfn hb k hk
  simp only [Equiv.Corr.blockUsesLoc, Bool.or_eq_false_iff, List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr (h.1 i hi)

/-- **Declarations without attributes**, from the statement's premises
(`UBFreeOracleIndepB.declAttrsNilL_of_setting` without the rest of `UBFreeF4.Setting`). -/
theorem declAttrsNilL_of {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : DeclAttrsNilL m := by
  obtain ⟨ws, hCW⟩ := hc.1
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F4 p hp
  intro dc hdc
  obtain ⟨d, hd⟩ := Array.getElem?_of_mem (Array.mem_toList_iff.mp hdc)
  obtain ⟨vd, -, hr, hok⟩ := Equiv.Sim.HeapDeclF4.declRel_of_mem hCW hD hd
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

/-- An F4 callee makes no late claims (`UBFreeOracleIndepAStack.calleeLate_empty` over `InF4B`). -/
theorem calleeLate_emptyB {m : Module} (hm : InF4B m) (hde : DeclAttrsNilL m)
    {site : Bool} (hsite : site = false) (args : List Val) (code : Code) :
    CalleeLate.of m args site code = {} := by
  subst hsite
  unfold CalleeLate.of
  split
  · split
    · rename_i fn hf
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      rw [UBFreeOracleIndepAStack.returnedParams_nil _ _ _ _ (hm.paramAttrs hfn),
        (hm.attrs hfn).2.1]; rfl
    · rfl
  · split
    · rename_i dc hd
      have := hde dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd))
      rw [UBFreeOracleIndepAStack.returnedParams_nil _ _ _ _ this.1]; rfl
    · rfl
  · rfl

/-! ## Registers -/

theorem env_push {ρ : Env} (h : ∀ v ∈ ρ.toList, VAvoid [] v) {v : Val} (hv : VAvoid [] v) :
    ∀ w ∈ (ρ.push v).toList, VAvoid [] w := by
  intro w hw
  rw [Array.toList_push, List.mem_append] at hw
  rcases hw with hw | hw
  · exact h w hw
  · rw [List.mem_singleton] at hw; subst hw; exact hv

theorem env_jump {ρ : Env} (h : ∀ v ∈ ρ.toList, VAvoid [] v) (n : Nat) {vs : List Val}
    (hvs : ∀ v ∈ vs, VAvoid [] v) : ∀ w ∈ (Env.jump ρ n vs).toList, VAvoid [] w := by
  intro w hw
  have hw' : w ∈ Env.jump ρ n vs := Array.mem_toList_iff.mp hw
  obtain ⟨k, hk⟩ := Array.getElem?_of_mem hw'
  rw [Env.getElem?_jump] at hk
  split at hk
  · exact h w (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))
  · exact hvs w (List.mem_of_getElem? hk)

theorem reg_of {ρ : Env} (h : ∀ v ∈ ρ.toList, VAvoid [] v) :
    ∀ (o : Opd) l v, o = .loc l → ρ[l]? = some v → VAvoid [] v :=
  fun _ _ v _ hv => h v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hv))


/-! ## The call arm's `beginCall` (`keeps_beginCall_callee_av` over `InF4B`) -/

section
variable [Who] {A : List BlockId} {a : Addrs} {mm : Mem}
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepANoFragIntr (ArgOK keeps_opdEval_avoid keeps_checkArg_avoid
  keeps_evalCallArgs_avoid)

theorem keeps_beginCall_callee_nsB (cfg : SemCfg) (m : Module) (hm : InF4B m)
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
      obtain ⟨hpa, hgr, -⟩ := hm.attrs hgm
      have hpa : ∀ x ∈ g.paramAttrs, x = {} := fun x hx => by
        simpa using List.all_eq_true.mp hpa x hx
      have hgv := hm.2 g hgm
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

end

/-! ## Jumps -/

/-- **`takeJump`'s frame** from registers that avoid `[]`: the φ-values avoid `[]`, the frame has
no pending call arguments and no late claims. -/
theorem takeJump_ns [Who] {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump} {o : Orc}
    {s s' : St} {l : List Event} {cf : CallFrame}
    (hρ : ∀ v ∈ ρ.toList, VAvoid [] v) (hj : Equiv.Corr.jumpL4 j = true)
    (h : (takeJump fn fr ρ [] [] j : M CallFrame).run o s = .ret l (.ok cf, s')) : CFNS cf := by
  unfold takeJump at h
  obtain ⟨_, tb, s1, _, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨_, vs, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  rw [SemM.run_pure] at hB; cases hB
  have e : (ρ ++ ([] : List Val).toArray) = ρ := by simp
  rw [e] at h2
  have hK : UBFreeOracleIndepAOps.Keeps s1.addrs s1.mem (fun vs => ∀ v ∈ vs, VAvoid [] v)
      (Opd.evalList ρ j.args : M (List Val)) :=
    UBFreeOracleIndepAOps.Keeps.mapM'
      (Pa := fun o => Equiv.Corr.opdL4 o = true)
      (fun o ho => keeps_opdEval_vAvoid (UBFreeOracleIndepAStepMem.addrsA_nil _) o ho
        (reg_of hρ o)) j.args
      (fun o ho => List.all_eq_true.mp hj o ho)
  obtain ⟨-, -, hv⟩ := hK o _ _ _ _ rfl rfl h2
  exact ⟨env_jump hρ _ fun v hv' => hv vs rfl v (by simpa using hv'), fun v hv' => by simp at hv',
    rfl⟩

/-! ## The arms -/

/-- **`fnStep` keeps `MNS`, at the frames whose current instruction (or terminator) satisfies
`P`** (`UBFreeOracleIndepAEnvAvoid.FnStepAt` over `MNS` and the module facts). -/
def FnStepNSAt (P : Option Inst → Term → Prop) : Prop :=
  ∀ (m : Module) (o : Orc), InF4B m → DeclAttrsNilL m →
    ∀ fr st s, MNS (.exec (.fn fr) st) →
      (∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → P b.insts[fr.pc]? b.term) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        ∀ x', FVM.execK st y = .inl x' → MNS x'

/-- **Arm (a)**: an instruction that is no call, `alloca`, load or store (`keeps_exec_vAvoid`). -/
theorem fnStepOpNS : FnStepNSAt fun i _ => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
    (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
    (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
    (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp) := by
  intro m o hm _ fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨hins, -⟩ := hm.blockL4 hfn hbm
  have hρ : EnvAvoidL [] fn fr.env := EnvAvoidL.of_all hF.1
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc; exact absurd rfl (hnc c)
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc; exact absurd rfl (hna t cw count al sd)
  · rename_i i' _ _ hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
      List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    have hu := hm.instUsesLoc_argv (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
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
    obtain ⟨-, -, hv⟩ := hK o s _ _ _ rfl rfl h3
    exact ⟨⟨env_push hF.1 (hv v rfl), hF.2.1, hF.2.2⟩, hM.2⟩
  · rename_i hc; rw [hi] at hc; cases hc

/-- **Arm (b)**: a load pushes a value without pointers (`keeps_load_av`, `vAvoid_of_intV`). -/
theorem fnStepLoadNS :
    FnStepNSAt fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp) := by
  intro m o hm _ fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨hins, -⟩ := hm.blockL4 hfn hbm
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' _ _ hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.load t0 p0 al0 vol0 md0 atm0 sp0) =
        true := List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true, Option.isNone_iff_eq_none] at hiL
    obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hiL
    have hK := keeps_load_av (mm := s.mem) {} m fn fr.blk hA fr.env t0 p0 al0 hmt hp
      (reg_of hF.1 p0)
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
    obtain ⟨-, -, hv⟩ := hK o s _ _ _ rfl rfl h3
    exact ⟨⟨env_push hF.1 (vAvoid_of_intV (hv v rfl)), hF.2.1, hF.2.2⟩, hM.2⟩
  · rename_i hc; rw [hi] at hc; cases hc

/-- **Arm (b')**: a store pushes `unit` (`copyRun_store_av`). -/
theorem fnStepStoreNS :
    FnStepNSAt fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp) := by
  intro m o hm _ fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨hins, -⟩ := hm.blockL4 hfn hbm
  have hρ : EnvAvoidL [] fn fr.env := EnvAvoidL.of_all hF.1
  have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.store t v p al vol atm sp) = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
  have hu := hm.instUsesLoc_argv (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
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
    obtain ⟨-, -, hw⟩ := copyRun_store_av (a := s.addrs) (mm := s.mem) {} m fn fr.blk t v p al
      hmt hρ hA hv hp huv hup o s _ _ _ rfl rfl h3
    cases hw w rfl
    exact ⟨⟨env_push hF.1 .unit, hF.2.1, hF.2.2⟩, hM.2⟩
  · rename_i hc; rw [hi] at hc; cases hc

/-- **Arm (c)**: an `alloca` pushes `.ptr (.val p)`, which avoids `[]` (`allocaStep_av`). -/
theorem fnStepAllocaNS :
    FnStepNSAt fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd) := by
  intro m o hm _ fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨hins, -⟩ := hm.blockL4 hfn hbm
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc
    rw [hi] at hc; cases hc
    have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.alloca t0 cw0 n0 al0 sd0) =
        true := List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true'] at hiL
    obtain ⟨⟨-, hcnt⟩, -⟩ := hiL
    obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
    obtain ⟨-, -, -, -, -, -, p, -, -, rfl⟩ := allocaStep_av hA hcnt (reg_of hF.1 _) h3
    exact ⟨⟨env_push hF.1 (.ptr _ (PAvoid.val (by simp))), hF.2.1, hF.2.2⟩, hM.2⟩
  · rename_i i' _ hna hc; rw [hi] at hc; cases hc; exact absurd rfl (hna _ _ _ _ _)
  · rename_i hc; rw [hi] at hc; cases hc

/-- **Arm (e)**: the terminator. A jump gives a frame of φ-values that avoid `[]` (`takeJump_ns`);
`ret` returns `unit` or the operand's value after `applyPoison`; `unreachable` is `ub`; the other
terminators are not F4. -/
theorem fnStepTermNS : FnStepNSAt fun i _ => i = none := by
  intro m o hm _ fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨-, hterm⟩ := hm.blockL4 hfn hbm
  obtain ⟨hpa, hra, -⟩ := hm.attrs hfn
  have hva := hm.2 fn hfn
  split at hr2
  · rename_i c hc; rw [hi] at hc; cases hc
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' _ _ hc; rw [hi] at hc; cases hc
  · split at hr2
    · rename_i j hj
      rw [hj] at hterm
      obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨takeJump_ns hF.1 hterm h3, hM.2⟩
    · rename_i c t e hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, ht⟩, he⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨takeJump_ns hF.1 (by split <;> assumption) h7, hM.2⟩
    · rename_i w c dflt cs hc
      rw [hc] at hterm
      simp only [Equiv.Corr.termL4, Bool.and_eq_true] at hterm
      obtain ⟨⟨hco, hjd⟩, hcs⟩ := hterm
      obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
      rw [SemM.run_pure] at h8; cases h8
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      have hjj : Equiv.Corr.jumpL4 (((cs.find? (·.1 == cv)).map (·.2)).getD dflt) = true := by
        cases hf : cs.find? (·.1 == cv) with
        | none => simpa using hjd
        | some p => simpa using List.all_eq_true.mp hcs p (List.mem_of_find?_eq_some hf)
      exact ⟨takeJump_ns hF.1 hjj h7, hM.2⟩
    · obtain ⟨rfl, -⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra hr2
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨VAvoid.unit, hM.2⟩
    · rename_i op hc
      rw [hc] at hterm
      obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
      obtain ⟨-, -, hv0⟩ := keeps_opdEval_vAvoid (a := s.addrs) (mm := s.mem) hA op hterm
        (reg_of hF.1 op) o s _ _ s3 rfl rfl h3
      obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
      rw [hra, UBFreeOracleIndepAFnStep.checkAttrs_empty] at h5
      have hv := rets_applyPoison_av [] v0 o s3 _ _ _ h5 (hv0 v0 rfl)
      obtain ⟨rfl, -⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra h6
      simp only [FVM.execK_ret, Sum.inl.injEq] at hk; subst hk
      exact ⟨hv, hM.2⟩
    · exact absurd hr2 (by simp [ub, SemM.run_throw])
    all_goals (rename_i hc; rw [hc] at hterm; simp [Equiv.Corr.termL4] at hterm)

/-- **Arm (d)**: a call. An intrinsic is a copy that pushes `unit` (`copyRun_beginCall_intr_av`).
A defined or declared callee's pending arguments avoid `[]` (`keeps_beginCall_callee_nsB`); they
are also the suspended frame's `callArgs`, and its `calleeLate` is `{}` (`calleeLate_emptyB`). -/
theorem fnStepCallNS : FnStepNSAt fun i _ => ∃ c, i = some (.call c) := by
  intro m o hm hdecl fr st s hM hP l y s' hrun x' hk
  letI : Who := Who.main
  have hF : FnNS fr := hM.1
  have hA : AddrsA [] s.addrs := UBFreeOracleIndepAStepMem.addrsA_nil s.addrs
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
  obtain ⟨hins, -⟩ := hm.blockL4 hfn hbm
  have hρ : EnvAvoidL [] fn fr.env := EnvAvoidL.of_all hF.1
  have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hi)
  have hu := hm.instUsesLoc_argv (Array.mem_toList_iff.mpr hfn) (Array.mem_toList_iff.mpr hbm)
    (List.mem_of_getElem? hi)
  have hok := argOK_of_callL4 hiL hu
  have hsite : c.retAttrs.noalias = false := by
    rw [(UBFreeOracleIndepAStack.site_of_callL4 hiL).2.1]
  split at hr2
  · rename_i c' hc; rw [hi] at hc; cases hc
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    by_cases hci : ∃ i, c.callee = .intrinsic i
    · obtain ⟨-, -, hr⟩ := copyRun_beginCall_intr_av (a := s.addrs) (mm := s.mem) {} rfl m fn c _
        hiL hci hρ hA hok o s _ _ s3 rfl rfl h3
      cases hr _ rfl
      dsimp only at h4; rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
      exact ⟨⟨env_push hF.1 .unit, hF.2.1, hF.2.2⟩, hM.2⟩
    · obtain ⟨-, -, hv⟩ := keeps_beginCall_callee_nsB (a := s.addrs) (mm := s.mem) {} m hm hdecl
        fn c _ hiL (fun i h => hci ⟨i, h⟩) hρ hA hok o s _ _ s3 rfl rfl h3
      obtain ⟨tgt, rfl, hargs⟩ := hv _ rfl
      have hbv := (hm.attrs hfn).2.2
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        refine ⟨hargs, fun fr' hfr' => ?_⟩
        rcases List.mem_cons.mp hfr' with rfl | hfr'
        · exact ⟨hF.1, hargs, calleeLate_emptyB hm hdecl hsite _ _⟩
        · exact hM.2 fr' hfr'
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at hk; subst hk
        refine ⟨hargs, fun fr' hfr' => ?_⟩
        rcases List.mem_cons.mp hfr' with rfl | hfr'
        · exact ⟨hF.1, hargs, calleeLate_emptyB hm hdecl hsite _ _⟩
        · exact hM.2 fr' hfr'
  · rename_i t cw count al sd hc; rw [hi] at hc; cases hc
  · rename_i i' hnc _ hc; rw [hi] at hc; cases hc; exact absurd rfl (hnc c)
  · rename_i hc; rw [hi] at hc; cases hc

/-! ## `FnStepCase` -/

/-- **`FnStepCase`** (proved): the arms give `MNS`, dispatched on the current instruction as in
`UBFreeOracleIndepAEnvAvoid.fnStepCase_of`; `fnStep` fixes the exit handlers (`keeps_fnStep`). -/
theorem fnStepCase : FnStepCase := by
  intro m f args o hset fr st s _ hNS l y s' hrun x' hk
  obtain ⟨p, file, hp, hc, -⟩ := hset
  have hm := inF4B_of hp hc
  have hdecl := declAttrsNilL_of hp hc
  letI : Who := Who.main
  have hH : s'.atexit.handlers = [] :=
    UBFreeOracleIndepAEnvFacts.Preserves.ok
      (preserves_of_fixes (keeps_fnStep {} m fr) (fun a => a.handlers = [])) hNS.2 hrun
  refine ⟨?_, hH⟩
  have hM := hNS.1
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
      (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp) → MNS x' :=
    fun i' hi h1 h2 h3 h4 =>
      fnStepOpNS m o hm hdecl fr st s hM (hP (P := fun i _ => ∃ i', i = some i' ∧
        (∀ c, i' ≠ .call c) ∧ (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
        (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
        (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp)) ⟨i', hi, h1, h2, h3, h4⟩)
        l y s' hrun0 x' hk
  cases hi : b.insts[fr.pc]? with
  | none =>
    exact fnStepTermNS m o hm hdecl fr st s hM (hP (P := fun i _ => i = none) hi) l y s' hrun0 x' hk
  | some i =>
    cases i with
    | call c =>
      exact fnStepCallNS m o hm hdecl fr st s hM
        (hP (P := fun i _ => ∃ c, i = some (.call c)) ⟨c, hi⟩) l y s' hrun0 x' hk
    | alloca t cw n al sd =>
      exact fnStepAllocaNS m o hm hdecl fr st s hM
        (hP (P := fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd)) ⟨t, cw, n, al, sd, hi⟩)
        l y s' hrun0 x' hk
    | load t p al vol md atm sp =>
      exact fnStepLoadNS m o hm hdecl fr st s hM
        (hP (P := fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp))
          ⟨t, p, al, vol, md, atm, sp, hi⟩) l y s' hrun0 x' hk
    | store t v p al vol atm sp =>
      exact fnStepStoreNS m o hm hdecl fr st s hM
        (hP (P := fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp))
          ⟨t, v, p, al, vol, atm, sp, hi⟩) l y s' hrun0 x' hk
    | _ =>
      exact hgen _ hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)

end Equiv.Whole.StartLinkNoStampProof

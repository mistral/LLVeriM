import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStep
import Equiv.Whole.UBFreeOracleIndepABeginCall

/-!
# The call, `alloca` and store arms

Proofs of three of the seven arm Props of `UBFreeOracleIndepAAuxGlobFnStep.lean`:

* `globFnStepCallCase : GlobFnStepCallCase`. An intrinsic callee (`llvm.memcpy`/`memmove`/`memset`,
  `callL4`) writes memory only through `MemCopyOk` steps (`copyRun_beginCall_intr_any`), hence
  `memGlobKeep_of_memCopyOk`. A defined or declared callee keeps the memory equal
  (`keeps_beginCall_callee_any`); a `tail` call then hides the frame (`memKeeps_hideMem`), hence
  `memGlobKeep_of_memKeeps`; `retAttrs` reads nothing.
* `globFnStepAllocaCase : GlobFnStepAllocaCase`: the stack charge (`memKeeps_charge`), then
  `Mem.alloca` (`memGlobKeep_alloca`).
* `globFnStepStoreCase : GlobFnStepStoreCase`: `Mem.storeVia` (`copyRun_store_any`,
  `memCopyOk_storeVia`), hence `memGlobKeep_of_memCopyOk`.

`globMemStep_of_rest` then gives `GlobMemStep` from the four arms (load, op, jump, ret).

**Circularity.** No `hρ`/`hG` premise: the run lemmas here are copies of `.mem`'s
(`copyRun_store`, `copyRun_beginCall_intr`), `UBFreeOracleIndepAFnStep`'s (`allocaStep_ok`) and `UBFreeOracleIndepABeginCall`'s
(`keeps_beginCall_callee` and its argument helpers) with the result predicate dropped to `True`, so
the operand evaluations need no register fact (`keeps_opdEval_any`, from `keeps_constEval` at
`P := fun _ => True`). Nothing here uses `auxReach_stmt` or `invOwn4_stmt`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem
open Equiv.Whole.UBFreeOracleIndepAFnStep (funcL4_of blockL4_of attrs_of varargs_of retAttrs_run
  memKeeps_hideMem)
open Equiv.Whole.UBFreeOracleIndepABeginCall (checkAttrsAll_empty_pend)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL declAttrsNilL_of_setting)

set_option autoImplicit false

section
variable [Who] {a : Addrs} {mm : Mem}

/-- **An F4 operand keeps the address table and the memory** (no register premise). -/
theorem keeps_opdEval_any (ρ : Env) :
    ∀ o : Opd, Equiv.Corr.opdL4 o = true → Keeps a mm (fun _ => True) (o.eval ρ : M Val)
  | .loc lvl, _ => by
    cases hv : ρ[lvl]? with
    | some v => rw [Opd.eval_loc hv]; exact Keeps.pure' trivial
    | none => simp only [Opd.eval, hv]; exact Keeps.throwIllFormed' _
  | .const c, h => by
    rw [Opd.eval_const]
    exact (keeps_constEval (P := fun _ => True) trivial (fun _ _ _ => trivial) c h).mono
      fun _ _ => trivial

/-- The check pass of an F4 call's arguments against plain callee attributes (no register
premise): plain values. -/
theorem keeps_checkCallArgs_any {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat⟩ := h _ List.mem_cons_self
    simp only at ho hat; subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Keeps.bind' (keeps_opdEval_any ρ o ho) fun v _ => ?_
    refine Keeps.bind' (keeps_checkArg_plain _ v) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_any hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨ws, rfl⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl⟩

/-- `evalCallArgs` of an F4 call without copies, at any pending refusal (no register premise). -/
theorem keeps_evalCallArgs_any (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) (pend : Option String) :
    Keeps a mm (fun _ => True) (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_any hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_raiseRefused _ _)
    (mkeeps_raiseRefused _ _)) fun _ _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' trivial

/-- A refused call target: the arguments' check pass, then `unsupported` (no value). -/
theorem keeps_refusedTail_any {ρ : Env} {β : Type} {P : β → Prop} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) (why : String) :
    Keeps a mm P (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β) := by
  refine Keeps.bind' (keeps_checkCallArgs_any hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact Keeps.throw' _

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain. -/
theorem keeps_beginTail_any (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {})
    {args : List Arg} (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {})
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    Keeps a mm (fun _ : CallTarget ⊕ Val => True)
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
  | some why => exact keeps_refusedTail_any hps args h why
  | none =>
    refine Keeps.bind' (keeps_evalCallArgs_any cfg hps args h pend) fun vs _ => ?_
    rw [hk, pure_bind]
    exact Keeps.pure' trivial

/-- **`beginCall` at a defined or declared callee keeps the address table and the memory** (no
register premise): `UBFreeOracleIndepABeginCall.keeps_beginCall_callee` with the result predicate
`True`. -/
theorem keeps_beginCall_callee_any {ρ : Env} (cfg : SemCfg) (m : Module) (hm : Equiv.Corr.InF4L m)
    (hdecl : DeclAttrsNilL m) (fn : Func) (c : Call) (ha : Bool)
    (hc : Equiv.Corr.callL4 ha c = true) (hci : ∀ i, c.callee ≠ .intrinsic i) :
    Keeps a mm (fun _ : CallTarget ⊕ Val => True)
      (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hc
  subst hat hra hmd hcc
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (hargs a ha).2
  have hargs' : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {} :=
    fun x hx => ⟨(hargs x hx).1.2, (hargs x hx).2⟩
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
      obtain ⟨hpa, hgr, -⟩ := attrs_of hm hgm
      have hpa : ∀ x ∈ g.paramAttrs, x = {} := fun x hx => by
        simpa using List.all_eq_true.mp hpa x hx
      have hgv := varargs_of hm hgm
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
        exact keeps_beginTail_any cfg hps' hargs' _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact keeps_refusedTail_any (fun _ => rfl) args hargs' _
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
            · rw [(hargs' a (List.mem_of_mem_drop ha)).2]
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
        exact keeps_beginTail_any cfg hpsV hargs' _ _ _ _ hva'
      · simp only [pure_bind]
        exact keeps_refusedTail_any (fun _ => rfl) args hargs' _

theorem allocaStep_ok_any {cfg : SemCfg} {ρ : Env} {st sd : Bool} {t : Ty} {cw : Nat} {count : Opd}
    {al : Nat} {o : Orc} {s s' : St} {l : List Event} {v : Val}
    (hc : Equiv.Corr.opdL4 count = true)
    (h : (allocaStep cfg ρ st sd t cw count al : M Val).run o s = .ret l (.ok v, s')) :
    ∃ (B : Option Nat) (n size al' c : Nat) (mm1 : Mem) (p : Ptr), s.mem.charge B n = .ok mm1 ∧
      mm1.alloca size al' sd c = .ok (p, s'.mem) ∧ v = .ptr (.val p) := by
  unfold allocaStep at h
  obtain ⟨_, w, s1, _, h1, h⟩ := run_bind_ok_inv h
  have e1 := ((keeps_opdEval_any (a := s.addrs) (mm := s.mem) ρ count hc) o s _ _ s1 rfl rfl h1).2.1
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

theorem copyRun_store_any (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) {a : Addrs} {mm : Mem}
    (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (hmt : Equiv.Corr.memTyL t = true)
    (hv : Equiv.Corr.opdL4 v = true) (hp : Equiv.Corr.opdL4 p = true) :
    CopyRun a mm (· = Val.unit) (do
        let (ur, pz) ← checkInstEffect ρ (.store t v p al false none {})
        let w ← (Inst.store t v p al false none {}).exec ρ ur cfg.fp ((Inst.store t v p al false none {}).i2pSlice fn l) m.target
        checkCasWrite ρ (.store t v p al false none {}) w
        poisonInits pz
        nosyncLate m (.store t v p al false none {})
        pure w : M Val) := by
  simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
  have hO := keeps_opdEval_any (a := a) (mm := mm) ρ
  have hR : ∀ q n al, Keeps a mm (fun _ => True) (PPtr.resolveR q n al : M (PPtr × Nat)) :=
    fun q n al => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_resolveR q n al false) (mkeeps_resolveR q n al false)
  refine CopyRun.get_bind' fun s _ _ => CopyRun.keeps_bind' (Q := fun _ => True) ?_ fun x _ => ?_
  · split
    · exact Keeps.pure' trivial
    · exact Keeps.bind' (hO p hp) fun v hv => Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_asPtr _) (mkeeps_asPtr _)) fun q _ =>
        Keeps.bind' (hR _ _ _) fun r _ => Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_checkWrite _ _) (mkeeps_checkWrite _ _)
  refine CopyRun.keeps_bind' (hO v hv) fun w _ => CopyRun.keeps_bind' (hO p hp) fun u hu =>
    CopyRun.keeps_bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_asPtr _) (mkeeps_asPtr _)) fun q _ => CopyRun.keeps_bind' (hR _ _ _) fun r _ => ?_
  refine CopyRun.bind' (CopyRun.memWrite' _ fun mm' h => memCopyOk_storeVia hmt h) fun _ mm₁ _ _ => ?_
  exact CopyRun.ofKeeps (Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_poisonInits _) (mkeeps_poisonInits _))
        fun _ _ => Keeps.pure' rfl)

theorem copyRun_beginCall_intr_any {a : Addrs} {mm : Mem} (cfg : SemCfg) (hb : cfg.bulkLimit = none)
    (m : Module) (fn : Func) (ρ : Env) (c : Call) (ha : Bool) (hc : Equiv.Corr.callL4 ha c = true)
    (hci : ∃ i, c.callee = .intrinsic i) :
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
  refine CopyRun.keeps_bind' (keeps_evalCallArgs_any cfg (ps := []) (fun _ => rfl) args (fun x hx =>
    ⟨(hargs x hx).1.2, (hargs x hx).2⟩) none) fun vs _ => ?_
  refine CopyRun.bind' (copyRun_intrExec i vs fty cfg hb hi) fun v mm₁ _ hv => ?_
  subst hv
  rw [Equiv.Sim.MemIntrSite.callResult_unit hat, pure_bind]
  exact CopyRun.pure' rfl

end

/-! ## The three arms -/

/-- **The `alloca` arm**: the stack charge keeps the memory (`memKeeps_charge`), and `Mem.alloca`
keeps every live unowned block (`memGlobKeep_alloca`). -/
theorem globFnStepAllocaCase : GlobFnStepAllocaCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨hins, -⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  obtain ⟨t, cw, count, al, sd, hc⟩ := hP fn b hfe hb
  have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.alloca t cw count al sd) = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, Bool.not_eq_true'] at hiL
  obtain ⟨⟨-, hcnt⟩, hsd⟩ := hiL
  subst hsd
  rw [hc] at hr2
  obtain ⟨_, v, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
  rw [run_pure] at h4; cases h4
  obtain ⟨B, n, size, al', c, mm1, p, hch, hal, rfl⟩ := allocaStep_ok_any hcnt h3
  exact (memGlobKeep_of_memKeeps (memKeeps_charge hch)).trans (memGlobKeep_alloca hal)

/-- **The store arm**: `Mem.storeVia` at an F4 memory type (`copyRun_store_any`), a `MemCopyOk`
step, which keeps metadata and frames (`memGlobKeep_of_memCopyOk`). -/
theorem globFnStepStoreCase : GlobFnStepStoreCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨hins, -⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  obtain ⟨t, v, p, al, vol, atm, sp, hc⟩ := hP fn b hfe hb
  have hiL : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) (.store t v p al vol atm sp) = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
    Bool.not_true, Option.isNone_iff_eq_none] at hiL
  obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hiL
  rw [hc] at hr2
  have hr3 : ((do
      let (ur, pz) ← checkInstEffect fr.env (.store t v p al false none {})
      let w ← (Inst.store t v p al false none {}).exec fr.env ur ({} : SemCfg).fp
        ((Inst.store t v p al false none {}).i2pSlice fn fr.blk) m.target
      checkCasWrite fr.env (.store t v p al false none {}) w
      poisonInits pz
      nosyncLate m (.store t v p al false none {})
      pure w : M Val) >>= fun w =>
        (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push w })) : M StepRes)).run o s2
      = .ret l2 (.ok y, s') := by
    simpa only [bind_assoc, pure_bind] using hr2
  obtain ⟨_, w, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
  rw [run_pure] at h4; cases h4
  exact memGlobKeep_of_memCopyOk
    ((copyRun_store_any {} m fn fr.blk fr.env t v p al hmt hv hp) o _ _ _ _ rfl rfl h3).2.1

/-- **The call arm**: an intrinsic callee (`llvm.memcpy`/`memmove`/`memset`) is a copy
(`copyRun_beginCall_intr_any`, `memGlobKeep_of_memCopyOk`); a defined or declared callee keeps the
memory (`keeps_beginCall_callee_any`), a `tail` call hides the frame (`memKeeps_hideMem`), and
`retAttrs` keeps the state. -/
theorem globFnStepCallCase : GlobFnStepCallCase := by
  intro m f args o hset fr st s hx hW hP l y s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, rfl⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  clear hrun hr1 h1 h2
  have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hfe
  obtain ⟨hins, -⟩ := blockL4_of hm hfn (Array.mem_of_getElem? hb)
  obtain ⟨c, hc⟩ := hP fn b hfe hb
  have hiL : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn) c = true :=
    List.all_eq_true.mp hins _ (List.mem_of_getElem? hc)
  rw [hc] at hr2
  obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
  by_cases hci : ∃ i, c.callee = .intrinsic i
  · obtain ⟨-, hk3, hr⟩ := copyRun_beginCall_intr_any {} rfl m fn fr.env c _ hiL hci o _ _ _ _
      rfl rfl h3
    cases hr _ rfl
    dsimp only at h4; rw [run_pure] at h4; cases h4
    exact memGlobKeep_of_memCopyOk hk3
  · have hde : DeclAttrsNilL m := by
      obtain ⟨p, file, hs, -, -⟩ := hset
      exact declAttrsNilL_of_setting hs
    obtain ⟨-, hmm, -⟩ := keeps_beginCall_callee_any {} m hm hde fn c _ hiL
      (fun i h => hci ⟨i, h⟩) o _ _ _ _ rfl rfl h3
    cases r with
    | inr v =>
      dsimp only at h4; rw [run_pure] at h4; cases h4
      rw [hmm]; exact memGlobKeep_refl _
    | inl tgt =>
      obtain ⟨-, -, hbv⟩ := attrs_of hm hfn
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame hbv] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        have hk := memKeeps_hideMem s3 true
        rw [hmm] at hk
        exact memGlobKeep_of_memKeeps hk
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases retAttrs_run h7
        rw [run_pure] at h8; cases h8
        rw [hmm]; exact memGlobKeep_refl _

/-- **`GlobMemStep` from the four arms**: `globMemStep_of_arms` with the call, `alloca`\nand store arms discharged here. -/
theorem globMemStep_of_rest (hL : GlobFnStepLoadCase) (hO : GlobFnStepOpCase)
    (hJ : GlobFnStepJumpCase) (hR : GlobFnStepRetCase) : GlobMemStep :=
  globMemStep_of_arms globFnStepCallCase globFnStepAllocaCase globFnStepStoreCase hL hO hJ hR

/-! ## Rule 6

Instances: the two `beginCall` lemmas at concrete F4 call sites with **arbitrary** registers (no
`hρ`/`hG` left open, unlike `UBFreeOracleIndepABeginCall`'s and `.mem`'s instances), and the conclusion of the
intrinsic arm at that site. Mutation: a memory step that kills a live block owned by no frame is not
`MemGlobKeep` (`not_memGlobKeep_dead`), so the arms' conclusion is not vacuous; and a `noundef`
argument leaves `callL4`, the premise every call-arm lemma uses. -/

/-- Instance: `keeps_beginCall_callee_any` at `call i32 @f(i32 41)` in `nofreeL`, any registers. -/
example [Who] (a : Addrs) (mm : Mem) (ρ : Env) (fn : Func) :
    Keeps a mm (fun _ : CallTarget ⊕ Val => True)
      (beginCall {} Equiv.Corr.FragmentF4Examples.nofreeL fn ρ
        UBFreeOracleIndepABeginCall.callFEx : M (CallTarget ⊕ Val)) :=
  keeps_beginCall_callee_any {} _ Equiv.Corr.FragmentF4Examples.inF4L_nofree
    UBFreeOracleIndepABeginCall.declAttrsNilL_nofreeL fn _ false
    UBFreeOracleIndepABeginCall.callL4_callFEx (fun _ h => by cases h)

/-- Instance: a `memset` call site, any registers: the memory moves only by `MemCopyOk`, so the
step keeps every live unowned block. -/
example [Who] (a : Addrs) (mm : Mem) (ρ : Env) (m : Module) (fn : Func) (o : Orc) (s s₁ : St)
    (l : List Event) (r : CallTarget ⊕ Val) (ha : s.addrs = a) (hm : s.mem = mm)
    (h : (beginCall {} m fn ρ memsetCallEx : M (CallTarget ⊕ Val)).run o s = .ret l (.ok r, s₁)) :
    MemGlobKeep mm s₁.mem :=
  memGlobKeep_of_memCopyOk (copyRun_beginCall_intr_any (a := a) {} rfl m fn ρ memsetCallEx false
    (by decide) ⟨_, rfl⟩ o s l _ s₁ ha hm h).2.1

/-- Mutation: killing block 0 of `Mem.empty` (live, in no frame) is not `MemGlobKeep`. -/
example : ¬ MemGlobKeep Mem.empty (Mem.empty.setLive 0 .dead) := not_memGlobKeep_dead

/-- Mutation: with a `noundef` argument the call is outside `callL4`. -/
example : Equiv.Corr.callL4 false
    { UBFreeOracleIndepABeginCall.callFEx with
      args := [⟨.int 32, .const (.int 32 41), { noundef := true }⟩] } = false := by
  decide

end Equiv.Whole.UBFreeOracleIndepAAux

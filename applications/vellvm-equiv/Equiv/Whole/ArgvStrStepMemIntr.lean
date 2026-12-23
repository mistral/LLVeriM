import Equiv.Whole.ArgvStrStepMemIntrExec
import Equiv.Whole.ArgvStrStepCallBegin
import Equiv.Whole.UBFreeOracleIndepAStepMemIntr

/-!
# The memory intrinsics' arm of `.mem`

`memIntrArm_of_exec : IntrExecStmt → MemIntrArmStmt`. At a reached function frame at a `call` of
`memcpy`, `memmove` or `memset` (`MemIntrG`), `fnStep` runs `beginCall`'s `.intrinsic` branch:

* the static facts at the call (`memIntrSite_F6`, from `CorrP`'s `InstRel` and `memIntrCallOk`
  through `memIntrCall_parts`): no attributes, `tail` none or `notail`, four plain arguments, the
  last the literal `i1 false`;
* so the ABI checks, `argsRefusal?`, the `byval` guard, the `tail` hide and `vaTailTag` are pure,
  and `Call.intrinsicRefusal?` is `none`;
* `evalCallArgs` runs alike, keeps the state and returns the operands' values, each an `OpdVal`
  at the frame's state (`run_evalCallArgs_keep`, by `ArgsRun`);
* `Intrinsic.exec` is the seam `IntrExecStmt` (`ArgvStrStepMemIntrExec`), at the precondition
  `(· = x.2)`: its premises are `MemStrHyp.free` and `MemStrHyp.acc` on the evaluated accessed
  operands;
* `callResult` at `{}` attributes is the call-result check (`R.callResult_plain`,
  `SS.checkAttrsAll_result`).

Rule 6 and a mutation are in `ArgvStrStepMemIntrExamples`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)

section StaticFacts

/-- A well-formed function's instruction is well formed in some context. -/
theorem inst_wf_at {m : Module} {fn : Func} (hW : Func.wf m fn = .ok ()) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst} (hi : b.insts[pc]? = some i) :
    ∃ Γ, LLVM2Lean.IR.Inst.wf m Γ i = .ok () := by
  have hw0 := (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).insts
  obtain ⟨isp, isr, hins⟩ := List.append_of_mem (List.mem_of_getElem? hi)
  rw [hins] at hw0
  exact ⟨_, (Equiv.Sim.Instr.wfList_cons (m := m) (Equiv.Sim.CodeCall.wfList_append hw0).2).1⟩

/-- **A memory-intrinsic call of a related F6 module**: no attributes or metadata, `tail` none or
`notail`, four plain arguments without attributes, the last the literal `i1 false`. -/
theorem memIntrSite_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) (hk : strInstKind (.call c) = .mem) :
    ∃ i fty la0 la1 la2 la3 tk, c = ⟨.intrinsic i, fty, [la0, la1, la2, la3], {}, {}, tk, {}, none⟩ ∧
      (i = .memcpy ∨ i = .memmove ∨ i = .memset) ∧ (tk = .none ∨ tk = .notail) ∧
      (∀ a ∈ [la0, la1, la2, la3], a.attrs = {} ∧ OpdPlain a.val) ∧
      la3.val = .const (.int 1 0) := by
  obtain ⟨-, -, harg⟩ := callSite_F6 hp hc hg hb hi
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨Γ, hw⟩ := inst_wf_at hW hb hi
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hI0 := hI
  cases hI0 with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hC =>
  obtain ⟨s, hfe, -, hcal, -⟩ := hC
  subst hfe
  obtain ⟨i, hci'⟩ : ∃ i, c.callee = .intrinsic i := by
    simp only [strInstKind] at hk
    split at hk <;> first | exact ⟨_, ‹_›⟩ | cases hk
  rw [hci'] at hcal
  have hm : Equiv.Corr.isMemIntrCall
      (.INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s))) args anns obs) = true := by
    cases hcal with
    | intrinsic hs => simp [Equiv.Corr.isMemIntrCall, hs]
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩
  have hok := Equiv.Whole.InF5Facts.memIntrCall_of_callOkD5
    (Equiv.Whole.WalkLibLocalsF6.memIntr_hdecl6 hp) hF hm
  obtain ⟨n0, s0, i0, a0, a1, a2, e3, at3, anns0, fty, largs, tk, -, hins, hi0, he, hcE, -, -, -,
    -, -, htk, -, -, -, -, hA'⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  subst hcE
  rcases hA' with _ | ⟨-, -, -, -, hA'⟩
  rename_i la0 largs
  rcases hA' with _ | ⟨-, -, -, -, hA'⟩
  rename_i la1 largs
  rcases hA' with _ | ⟨-, -, -, -, hA'⟩
  rename_i la2 largs
  rcases hA' with _ | ⟨-, -, -, hO3, hA'⟩
  rename_i la3 largs
  rcases hA' with _ | _
  have hi3 : i0 = .memcpy ∨ i0 = .memmove ∨ i0 = .memset := by
    revert hk
    cases i0 <;> simp [strInstKind]
  exact ⟨i0, fty, la0, la1, la2, la3, tk, rfl, hi3, htk, harg,
    Equiv.Whole.UBFreeOracleIndepB.opd_falseLit hO3 he⟩

end StaticFacts

/-! ## The arguments' run -/

section Runs

/-- **A checked argument** (`checkArg` at `[{}, {}]`): it keeps a pointer or makes it poison, and
keeps an integer. -/
def ArgKeep (v w : Val) : Prop :=
  (∀ q, v = .ptr q → w = .ptr q ∨ w = .ptr .poison) ∧ (∀ n y, v = .int n y → w = .int n y)

theorem argKeep_refl (v : Val) : ArgKeep v v := ⟨fun _ h => .inl h, fun _ _ h => h⟩

theorem argKeep_trans {u v w : Val} (h1 : ArgKeep u v) (h2 : ArgKeep v w) : ArgKeep u w := by
  refine ⟨fun q hq => ?_, fun n y hy => h2.2 n y (h1.2 n y hy)⟩
  rcases h1.1 q hq with h | h
  · exact h2.1 q h
  · rcases h2.1 _ h with h' | h' <;> exact .inr h'

/-- An accessed argument off `sb` stays one through the check. -/
theorem accValStr_of_keep {sb : BlockId} {mm : Mem} {v w : Val}
    (h : (∃ r : Ptr, v = .ptr (.val r) ∧ r.blk ≠ sb ∧ SbAbove sb mm r.blk) ∨ v = .ptr .poison)
    (hk : ArgKeep v w) : AccValStr sb mm w := by
  rcases h with ⟨r, rfl, hb, ha⟩ | rfl
  · rcases hk.1 _ rfl with h | h
    · exact .inl ⟨r, h, hb, ha⟩
    · exact .inr h
  · rcases hk.1 _ rfl with h | h <;> exact .inr h

variable [Who]

theorem rets_applyLeaf_keep (v : Val) : Rets (ArgKeep v) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [UBFreeOracleIndepB.applyLeaf_empty_int']; exact Rets.pure (argKeep_refl _)
  | ptr q =>
    rw [UBFreeOracleIndepB.applyLeaf_empty_ptr]
    intro o s l a s₁ h
    rw [run_memRead] at h
    cases h
    split
    · exact argKeep_refl _
    · exact ⟨fun q' hq => (by cases hq; exact .inr rfl), fun _ _ h => (by cases h)⟩
  | _ => exact Rets.pure (argKeep_refl _)

theorem rets_applyPoison_keep (v : Val) : Rets (ArgKeep v) (ValMd.applyPoison {} v : M Val) := by
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind fun _ => Rets.pure (⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ :
      ArgKeep (.vec vs) _)
  | _ => simp only [ValMd.applyPoison]; exact rets_applyLeaf_keep _

theorem rets_checkArg_keep (what : String) (v : Val) :
    Rets (fun x => ∃ w, x = ArgPre.val w ∧ ArgKeep v w) (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [UBFreeOracleIndepABeginCall.checkAttrsAll_empty_pend]
  refine Rets.bind_of (Q := ArgKeep v) (Rets.bind_of (rets_applyPoison_keep v) fun v1 h1 =>
    Rets.bind_of (rets_applyPoison_keep v1) fun v2 h2 => fun o s l c s' h =>
      argKeep_trans h1 (argKeep_trans h2 (rets_applyPoison_keep v2 o s l c s' h))) fun w hw => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Rets.pure ⟨w, rfl, hw⟩

/-- An argument's value: its operand's, through the check (`ArgKeep`). -/
def ArgRun (o : Orc) (s : St) (ρ : Env) (a : Arg) (w : Val) : Prop :=
  ∃ v l' s', (Opd.eval ρ a.val : M Val).run o s = .ret l' (.ok v, s') ∧ ArgKeep v w

/-- The arguments' values, position by position (`ArgRun`). -/
inductive ArgsRun (o : Orc) (s : St) (ρ : Env) : List Arg → List Val → Prop
  | nil : ArgsRun o s ρ [] []
  | cons {a : Arg} {w : Val} {as : List Arg} {ws : List Val} :
    ArgRun o s ρ a w → ArgsRun o s ρ as ws → ArgsRun o s ρ (a :: as) (w :: ws)

/-- **The check pass's values** at a call site without attributes. -/
theorem run_checkCallArgs_keep {ρ : Env} {o : Orc} {s : St} :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, a.attrs = {} ∧ OpdPlain a.val) →
    ∀ {l : List Event} {pre : List ArgPre} {t : St},
      (checkCallArgs ρ [] i args : M (List ArgPre)).run o s = .ret l (.ok pre, t) →
      ∃ vs : List Val, pre = vs.map .val ∧ ArgsRun o s ρ args vs
  | _, [], _, _, _, _, h => by
    unfold checkCallArgs at h; rw [run_pure] at h; cases h; exact ⟨[], rfl, .nil⟩
  | i, ⟨ty, a, at'⟩ :: as, h, l, pre, t, hr => by
    obtain ⟨hat, ha⟩ := h _ List.mem_cons_self
    simp only at ha hat; subst hat
    have hs : ∀ y ∈ as, y.attrs = {} ∧ OpdPlain y.val := fun y hy => h y (List.mem_cons_of_mem _ hy)
    unfold checkCallArgs at hr
    rw [show ([] : List ParamAttrs).getD i {} = {} from rfl] at hr
    obtain ⟨l1, v, s1, l2, h1, hr⟩ := run_bind_ok_inv hr
    have e1 : s1 = s := (MemFree.opdEval ρ ha).keepsSt.post h1
    subst s1
    obtain ⟨l3, x, s3, l4, h3, hr⟩ := run_bind_ok_inv hr
    have e3 : s3 = s := (sk_checkArg (sb := 0) (o := o) _ v).2.post h3
    subst s3
    obtain ⟨w, rfl, hw⟩ := rets_checkArg_keep _ v o s l3 x s h3
    obtain ⟨l5, xs, s5, l6, h5, hr⟩ := run_bind_ok_inv hr
    have e5 : s5 = s := (sk_checkCallArgs (sb := 0) (o := o) (ps := []) (fun _ => rfl) (i + 1) as
      hs).2.post h5
    subst s5
    obtain ⟨ws, rfl, hws⟩ := run_checkCallArgs_keep (i + 1) as hs h5
    rw [run_pure] at hr; cases hr
    exact ⟨w :: ws, rfl, .cons ⟨v, l1, s, h1, hw⟩ hws⟩

/-- **`evalCallArgs`' values** at a call site without attributes and without copies. -/
theorem run_evalCallArgs_keep (cfg : SemCfg) {ρ : Env} {o : Orc} {s : St} (args : List Arg)
    (h : ∀ a ∈ args, a.attrs = {} ∧ OpdPlain a.val) (pend : Option String) {l : List Event}
    {vs : List Val} {t : St}
    (hr : (evalCallArgs cfg 0 ρ [] 0 args pend : M (List Val)).run o s = .ret l (.ok vs, t)) :
    ArgsRun o s ρ args vs := by
  unfold evalCallArgs at hr
  obtain ⟨l1, pre, s1, l2, h1, hr⟩ := run_bind_ok_inv hr
  obtain ⟨ws, rfl, hws⟩ := run_checkCallArgs_keep 0 args h h1
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind] at hr
  obtain ⟨l3, u, s3, l4, h3, hr⟩ := run_bind_ok_inv hr
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals, run_pure] at hr
  cases hr
  exact hws

/-- **`beginCall` at a memory-intrinsic call without attributes** (`tail` none or `notail`): the
arguments, the intrinsic's run, the result's check. -/
theorem beginCall_memIntr (m : Module) (fn : Func) (ρ : Env) (i : Intrinsic) (fty : FnTy)
    (args : List Arg) (tk : TailKind) (hat : ∀ a ∈ args, a.attrs = {})
    (htk : tk = .none ∨ tk = .notail) :
    (beginCall {} m fn ρ ⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : M (CallTarget ⊕ Val)) =
      (do
        let vs ← evalCallArgs {} 0 ρ [] 0 args none
        let v ← Intrinsic.exec i vs fty {}
        let w ← callResult ⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ {} vs v
        pure (.inr w)) := by
  have hat' : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact hat
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat'
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [Equiv.Sim.MemIntrSite.abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := Equiv.Sim.MemIntrSite.argsRefusal_plain [] (fun _ => rfl) 0 args hat'
  have hbv : args.any (·.attrs.byval.isSome) = false :=
    List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, none⟩ : Call).intrinsicRefusal? = none := by
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | rfl <;> decide
  simp only [beginCall, hrd, hmis, href, hbv, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hR, vaTailTag, pure_bind]
  all_goals rfl

end Runs

/-! ## The arm -/

/-- The `isvolatile` argument's value: the literal `i1 false`, kept by the check. -/
theorem argRun_falseLit [Who] {o : Orc} {s : St} {ρ : Env} {a : Arg} {w : Val}
    (ha : a.val = .const (.int 1 0)) (h : ArgRun o s ρ a w) : w = .int 1 (.val 0) := by
  obtain ⟨v, l', s', hr, hk⟩ := h
  rw [ha, Opd.eval_const, Const.eval_int, run_pure] at hr
  cases hr
  exact hk.2 _ _ rfl

/-- **The arm at a site**: at a function frame whose head is a call of `memcpy`, `memmove` or
`memset` without attributes (`tail` none or `notail`, plain arguments, the last the literal
`i1 false`), under `MemStrHyp`, the two `mstep` runs are related, given the `Intrinsic.exec` half. -/
theorem memIntrArm_at (hX : IntrExecStmt) {m : Module} {sb : BlockId} {o : Orc} {fr : FnFrame}
    {st : List CallFrame} {x2 : St} {fn' : Func} {b : Block} {i : Intrinsic} {fty : FnTy}
    {la0 la1 la2 la3 : Arg} {tk : TailKind} (hf' : m.funcs[fr.fn]? = some fn')
    (hb : fn'.blocks[fr.blk]? = some b)
    (hi' : b.insts[fr.pc]? =
      some (.call ⟨.intrinsic i, fty, [la0, la1, la2, la3], {}, {}, tk, {}, none⟩))
    (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (htk : tk = .none ∨ tk = .notail)
    (harg : ∀ a ∈ [la0, la1, la2, la3], a.attrs = {} ∧ OpdPlain a.val)
    (hvol : la3.val = .const (.int 1 0)) (hA : MemStrHyp m sb o (.exec (.fn fr) st, x2)) :
    SS sb o (· = x2) Eq
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  have hhead : headInst m fr =
      some (.call ⟨.intrinsic i, fty, [la0, la1, la2, la3], {}, {}, tk, {}, none⟩) := by
    simp [headInst, hf', hb, hi']
  have hacc : ∀ (a : Arg) (w : Val),
      a.val ∈ accOpds (.call ⟨.intrinsic i, fty, [la0, la1, la2, la3], {}, {}, tk, {}, none⟩) →
      ArgRun o x2 fr.env a w → AccValStr sb x2.mem w := by
    intro a w hm ⟨v, l', s', hr, hkp⟩
    exact accValStr_of_keep (hA.acc fr st _ rfl hhead a.val hm v ⟨l', s', hr⟩) hkp
  have hSK := sk_evalCallArgs (sb := sb) (o := o)
    {} (ρ := fr.env) (ps := []) (fun _ => rfl) [la0, la1, la2, la3] harg none
  rw [mstep_exec]
  refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
  show SS _ _ _ Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr)
  simp only [fnStep, Module.func?, hf', pure_bind, Func.block?, hb, hi']
  rw [beginCall_memIntr m fn' fr.env i fty _ tk (fun a ha => (harg a ha).1) htk]
  simp only [bind_assoc, pure_bind]
  refine SS.bind_eq (Q := fun vs t => t = x2 ∧ ArgsRun o x2 fr.env [la0, la1, la2, la3] vs)
    (hSK.1 _) (fun s _ _ t h0 h => by
      subst h0
      exact ⟨hSK.2.post h, run_evalCallArgs_keep {} _ harg none h⟩) fun vs => ?_
  intro s s' ⟨hs, hR⟩ hss hB
  obtain ⟨w0, w1, w2, w3, rfl, h0, h1, h3⟩ : ∃ w0 w1 w2 w3, vs = [w0, w1, w2, w3] ∧
      ArgRun o x2 fr.env la0 w0 ∧ ArgRun o x2 fr.env la1 w1 ∧ ArgRun o x2 fr.env la3 w3 := by
    rcases hR with _ | ⟨h0, _ | ⟨h1, _ | ⟨_, _ | ⟨h3, _ | _⟩⟩⟩⟩
    exact ⟨_, _, _, _, rfl, h0, h1, h3⟩
  have hpre : ∀ t : St, t = x2 → t.accessFree = true ∧
      ∀ v ∈ intrAccVals i [w0, w1, w2, w3], AccValStr sb t.mem v := by
    intro t ht
    subst ht
    refine ⟨hA.free, ?_⟩
    intro v hv
    rcases hi with rfl | rfl | rfl
    · simp only [intrAccVals, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hacc la0 _ (by simp [accOpds]) h0
      · exact hacc la1 _ (by simp [accOpds]) h1
    · simp only [intrAccVals, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hacc la0 _ (by simp [accOpds]) h0
      · exact hacc la1 _ (by simp [accOpds]) h1
    · simp only [intrAccVals, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact hacc la0 _ (by simp [accOpds]) h0
  refine (SS.bind' (hX _ _ (· = x2) i [w0, w1, w2, w3] fty _ hi
    (congrArg some (argRun_falseLit hvol h3)) hpre) fun v _ h => ?_) s s' hs hss hB
  subst h
  rw [UBFreeOracleIndepB.R.callResult_plain v rfl rfl rfl (fun a ha => (harg a ha).1)]
  exact SS.bindS' (SS.checkAttrsAll_result v) fun _ => SS.pure rfl

/-- **The memory intrinsics' arm of `.mem`**, from the `Intrinsic.exec` half: the site's static
facts (`memIntrSite_F6`) and `memIntrArm_at`. -/
theorem memIntrArm_of_exec (hX : IntrExecStmt) : MemIntrArmStmt := by
  intro p m f fn hp hc _ _ _ _ l s1 _ x _ hA hG
  obtain ⟨x1, x2⟩ := x
  match x1, hG with
  | .exec (.fn fr) st, hG =>
    obtain ⟨fn', b, c, hf', hb, hi', hk⟩ := hG
    obtain ⟨i, fty, la0, la1, la2, la3, tk, rfl, hi, htk, harg, hvol⟩ :=
      memIntrSite_F6 hp hc hf' hb hi' hk
    exact memIntrArm_at hX hf' hb hi' hi htk harg hvol hA
  | .exec (.env _) _, hG => exact hG.elim
  | .call _ _, hG => exact hG.elim
  | .ret _ _, hG => exact hG.elim

/-- **The `.mem` piece with no premise**: the dispatcher
`stepStrOn_mem_of_intr` at the memory intrinsics' arm `memIntrArm_of_exec`, whose `Intrinsic.exec`
half is `intrExec_ss`. -/
theorem memStrOf : MemStrOfStmt := stepStrOn_mem_of_intr (memIntrArm_of_exec intrExec_ss)

/-- The memory intrinsics' arm with no premise. -/
theorem memIntrArm : MemIntrArmStmt := memIntrArm_of_exec intrExec_ss

end Equiv.Whole.ArgvStrEq

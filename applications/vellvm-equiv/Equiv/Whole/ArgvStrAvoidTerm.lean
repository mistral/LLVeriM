import Equiv.Whole.ArgvStrAvoidAlloc

/-!
# The L-side half of the `argv` lock: the terminator

`termCase : TermCase` (as stated in `ArgvStrAvoid`, no restatement): `fnStep` past the block's
last instruction (`IR/Sem/Step.lean:1250`). `CorrP`'s `BlockRel` relates the terminator to a
Vellvm one (`TermRel`: `ret`, `ret void`, `br`, conditional `br`, `switch`, `unreachable`), so
every operand it reads, the condition, the returned value and each edge's φ values
(`PhiArgsRel`), is an `OpdRel` operand. None of them is `@main`'s `argv` register
(`termRel_of_strCtx`: `argvUnusedD` and `term_noloc`), so each is a register off the
`argv` blocks or a `ConstRel` constant (`OpdOff`).

* `br`/`condBr`/`switch`: the operands evaluate without changing the state
  (`fixes_opdEvalList_off`; `asCond` keeps the memory and the table), and `takeJump` enters the
  target with the inherited prefix of the registers and the edge's values (`takeJump_off`), all
  off the `argv` blocks except `@main`'s `argv` level, which keeps its alternative
  (`strAvAt_jump`).
* `ret`: the value (`unit`, or the operand's after `applyPoison`, the empty return attributes'
  check) is off the `argv` blocks, and `leave` pops the memory frame (`leave_ret_ok`), which keeps
  the contents and every block's `escaped` flag (`popFrame_esc`) (`strAvAt_ret`).
* `unreachable`: UB, no continuing step.

-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel TermRel JumpRel PhiArgsRel CasesRel termUsesLoc opdIsLoc)

/-! ## The terminator's operands -/

/-- The edge's φ values are `OpdRel` operands. -/
theorem phiArgs_opd {m : Module} {sc : Equiv.Corr.Scope} {src : Equiv.Corr.BlockId} :
    ∀ {phis : Equiv.Corr.VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
      ∀ op ∈ os, ∃ dt e, OpdRel m sc dt e op
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons _ ho _ hr => fun op h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, _, ho⟩
    · exact phiArgs_opd hr op h

/-- Every case of a related `switch` is a related edge. -/
theorem casesRel_jumpT {m : Module} {bs : List Equiv.Corr.VBlock} {w : Equiv.Corr.FnWit}
    {sc : Equiv.Corr.Scope} {src : Equiv.Corr.BlockId} {sz : _} :
    ∀ {brs cs}, CasesRel m bs w sc src sz brs cs → ∀ p ∈ cs, ∃ tgt, JumpRel m bs w sc src tgt p.2
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons hj hr => fun p h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, hj⟩
    · exact casesRel_jumpT hr p h

/-- **The terminator of a block of a defined function**: `TermRel`-related to a Vellvm one, and it
reads no `@main` `argv` level (`argvUnusedD` of F6, through `sc0_argv` and `term_noloc`, as
`argvUnusedL_of_corr5`). -/
theorem termRel_of_strCtx {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn0 : Func}
    {l1 : List Event} {s1 : St} (hS : StrCtx p m f fn0 l1 s1)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    ∃ bs w sc src vt, TermRel m bs w sc src fn.ty.ret vt b.term ∧
      ∀ lvl, ArgvLvl m g lvl → termUsesLoc lvl b.term = false := by
  obtain ⟨hp, ⟨⟨ws, hCW⟩, -⟩, -⟩ := hS
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  have hB' := hB
  obtain ⟨sc0, -, -, -, -, -, hT⟩ := hB'
  refine ⟨_, _, _, _, _, hT, ?_⟩
  rintro lvl ⟨fn', hfn', rfl, hn, hl⟩
  rw [hg] at hfn'
  cases hfn'
  have hlen := hR.len
  rw [hl] at hlen
  obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
    match h : d.df_args, hlen with
    | [a0, av], _ => exact ⟨a0, av, rfl⟩
  have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
    rw [hR.name, hn]; exact Equiv.Corr.name_main_iff.2 rfl
  have hargv : Equiv.Corr.argvOf d = some av := by simp [Equiv.Corr.argvOf, hmain, hargs]
  have hav := Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp (List.mem_of_getElem? hd)
  have h0 := Equiv.Corr.argvUnusedD_of hav hargv
  rw [List.any_eq_false] at h0
  have hBs : ∀ vb ∈ d.df_instrs.blks, Equiv.Corr.blockMentionsD av vb = false :=
    fun vb hvb => Bool.eq_false_iff.2 (h0 vb hvb)
  obtain ⟨sc1, h1, -, -, hT1⟩ :=
    Equiv.Corr.sc0_argv hR hW hargs (fun p _ => Equiv.Corr.scope_argv hR hW hargs p) hb hB
  have hvm := hBs vb (List.mem_of_find?_eq_some hf)
  simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at hvm
  exact Equiv.Corr.term_noloc hT1 (Equiv.Corr.getElem1_append h1) hBs hvm.2

/-- `termRel_of_strCtx` in the setting `AvCtx` (only its `StrCtx` part is used). -/
theorem termRel_of {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    ∃ bs w sc src vt, TermRel m bs w sc src fn.ty.ret vt b.term ∧
      ∀ lvl, ArgvLvl m g lvl → termUsesLoc lvl b.term = false := by
  obtain ⟨p, fn0, l1, s1, hS, -⟩ := hc
  exact termRel_of_strCtx hS hg hb

/-- A defined function of a module of the setting has no parameter or return attributes and is
not variadic (`hA_of_inF6` through `FuncRel`, from `InF6` and `CorrP`; shared by
`fnFacts_of_avCtx` and `ArgvStrLowNewRestTerm.sizeTermArm`). -/
theorem fnFacts_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false := by
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨hpa0, hpa1, -⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d (List.mem_of_getElem? hd)
  have h := hR.paramAttrs_empty hpa1
  rw [List.all_eq_true] at h
  refine ⟨List.all_eq_true.2 fun a ha => ?_, hR.retAttrs_empty hpa0, hR.va⟩
  have h' := h a ha
  simp only [decide_eq_true_eq] at h'
  rw [h']; rfl

/-- A defined function of the setting: no parameter or return attributes, not variadic
(`fnFacts_of_corrP` at the setting's `InF6` and `CorrP`). -/
theorem fnFacts_of_avCtx {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false := by
  obtain ⟨p, fn0, l, s1, ⟨hp, hcp, -⟩, -⟩ := hc
  exact fnFacts_of_corrP hp hcp hg

/-! ## Operand evaluation keeps the state -/

section
variable [Who] {sb : BlockId}

/-- **An `OpdOff` operand's evaluation keeps the whole state**: a register read, or a `ConstRel`
constant (`constEval_fixesSt`). -/
theorem fixes_opdEval_off {ρ : Env} {op : Opd} (h : OpdOff sb ρ op) :
    Fixes (id : St → St) (Opd.eval ρ op : M Val) := by
  cases op with
  | loc lvl =>
    cases hv : ρ[lvl]? with
    | none => simp only [Opd.eval, hv]; exact Equiv.Ops.MemInvInitF6L.skeeps_throwIllFormed _
    | some v => rw [Opd.eval_loc hv]; exact Fixes.pure' _
  | const c =>
    obtain ⟨m, dt, e, hc⟩ := h
    rw [Opd.eval_const]; exact Equiv.Ops.MemInvInitF6L.constEval_fixesSt hc

/-- List form of `fixes_opdEval_off`. -/
theorem fixes_opdEvalList_off {ρ : Env} : ∀ {os : List Opd}, (∀ op ∈ os, OpdOff sb ρ op) →
    Fixes (id : St → St) (Opd.evalList ρ os : M (List Val))
  | [], _ => by simp only [Opd.evalList, List.mapM_nil]; exact Fixes.pure' _
  | op :: os, h => by
    simp only [Opd.evalList, List.mapM_cons]
    exact Fixes.bind (fixes_opdEval_off (h op (List.mem_cons_self ..))) fun _ =>
      Fixes.bind (fixes_opdEvalList_off fun o ho => h o (List.mem_cons_of_mem _ ho)) fun _ =>
        Fixes.pure' _

/-- **`takeJump`'s run** with `OpdOff` edge values: the state is kept, and the new frame is the
same function's, with no pending call, and registers the inherited prefix of `ρ` then values off
the `argv` blocks. -/
theorem takeJump_off (h1 : 1 ≤ sb) {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump} {o : Orc}
    {s s' : St} {l : List Event} {cf : CallFrame} (hs : AddrsOff sb s)
    (h : (takeJump fn fr ρ [] [] j : M CallFrame).run o s = .ret l (.ok cf, s'))
    (hargs : ∀ op ∈ j.args, OpdOff sb ρ op) :
    s' = s ∧ ∃ fr' : FnFrame, cf = .fn fr' ∧ fr'.fn = fr.fn ∧ fr'.callArgs = [] ∧
      ∃ k vs, fr'.env = Env.jump ρ k vs ∧ ∀ v ∈ vs, ValOff (argvBlks sb) v := by
  unfold takeJump at h
  obtain ⟨_, tb, s1, _, h1', hA⟩ := run_bind_ok_inv h
  obtain ⟨-, rfl⟩ := UBFreeOracleIndepAFnStep.block?_run h1'
  obtain ⟨_, vs, s2, _, h2, hB⟩ := run_bind_ok_inv hA
  rw [SemM.run_pure] at hB; cases hB
  have e : (ρ ++ ([] : List Val).toArray) = ρ := by simp
  rw [e] at h2
  have hv := (kt_opdEvalList_off h1 hargs).run (o := o) hs
  rw [h2] at hv
  exact ⟨(fixes_opdEvalList_off hargs).run h2, _, rfl, rfl, rfl, _, _, rfl,
    fun v hv' => hv.1 v (by simpa using hv')⟩

end

/-! ## The configurations after the step -/

/-- **`popFrame`** keeps the contents and every block's `escaped` flag (`meta?_endAll`: only
`live` changes). -/
theorem popFrame_esc {mm mm' : Mem} (h : mm.popFrame = .ok mm') : MemEsc mm mm' := by
  obtain ⟨-, -, -, -, -, -, hc, hsz⟩ := Mem.popFrame_eq_ok h
  refine ⟨MemEsc.of_contents hc, by rw [hsz]; exact Nat.le_refl _, fun b _ k hk => ?_⟩
  unfold Mem.popFrame at h
  split at h
  · cases h
  · rename_i fr0 frs _
    cases h
    change (mm.endAll fr0.blks).meta? b = some k at hk
    rw [Mem.meta?_endAll] at hk
    cases h0 : mm.meta? b with
    | none => rw [h0] at hk; cases hk
    | some k0 =>
      rw [h0] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      subst hk
      exact ⟨k0, rfl, by split <;> rfl⟩

/-- **A jump**: the same function's frame, the memory kept, the registers the inherited prefix
(F1 as before, `@main`'s `argv` level included) then values off the `argv` blocks. -/
theorem strAvAt_jump {m : Module} {sb : BlockId} {fr fr' : FnFrame} {st : List CallFrame}
    {s s' : St} (hI : StrAvAt m sb (.exec (.fn fr) st, s)) (hmem : s'.mem = s.mem)
    (ha : StrAddrs sb s'.addrs) (hfn : fr'.fn = fr.fn) (hca : fr'.callArgs = []) {k : Nat}
    {vs : List Val} (henv : fr'.env = Env.jump fr.env k vs)
    (hvs : ∀ v ∈ vs, ValOff (argvBlks sb) v) : StrAvAt m sb (.exec (.fn fr') st, s') := by
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) := List.mem_cons_self ..
  refine ⟨hmem ▸ hI.bound, ⟨?_, ?_, ?_, ?_, ?_⟩, hmem ▸ hI.mem, ha, hmem ▸ hI.stack⟩
  · intro fr0 hfr0 k0 u hu
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0
      rw [henv, Env.getElem?_jump] at hu
      split at hu
      · rcases hI.regs.env fr hfrm k0 u hu with h3 | ⟨hl, h3⟩
        · exact .inl h3
        · exact .inr ⟨hfn ▸ hl, h3⟩
      · exact .inl (hvs u (List.mem_of_getElem? hu))
    · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k0 u hu
  · intro fr0 hfr0 u hu
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0; rw [hca] at hu; cases hu
    · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu
  · intro e he
    simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
    exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0

/-- **A return**: the result is off the `argv` blocks, the frames below are the old ones, and the
memory keeps the contents and the `escaped` flags. -/
theorem strAvAt_ret {m : Module} {sb : BlockId} {fr : FnFrame} {st : List CallFrame} {s s' : St}
    {v : Val} (hI : StrAvAt m sb (.exec (.fn fr) st, s)) (hv : ValOff (argvBlks sb) v)
    (hme : MemEsc s.mem s'.mem) (ha : StrAddrs sb s'.addrs) (hstk : StrStack sb s'.mem) :
    StrAvAt m sb (.ret (.ret v) st, s') := by
  refine ⟨Nat.lt_of_lt_of_le hI.bound hme.size, ⟨?_, ?_, ?_, ?_, ?_⟩,
    StrMem.of_esc hI.bound hI.mem hme, ha, hstk⟩
  · intro fr0 hfr0 k u hu; exact hI.regs.env fr0 (List.mem_cons_of_mem _ hfr0) k u hu
  · intro fr0 hfr0 u hu; exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ hfr0) u hu
  · intro e he; exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0; exact hv

/-! ## The case -/

/-- **`TermCase`** (proved). -/
theorem termCase : TermCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, hhd⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have h1sb := sb_pos_av hc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hadd hstk ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  unfold fnStep at h1
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  have hi : b.insts[fr.pc]? = none := by simpa [headInst, hfe, hb] using hhd
  rw [hi] at hr2
  simp only at hr2
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) :=
    List.mem_cons_self ..
  obtain ⟨hpa, hra, hva⟩ := fnFacts_of_avCtx hc hfe
  obtain ⟨bs, w, sc, src, vt, hT, hu⟩ := termRel_of hc hfe hb
  generalize b.term = t at hT hu hr2
  -- an operand the terminator reads is off the `argv` blocks
  have hO : ∀ {sc' dt e} {op : Opd}, OpdRel m sc' dt e op →
      (∀ lvl, op = .loc lvl → termUsesLoc lvl t = true) → OpdOff sb fr.env op :=
    fun ho hl => opdOff_of_rel ho fun lvl he v hv =>
      regsOff hI.regs hfrm (fun hA => by have := hu lvl hA; rw [hl lvl he] at this; cases this) v hv
  have hJ : ∀ {tgt : Equiv.Corr.BlockId} {j : Jump}, JumpRel m bs w sc src tgt j → j ∈ t.jumps →
      ∀ op ∈ j.args, OpdOff sb fr.env op := fun hj hjt op hop => by
    obtain ⟨-, -, vb, -, hP⟩ := hj
    obtain ⟨dt, e, ho⟩ := phiArgs_opd hP op hop
    refine hO ho fun lvl he => ?_
    subst he
    simp only [termUsesLoc, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨_, hjt, _, hop, by simp [opdIsLoc]⟩
  cases hT with
  | ret _ ho =>
    have hoo := hO ho fun lvl he => by subst he; simp [termUsesLoc, Term.opdTys, opdIsLoc]
    obtain ⟨_, v0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hs3 : s3 = s := (fixes_opdEval_off hoo).run h3
    have hv0 : ValOff (argvBlks sb) v0 := by
      have k := (kt_opdEval_off h1sb hoo).run (o := o) (s := s) hI.addrs
      rw [h3] at k; exact k.1
    obtain ⟨_, v, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    rw [hra, UBFreeOracleIndepAFnStep.checkAttrs_empty] at h5
    have hm4 : s4.mem = s3.mem := (mfix_applyPoison v0).run h5
    have hv := rets_applyPoison_off (argvBlks sb) v0 o s3 _ _ _ h5 hv0
    obtain ⟨rfl, hp⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra h6
    simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
    have hp' : s.mem.popFrame = .ok s'.mem := by rw [← hs3, ← hm4]; exact hp
    exact strAvAt_ret hI hv (popFrame_esc hp') hadd hstk
  | retVoid _ =>
    obtain ⟨rfl, hp⟩ := UBFreeOracleIndepAFnStep.leave_ret_ok hva hpa hra hr2
    simp only [FVM.execK_ret, Sum.inl.injEq] at h2; subst h2
    exact strAvAt_ret hI .unit (popFrame_esc hp) hadd hstk
  | condBr ho hj1 hj2 =>
    have hoo := hO ho fun lvl he => by subst he; simp [termUsesLoc, Term.opdTys, opdIsLoc]
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hs3 : s3 = s := (fixes_opdEval_off hoo).run h3
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAFnStep.mkeeps_asCond 1 _ cv0).run h5
    have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond 1 _ cv0).run h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    rw [SemM.run_pure] at h8; cases h8
    simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
    have hs4 : AddrsOff sb s4 := by
      show StrAddrs sb s4.addrs
      rw [ha4, hs3]; exact hI.addrs
    obtain ⟨hs5, fr', rfl, hfn, hca, k, vs, henv, hvs⟩ := takeJump_off h1sb hs4 h7 (by
      split
      · exact hJ hj1 (by simp [Term.jumps])
      · exact hJ hj2 (by simp [Term.jumps]))
    exact strAvAt_jump hI (by rw [hs5, hm4, hs3]) hadd hfn hca henv hvs
  | br hj =>
    obtain ⟨_, cf, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    rw [SemM.run_pure] at h4; cases h4
    simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
    obtain ⟨hs3, fr', rfl, hfn, hca, k, vs, henv, hvs⟩ :=
      takeJump_off h1sb hI.addrs h3 (hJ hj (by simp [Term.jumps]))
    exact strAvAt_jump hI (by rw [hs3]) hadd hfn hca henv hvs
  | @switch sz e c dflt jd brs cs ho hj hcs =>
    have hoo := hO ho fun lvl he => by subst he; simp [termUsesLoc, Term.opdTys, opdIsLoc]
    obtain ⟨_, cv0, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    have hs3 : s3 = s := (fixes_opdEval_off hoo).run h3
    obtain ⟨_, cv, s4, _, h5, h6⟩ := run_bind_ok_inv h4
    have hm4 : s4.mem = s3.mem := (UBFreeOracleIndepAFnStep.mkeeps_asCond _ _ cv0).run h5
    have ha4 : s4.addrs = s3.addrs := (Equiv.Ops.AddrsKeep.akeeps_asCond _ _ cv0).run h5
    obtain ⟨_, cf, s5, _, h7, h8⟩ := run_bind_ok_inv h6
    rw [SemM.run_pure] at h8; cases h8
    simp only [FVM.execK_inl, Sum.inl.injEq] at h2; subst h2
    have hs4 : AddrsOff sb s4 := by
      show StrAddrs sb s4.addrs
      rw [ha4, hs3]; exact hI.addrs
    obtain ⟨hs5, fr', rfl, hfn, hca, k, vs, henv, hvs⟩ := takeJump_off h1sb hs4 h7 (by
      generalize hf : List.find? _ cs = r
      cases r with
      | none => exact hJ hj (by simp [Term.jumps])
      | some p =>
        have hpm := List.mem_of_find?_eq_some hf
        obtain ⟨tg, hp⟩ := casesRel_jumpT hcs p hpm
        refine hJ hp ?_
        simp only [Term.jumps, List.mem_cons, List.mem_map]
        exact .inr ⟨p, hpm, rfl⟩)
    exact strAvAt_jump hI (by rw [hs5, hm4, hs3]) hadd hfn hca henv hvs
  | unreachable => exact absurd hr2 (by simp [ub, SemM.run_throw])

end Equiv.Whole.ArgvStrEq

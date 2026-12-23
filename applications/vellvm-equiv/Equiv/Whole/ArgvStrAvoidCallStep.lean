import Equiv.Whole.ArgvStrAvoidCallArgs
import Equiv.Whole.ArgvStrAvoidResumeShape
import Equiv.Whole.ArgvStrAvoidAlloc
import Equiv.Whole.ArgvStrAvoidCall
import Equiv.Whole.UBFreeOracleIndepAEnvAvoid
import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot
import Equiv.Whole.MemInvInitF6Back
import Equiv.Whole.CallStepF6
import Equiv.Whole.WalkLibLocalsF6

/-!
# The L-side half of the `argv` lock: the call

`callCase_of : IntrOffStmt → CallCase` (`CallCase` as stated in `ArgvStrAvoid`, no restatement):
`fnStep` at a `call` (`IR/Sem/Step.lean:1225`).

* `callRel_of`: `CorrP`'s `CallRel` and F6's `callOkD5` make the call `callL5 false`
  (`Equiv.Corr.call_ok5`), each argument an `OpdRel` operand, and none of them `@main`'s `argv`
  level (`argvUnusedD` of F6, through `sc0_argv` and `args_noloc`, as `storeRel_of`). F1 then makes
  every argument `OpdOff`.
* **The callee arm** (`keeps_beginCall_callee_off`, this file): `beginCall` at a defined or declared
  callee keeps the state, and its call target's arguments are off the `argv` blocks. Port of
  `UBFreeOracleIndepAEnvAvoid.keeps_beginCall_callee_av` with `OpdOff` registers in place of
  `EnvAvoidL`, the callee attributes of the setting (`funcAttrs_of_shapeCtx`,
  `declAttrsNilL_of_shapeCtx`, `funcFacts_of_avCtx`) in place of `InF4L`, and `callL5` in place of
  `callL4`. A `tail` call hides the caller's frame (`run_hideFrame`), which keeps the contents, the
  block count and every `escaped` flag (`escKeep_hideMem`), so F2 holds (`StrMem.of_esc`). The new
  pending call's arguments are the suspended frame's `callArgs`.
* **The intrinsic arm** (`IntrOffStmt`, the statement of `sRun_beginCall_intr_off`):
  `beginCall` at `llvm.memcpy`/`memmove`/`memset` `SKeep`s the memory and
  returns `unit`, which is pushed. F2 then holds as at a store.

`callCase_of` takes the intrinsic arm as its premise; `callCase := callCase_of intrOff`
(`ArgvStrAvoidAssembly`, with `intrOff` from `ArgvStrAvoidCallIntr`).

Port of the A route's `UBFreeOracleIndepAEnvAvoid.fnStepCallCase` to `StrAvAt`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel InstRel CodeRel ArgsRel opdIsLoc)
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL)

/-! ## The call's operands -/

/-- Every argument of an `ArgsRel` list is an `OpdRel` operand. -/
theorem argsRel_opd {m : Module} {sc : Equiv.Corr.Scope} :
    ∀ {cps : List ParamAttrs} {args} {as : List Arg}, ArgsRel m sc cps args as →
      ∀ x ∈ as, ∃ dt e, OpdRel m sc dt e x.val
  | _, _, _, .nil, _, h => by simp at h
  | _, _, _, .cons _ _ _ ho hr, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, _, ho⟩
    · exact argsRel_opd hr x h

/-- **A call of a defined function's block is `callL5 false`** (F6's `callOkD5` through
`call_ok5`), from `InF6` and `CorrP` alone (the first half of `callRel_of`). -/
theorem callL5_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) : Equiv.Corr.callL5 false c = true := by
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hC, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hC hi
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hCR =>
    have hG := Equiv.Whole.MemInvInitF6Back.globOnly_of_corrWith hCW
    have hdv := Equiv.Corr.declsNoVarargs_of_builtin (Equiv.Corr.declsBuiltin_of_corr5 ⟨ws, hCW⟩
      (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp))
    have hw := Equiv.Corr.shapeOk_of_check hCW.1
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) (List.mem_of_getElem? hi)
    have hok := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb (List.mem_of_getElem? hcode)
      ⟨_, _, _, _, rfl⟩
    exact Equiv.Corr.call_ok5 hG hdv (fun h => nomatch h)
      (Equiv.Whole.WalkLibLocalsF6.memIntr_hdecl6 hp) hw hCR hok

/-- **A call of a defined function's block**: `callL5 false` (`callL5_of_ctx`), its arguments
`OpdRel` operands, and none of them `@main`'s `argv` level (`argvUnusedD` of F6, as
`storeRel_of`). -/
theorem callRel_of {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call} (hi : b.insts[pc]? = some (.call c)) :
    Equiv.Corr.callL5 false c = true ∧
      ∀ x ∈ c.args, (∃ sc dt e, OpdRel m sc dt e x.val) ∧
        ∀ lvl, ArgvLvl m g lvl → opdIsLoc lvl x.val = false := by
  obtain ⟨pp, fn0, l1, s1, ⟨hp, hcp, -⟩, -⟩ := hc
  have hL := callL5_of_ctx hp hcp hg hb hi
  obtain ⟨⟨_ws, hCW⟩, -⟩ := hcp
  obtain ⟨d, w, hd, -, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  have hB' := hB
  obtain ⟨sc0, -, -, -, hC, -, -⟩ := hB'
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hC hi
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower pp).m_definitions := List.mem_of_getElem? hd
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hCR =>
    refine ⟨hL, fun x hx => ?_⟩
    refine ⟨let ⟨dt', e', h'⟩ := argsRel_opd hCR.args x hx; ⟨_, dt', e', h'⟩, ?_⟩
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
    have hav := Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm
    have h0 := Equiv.Corr.argvUnusedD_of hav hargv
    rw [List.any_eq_false] at h0
    obtain ⟨sc1, h1, hC1, -, -⟩ :=
      Equiv.Corr.sc0_argv hR hW hargs (fun p _ => Equiv.Corr.scope_argv hR hW hargs p) hb hB
    have hvm := Bool.eq_false_iff.2 (h0 vb hvb)
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at hvm
    obtain ⟨sc2, id2, ins2, md2, hI2, hmem, hsc⟩ := codeRel_get_memS hC1 hi
    have hins := List.any_eq_false.1 hvm.1.2 _ hmem
    cases hI2 with
    | op h => nomatch h
    | call hC2 =>
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_true, not_or, Bool.not_eq_true] at hins
      have hn2 := Equiv.Corr.args_noloc hC2.args (hsc _ h1) hins.2
      rw [List.any_eq_false] at hn2
      have := hn2 (x.val, x.ty) (List.mem_map.mpr ⟨x, hx, rfl⟩)
      simpa using this

/-! ## The callee arm -/

section
variable [Who] {sb : BlockId} {a : Addrs} {mm : Mem}

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain: the target
refusal, or a call target whose arguments are off the `argv` blocks. -/
theorem keeps_beginTail_off (cfg : SemCfg) (h1 : 1 ≤ sb) (ha : StrAddrs sb a) {ρ : Env}
    {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) {args : List Arg}
    (h : ∀ x ∈ args, OpdOff sb ρ x.val ∧ x.attrs = {})
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧
        ∀ v ∈ tgt.args, ValOff (argvBlks sb) v)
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
  | some why => exact keeps_refusedTail_off h1 ha hps args h why
  | none =>
    refine Keeps.bind' (keeps_evalCallArgs_off cfg h1 ha hps args h pend) fun vs hvs => ?_
    rw [hk, pure_bind]
    exact Keeps.pure' ⟨_, rfl, hvs⟩

/-- **`beginCall` at a defined or declared callee of the setting keeps the state, and its call
target's arguments are off the `argv` blocks**: `UBFreeOracleIndepAEnvAvoid.keeps_beginCall_callee_av`
at `OpdOff` arguments and `callL5`. -/
theorem keeps_beginCall_callee_off (cfg : SemCfg) {m : Module} {f : FnId} {o : Orc}
    (hc : AvCtx m f o sb) (fn : Func) {ρ : Env} (c : Call)
    (hcl : Equiv.Corr.callL5 false c = true) (hci : ∀ i, c.callee ≠ .intrinsic i)
    (h1 : 1 ≤ sb) (ha : StrAddrs sb a) (hok : ∀ x ∈ c.args, OpdOff sb ρ x.val) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧
        ∀ v ∈ tgt.args, ValOff (argvBlks sb) v)
      (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hsh := shapeCtx_of_avCtx hc
  have hdecl : DeclAttrsNilL m := declAttrsNilL_of_shapeCtx hsh
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [Equiv.Corr.callL5, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcal, hargs⟩, hat⟩, hra⟩, hmd⟩, hcc⟩, htk⟩, hva⟩, hps⟩, hret⟩, hin⟩ := hcl
  subst hat hra hmd hcc
  have hok' : ∀ x ∈ args, OpdOff sb ρ x.val ∧ x.attrs = {} :=
    fun x hx => ⟨hok x hx, (hargs x hx).2⟩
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
      obtain ⟨hpa, hgr⟩ := funcAttrs_of_shapeCtx hsh hg
      have hgv := (funcFacts_of_avCtx hc hg).2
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
        exact keeps_beginTail_off cfg h1 ha hps' hok' _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact keeps_refusedTail_off h1 ha (fun _ => rfl) args hok' _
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
            · rw [(hok' a (List.mem_of_mem_drop ha)).2]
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
        exact keeps_beginTail_off cfg h1 ha hpsV hok' _ _ _ _ hva'
      · simp only [pure_bind]
        exact keeps_refusedTail_off h1 ha (fun _ => rfl) args hok' _

end

/-! ## The case -/

/-- **The intrinsic arm** (`sRun_beginCall_intr_off`):
`beginCall` at a memory intrinsic, without the interpreter cap, from `OpdOff` arguments,
`SKeep`s the memory and returns `unit`. -/
def IntrOffStmt : Prop :=
  ∀ [Who] {sb : BlockId} {a : Addrs} {mm : Mem} (cfg : SemCfg), cfg.bulkLimit = none →
    ∀ (m : Module) (fn : Func) (ρ : Env) (c : Call), Equiv.Corr.callL5 false c = true →
      (∃ i, c.callee = .intrinsic i) → 1 ≤ sb → StrAddrs sb a → StrMem sb mm →
      (∀ x ∈ c.args, OpdOff sb ρ x.val) →
      SRun sb a mm (· = .inr Val.unit) (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val))

/-- **`CallCase`** from the intrinsic arm. -/
theorem callCase_of (hIntr : IntrOffStmt) : CallCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, c0, hhd⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  have h1sb := sb_pos_av hc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk ⊢
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  unfold fnStep at h1
  obtain ⟨_, fn, s1', _, h1a, hr1⟩ := run_bind_ok_inv h1
  obtain ⟨hfe, e1⟩ := UBFreeOracleIndepAFnStep.func?_run h1a
  obtain ⟨_, b, s2, l2, h2a, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, e2⟩ := UBFreeOracleIndepAFnStep.block?_run h2a
  rw [e2, e1] at hr2
  have hi : b.insts[fr.pc]? = some (.call c0) := by
    simpa [headInst, hfe, hb] using hhd
  obtain ⟨hcl, hargsR⟩ := callRel_of hc hfe hb hi
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) :=
    List.mem_cons_self ..
  have hO : ∀ {sc' dt e} {op : Opd}, OpdRel m sc' dt e op →
      (∀ lvl, ArgvLvl m fr.fn lvl → opdIsLoc lvl op = false) → OpdOff sb fr.env op :=
    fun ho hl => opdOff_of_rel ho fun lvl he w hw =>
      regsOff hI.regs hfrm (fun hA => by
        have := hl lvl hA; rw [he] at this; simp [opdIsLoc] at this) w hw
  have hok : ∀ x ∈ c0.args, OpdOff sb fr.env x.val := fun x hx =>
    let ⟨⟨_, _, _, hr⟩, hl⟩ := hargsR x hx
    hO hr hl
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  split at hr2
  · rename_i c1 hc1; rw [hi] at hc1; cases hc1
    obtain ⟨_, r, s3, _, h3, h4⟩ := run_bind_ok_inv hr2
    by_cases hci : ∃ i, c0.callee = .intrinsic i
    · -- the intrinsic arm: `unit` is pushed
      obtain ⟨-, hk3, hr⟩ := hIntr (a := s.addrs) (mm := s.mem) {} rfl m fn fr.env c0 hcl hci h1sb
        hI.addrs hI.mem hok o s _ _ s3 rfl rfl h3
      cases hr _ rfl
      dsimp only at h4; rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.execK_inl, Sum.inl.injEq] at h2
      subst h2
      refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd, hstk⟩
      · intro fr0 hfr0 k u hu'
        simp only [cfgFrames, List.mem_cons] at hfr0
        rcases hfr0 with h0 | h0
        · cases h0
          simp only at hu'
          rw [Array.getElem?_push] at hu'
          split at hu'
          · cases hu'; exact .inl .unit
          · exact hI.regs.env fr hfrm k u hu'
        · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu'
      · intro fr0 hfr0 u hu'
        simp only [cfgFrames, List.mem_cons] at hfr0
        rcases hfr0 with h0 | h0
        · cases h0; exact hI.regs.callArgs fr hfrm u hu'
        · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu'
      · intro e he
        simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
        exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
      · intro c2 st0 h0; cases h0
      · intro r0 st0 h0; cases h0
      · intro b0 o0 hb0
        rcases hk3.2 b0 o0 with e | e
        · rw [e]; exact hI.mem.frag b0 o0 hb0
        · exact e
      · intro b0 hb0 k hk
        rw [hk3.1] at hk
        exact hI.mem.notEscaped b0 hb0 k hk
    · -- the callee arm: a new pending call, the frame suspended
      obtain ⟨-, hm3, hv⟩ := keeps_beginCall_callee_off (a := s.addrs) (mm := s.mem) {} hc fn c0
        hcl (fun i h => hci ⟨i, h⟩) h1sb hI.addrs hok o s _ _ s3 rfl rfl h3
      obtain ⟨tgt, rfl, hargs⟩ := hv _ rfl
      have hB3 : sb + 1 < s3.mem.blocks.size := by rw [hm3]; exact hB
      have hM3 : StrMem sb s3.mem := by rw [hm3]; exact hI.mem
      have hregs : ∀ (fr' : FnFrame), fr'.env = fr.env → fr'.fn = fr.fn → fr'.callArgs = tgt.args →
          StrRegs m sb (MState.call tgt (CallFrame.fn fr' :: st), s') := by
        intro fr' he hf ha'
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro fr0 hfr0 k u hu'
          simp only [cfgFrames, List.mem_cons] at hfr0
          rcases hfr0 with h0 | h0
          · cases h0
            rw [he] at hu'
            have := hI.regs.env fr hfrm k u hu'
            rw [hf]; exact this
          · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu'
        · intro fr0 hfr0 u hu'
          simp only [cfgFrames, List.mem_cons] at hfr0
          rcases hfr0 with h0 | h0
          · cases h0; rw [ha'] at hu'; exact hargs u hu'
          · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu'
        · intro e he'
          simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he'
          exact hI.regs.envArgs e (List.mem_cons_of_mem _ he')
        · intro c2 st0 h0 i v hv'
          cases h0
          exact .inl (hargs v (List.mem_of_getElem? hv'))
        · intro r0 st0 h0; cases h0
      dsimp only at h4
      split at h4
      · obtain ⟨_, _, s4, _, h5, h6⟩ := run_bind_ok_inv h4
        rw [Equiv.Sim.L.run_hideFrame (byvalFree_of_avCtx hc hfe)] at h5; cases h5
        obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h6
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at h2
        subst h2
        exact ⟨Nat.lt_of_lt_of_le hB hsz, hregs _ rfl rfl rfl,
          StrMem.of_esc hB3 hM3 (MemEsc.of_escKeep (escKeep_hideMem s3 true)), hadd, hstk⟩
      · obtain ⟨_, cr, s5, _, h7, h8⟩ := run_bind_ok_inv h4
        cases UBFreeOracleIndepAFnStep.retAttrs_run h7
        rw [SemM.run_pure] at h8; cases h8
        simp only [FVM.execK_call, Sum.inl.injEq] at h2
        subst h2
        exact ⟨Nat.lt_of_lt_of_le hB hsz, hregs _ rfl rfl rfl, hM3, hadd, hstk⟩
  · rename_i t cw count al sd hc1; rw [hi] at hc1; cases hc1
  · rename_i i' hnc _ hc1; rw [hi] at hc1; cases hc1; exact absurd rfl (hnc c0)
  · rename_i hc1; rw [hi] at hc1; cases hc1

end Equiv.Whole.ArgvStrEq

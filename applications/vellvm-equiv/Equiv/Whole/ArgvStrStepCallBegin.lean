import Equiv.Whole.ArgvStrStepCallResume
import Equiv.Whole.ArgvStrStepCallEnv
import Equiv.Whole.UBFreeOracleIndepABeginCall
import Equiv.Whole.UBFreeOracleIndepAStack
import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Whole.ArgvStrBundles

/-!
# The `beginCall` arm of `.call` (`CallArmStmt BeginCallG`)

`callArm_beginCall : CallArmStmt BeginCallG`: at a reached `"todo"` configuration
`.exec (.fn fr) st` whose instruction is a `call` of a defined or declared callee, under the `.call`
bundle (`StrHypCall`), the two runs of `fnStep {} m fr` (`IR/Sem/Step.lean:1225`) from
`ArgvStrEq`-related states are related. With `callArm_envAct` (ArgvStrStepCallEnv) and
`callArm_fnResume_of` (ArgvStrStepCallResume), `callStrOf_of_resumeShape` closes `CallStrOfStmt`
from `CallResumeShapeStmt` alone.

| step of `fnStep` at `call c` | F6 | why both sides run alike |
|---|---|---|
| `m.func?`, `Func.block?` | lookups | read no memory |
| `Callee.resolve`, `codeTy`, `Code.paramAttrs`/`retAttrs` | a defined or declared callee (`strInstKind`) | read the module only (`memFree_func?`, `memFree_decl?`) |
| the ABI and argument refusals | the callee's attributes are `{}` (`modFacts_F6`, `declAttrsNil_F6`), the call site's too (`callSite_F6`) | `none` (`abiMismatchArgs_plain'`, `argsRefusal_plain'`, `siteAddrRefusal_nil`) |
| `checkCallArgs` | the arguments are plain operands (`callSite_F6`, `CorrP`'s `ArgsRel`) | `opdEval` reads no memory; `checkArg` at `[{}, {}]` is `applyPoison {}` three times, which reads only whether a pointer has an address (`sk_checkArg`) |
| `checkStoreBacks`, `raiseRefused`, `chargeCopies`, `makeCopies` | plain values, `copyCharge = 0` | no memory (`checkStoreBacks_vals`, `memFree_raiseRefused_vals`, `chargeCopies_zero`, `makeCopies_vals`) |
| `vaNoteCall` | a defined callee is not variadic; a declaration's is `pure ()` | none |
| `Call.targetRefusal?` | left open | either branch is one of the above |
| `if tail then hideFrame fn ρ true` | no `byval` parameter (`modFacts_F6`) | `St.hideMem true` marks the top frame's blocks, none of them `sb` (`StrHypCall.frames`, `MemStrEq.hideMem_true`) |
| `tgt.retAttrs m` | a lookup | reads no memory |

`beginCall` keeps the state (`KeepsSt`), so the tail hide runs at the reached state, whose frames
own no `sb`. The proof pairs the two facts (`SK`: `SS` at every precondition and `KeepsSt`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4 DeclAttrsNilL)

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-! ## Static facts of a related F6 module -/

section StaticFacts

/-- The declarations of a related F6 module have no parameter or return attributes (`declOkD` of
F6, through `DeclRel`; as `ArgvStrAvoidResumeShape.declAttrsNilL_of_avCtx`). -/
theorem declAttrsNil_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : DeclAttrsNilL m := by
  have hdo := Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp
  obtain ⟨ws, hC⟩ := hc.1
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := List.all_eq_true.1 hdo vd (List.mem_filter.1 hvd).1
  refine ⟨Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok, ?_⟩
  have hnil : vd.dc_param_attrs.1 = [] := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hok.1.1.1.1.2
  have h2 := hr.2.1
  rw [hnil] at h2
  exact Equiv.Corr.PAttrRel.nil_eq h2

-- `opdPlain_of_opdRel`: `ArgvStrBundles`'s (same statement).

/-- The arguments of a related call are plain operands. -/
theorem argsRel_opdPlain {m : Module} {sc : Equiv.Corr.Scope} :
    ∀ {cps : List ParamAttrs} {args} {as : List Arg}, Equiv.Corr.ArgsRel m sc cps args as →
      ∀ a ∈ as, OpdPlain a.val
  | _, _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, _, .cons _ _ _ hO h => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact opdPlain_of_opdRel hO
    · exact argsRel_opdPlain h a ha

/-- **A call of a related F6 module** has no function or return attributes, its arguments none,
and its arguments are plain operands: `CorrP`'s `CallRel`, with `callOkD5`'s annotations
(`tail`/`notail` only) and arguments (`immarg` only, which `ArgsRel` excludes); as
`ArgvStrAvoidResumeShape.callSite_of_avCtx`, plus the operands. -/
theorem callSite_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat}
    {b : Block} (hb : fn.blocks[l]? = some b) {pc : Nat} {c : Call}
    (hi : b.insts[pc]? = some (.call c)) :
    c.attrs = {} ∧ c.retAttrs = {} ∧ ∀ a ∈ c.args, a.attrs = {} ∧ OpdPlain a.val := by
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hC =>
  obtain ⟨s, hfe, -, -, -, hA, -, -, -, hfaR, hrs, -, -, -⟩ := hC
  subst hfe
  have hvb : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hci := List.mem_of_getElem? hcode
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts
    (Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvb hci ⟨_, _, _, _, rfl⟩)
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hparts.annsOk
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hA ?_
    have hFa := hparts.argsOk
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hA hpa0
  rw [Equiv.Sim.Call.ann_fun_attributes_tail anns hann'] at hfaR
  rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hann'] at hrs
  refine ⟨Equiv.Corr.FnAttrRel.nil_call_eq hfaR, hrs.nil_eq.1, fun a ha => ⟨?_, argsRel_opdPlain hA a ha⟩⟩
  have := List.all_eq_true.1 hat a ha
  simpa using this

end StaticFacts

/-! ## The tail hide -/

section HideKit
variable {sb : BlockId} {o : Orc}

/-- A fold of `modifyMeta` keeps the stack. -/
theorem stack_foldl_modifyMeta (g : BlockMeta → BlockMeta) :
    ∀ (bs : List BlockId) (mm : Mem), (bs.foldl (fun m b => m.modifyMeta b g) mm).stack = mm.stack
  | [], _ => rfl
  | b :: bs, mm => by
    rw [List.foldl_cons, stack_foldl_modifyMeta g bs]
    rfl

theorem stack_setFrameHidden (mm : Mem) (h : Bool) : (mm.setFrameHidden h).stack = mm.stack := by
  unfold Mem.setFrameHidden
  split
  · rfl
  · exact stack_foldl_modifyMeta _ _ _

theorem MemStrEq.stack {m m' : Mem} (h : MemStrEq sb m m') : m'.stack = m.stack := by
  rw [h.rest]; rfl

/-- The blocks a `tail` hide marks are the top frame's. -/
theorem tailAllocas_sub (k : Stack) (acts : List Act) :
    ∀ b ∈ k.tailAllocas acts, ∃ fr frs, k.frames = fr :: frs ∧ b ∈ fr.blks := by
  intro b hb
  unfold Stack.tailAllocas at hb
  split at hb
  · split at hb
    · cases hb
    · rename_i fr frs hk
      exact ⟨fr, frs, hk, (List.mem_filter.1 hb).1⟩
  · cases hb

/-- **A tail frame's hide** (`St.hideMem true`) keeps `MemStrEq` and `StrBound` when no frame owns
`sb` (`FramesStr`). -/
theorem MemStrEq.hideMem_true {s s' : St} (hs : ArgvStrEq sb s s') (hB : StrBound sb s'.mem)
    (hF : FramesStr sb s.mem) :
    MemStrEq sb (s.hideMem true) (s'.hideMem true) ∧ StrBound sb (s'.hideMem true) := by
  have hfr : s'.mem.frames = s.mem.frames := hs.mem.frames
  have hacts : s'.acts = s.acts := by rw [hs.rest]; rfl
  have h1 : MemStrEq sb (s.mem.setFrameHidden true) (s'.mem.setFrameHidden true) ∧
      StrBound sb (s'.mem.setFrameHidden true) := by
    unfold Mem.setFrameHidden
    rw [hfr]
    split
    · exact ⟨hs.mem, hB⟩
    · rename_i fr frs hm
      exact MemStrEq.foldl_modifyMeta (fun k => { k with hidden := true }) (fun _ => ⟨rfl, rfl⟩) fr.blks
        (hF fr (by rw [hm]; exact List.mem_cons_self)) hs.mem hB
  have hne : ∀ b ∈ (s.mem.setFrameHidden true).stack.tailAllocas s.acts, b ≠ sb := by
    intro b hb
    obtain ⟨fr, frs, hk, hb'⟩ := tailAllocas_sub _ _ b hb
    rw [stack_setFrameHidden] at hk
    have hk' : s.mem.frames = fr :: frs := hk
    exact hF fr (by rw [hk']; exact List.mem_cons_self) b hb'
  have hst : (s'.mem.setFrameHidden true).stack = (s.mem.setFrameHidden true).stack := by
    rw [stack_setFrameHidden, stack_setFrameHidden, hs.mem.stack]
  unfold St.hideMem
  simp only [ite_true]
  rw [hacts, hst]
  exact MemStrEq.foldl_modifyMeta (fun k => { k with noModRef := true }) (fun _ => ⟨rfl, rfl⟩) _ hne
    h1.1 h1.2

variable [Who]

/-- **`hideFrame fn ρ true`** of a function without `byval` parameter, at states whose memory's
frames own no `sb`. -/
theorem SS.hideFrame_true {P : St → Prop} (hP : ∀ s, P s → FramesStr sb s.mem) {fn : Func}
    (hbv : fn.paramAttrs.all (·.byval.isNone) = true) (ρ : Env) :
    SS sb o P Eq (hideFrame fn ρ true : M Unit) (hideFrame fn ρ true) := by
  intro s s' hPs hs hB
  obtain ⟨h1, h2⟩ := MemStrEq.hideMem_true hs hB (hP s hPs)
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [Equiv.Sim.L.run_hideFrame hbv] at h
    cases h
    exact ⟨_, _, Equiv.Sim.L.run_hideFrame hbv s', rfl, hs.setMem h1, h2⟩
  · rw [Equiv.Sim.L.run_hideFrame hbv] at h
    cases h

end HideKit

/-! ## `beginCall` runs alike and keeps the state -/

section BeginKit
variable {sb : BlockId} {o : Orc}

/-- **Runs alike from any precondition, and keeps the state.** -/
def SK {α : Type} (sb : BlockId) (o : Orc) (x : M α) : Prop :=
  (∀ P : St → Prop, SS sb o P Eq x x) ∧ KeepsSt x

theorem SK.of_memFree {α : Type} {x : M α} (h : MemFree x) : SK sb o x :=
  ⟨fun _ => SS.of_memFree h, h.keepsSt⟩

theorem SK.pure {α : Type} (a : α) : SK sb o (Pure.pure a : M α) :=
  SK.of_memFree (MemFree.pure a)

theorem SK.throw {α : Type} (e : Outcome) : SK sb o (MonadExcept.throw e : M α) :=
  SK.of_memFree (MemFree.throw e)

/-- Bind, with what the first computation returns (`Rets`). -/
theorem SK.bind_of {α β : Type} {Q : α → Prop} {x : M α} {f : α → M β} (hx : SK sb o x)
    (hr : Rets Q x) (hf : ∀ a, Q a → SK sb o (f a)) : SK sb o (x >>= f) := by
  refine ⟨fun P => ?_, fun o' s => ?_⟩
  · refine SS.bind_eq (Q := fun a _ => Q a) (hx.1 P) (fun s l a t _ h => hr _ s l a t h)
      fun a => ?_
    intro s s' hq hs hB
    exact (hf a hq).1 _ s s' rfl hs hB
  · obtain ⟨r, h1⟩ := hx.2 o' s
    cases r with
    | error e => exact ⟨.error e, run_bind_error h1⟩
    | ok a =>
      obtain ⟨r', g1⟩ := (hf a (hr o' s [] a s h1)).2 o' s
      exact ⟨r', by rw [run_bind_ok h1, g1]; rfl⟩

theorem SK.bind {α β : Type} {x : M α} {f : α → M β} (hx : SK sb o x)
    (hf : ∀ a, SK sb o (f a)) : SK sb o (x >>= f) :=
  SK.bind_of (Q := fun _ => True) hx (fun _ _ _ _ _ _ => trivial) fun a _ => hf a

variable [Who]

theorem sk_applyPoison (v : Val) : SK sb o (ValMd.applyPoison {} v : M Val) := by
  refine ⟨fun _ => SS.applyPoison_empty v, ?_⟩
  have h := keepsSt_checkAttrs_empty "" v
  rwa [checkAttrs_empty_eq] at h

/-- `checkArg` at `[{}, {}]` is `applyPoison {}` three times, then a plain value. -/
theorem sk_checkArg (what : String) (v : Val) : SK sb o (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [UBFreeOracleIndepABeginCall.checkAttrsAll_empty_pend]
  refine SK.bind (SK.bind (sk_applyPoison v) fun a => SK.bind (sk_applyPoison a) fun b =>
    sk_applyPoison b) fun w => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  exact SK.pure _

/-- The check pass of plain arguments without attributes against a callee side without
attributes. -/
theorem sk_checkCallArgs {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, x.attrs = {} ∧ OpdPlain x.val) →
      SK sb o (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact SK.pure _
  | i, ⟨t, a, at'⟩ :: as, h => by
    obtain ⟨hat, ha⟩ := h _ List.mem_cons_self
    simp only at ha hat; subst hat
    unfold checkCallArgs
    rw [hps i]
    exact SK.bind (SK.of_memFree (MemFree.opdEval ρ ha)) fun v =>
      SK.bind (sk_checkArg _ v) fun x =>
        SK.bind (sk_checkCallArgs hps (i + 1) as fun y hy => h y (List.mem_cons_of_mem _ hy))
          fun xs => SK.pure _

omit [Who] in
/-- The check pass of such arguments returns plain values. -/
theorem rets_checkCallArgs [Who] {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, x.attrs = {}) →
      Rets (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Rets.pure ⟨[], rfl⟩
  | i, ⟨t, a, at'⟩ :: as, h => by
    have hat : at' = {} := h _ List.mem_cons_self
    subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Rets.bind fun v => ?_
    refine Rets.bind_of (UBFreeOracleIndepABeginCall.rets_checkArg_plain _ v) fun x hx => ?_
    refine Rets.bind_of (rets_checkCallArgs hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, -⟩ := hx
    obtain ⟨ws, rfl⟩ := hxs
    exact Rets.pure ⟨w :: ws, rfl⟩

omit [Who] in
theorem memFree_raiseRefused_vals [Who] (pend : Option String) :
    ∀ vs : List Val, MemFree (raiseRefused pend (vs.map .val) : M Unit)
  | [] => by
    cases pend with
    | none => exact MemFree.pure _
    | some w => exact MemFree.throw _
  | _ :: vs => by simp only [List.map_cons, raiseRefused]; exact memFree_raiseRefused_vals pend vs

/-- `evalCallArgs` of plain arguments without attributes and without copies. -/
theorem sk_evalCallArgs (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, x.attrs = {} ∧ OpdPlain x.val) (pend : Option String) :
    SK sb o (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine SK.bind_of (sk_checkCallArgs hps 0 args h)
    (rets_checkCallArgs hps 0 args fun x hx => (h x hx).1) fun pre hpre => ?_
  obtain ⟨vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine SK.bind (SK.of_memFree (memFree_raiseRefused_vals pend vs)) fun _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact SK.pure _

/-- A refused call target: the arguments' check pass, then `unsupported`. -/
theorem sk_refusedTail {β : Type} {ρ : Env} {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    (args : List Arg) (h : ∀ x ∈ args, x.attrs = {} ∧ OpdPlain x.val) (why : String) :
    SK sb o (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β) := by
  refine SK.bind_of (sk_checkCallArgs hps 0 args h)
    (rets_checkCallArgs hps 0 args fun x hx => (h x hx).1) fun pre hpre => ?_
  obtain ⟨vs, rfl⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact SK.throw _

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain. -/
theorem sk_beginTail (cfg : SemCfg) {ρ : Env} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) {args : List Arg}
    (h : ∀ x ∈ args, x.attrs = {} ∧ OpdPlain x.val)
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    SK sb o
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
  | some why => exact sk_refusedTail hps args h why
  | none =>
    refine SK.bind (sk_evalCallArgs cfg hps args h pend) fun vs => ?_
    rw [hk, pure_bind]
    exact SK.pure _

omit [Who] in
theorem getD_nil_of {ps : List ParamAttrs} (h : ∀ x ∈ ps, x = {}) (i : Nat) : ps.getD i {} = {} := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : ps[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

/-- **`beginCall` at a defined or declared callee runs alike and keeps the state**: the callee's
attributes are plain (`hfun`, `hdecl`), the call site's and its arguments' too, and the arguments
are plain operands. -/
theorem sk_beginCall (cfg : SemCfg) (m : Module) (hdecl : DeclAttrsNilL m)
    (hfun : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false)
    (fn : Func) (ρ : Env) (c : Call) (hsa : c.attrs = {}) (hsr : c.retAttrs = {})
    (harg : ∀ a ∈ c.args, a.attrs = {} ∧ OpdPlain a.val)
    (hcal : (∃ f, c.callee = .defined f) ∨ ∃ d, c.callee = .external d) :
    SK sb o (beginCall cfg m fn ρ c : M (CallTarget ⊕ Val)) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only at hsa hsr harg hcal
  subst hsa hsr
  have hat : args.all (fun a => a.attrs == {}) = true := by
    simp only [List.all_eq_true, beq_iff_eq]; exact fun a ha => (harg a ha).1
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hch : ∀ callee', Call.copyCharge ⟨callee', fty, args, {}, {}, tk, md, cc⟩ cfg = 0 :=
    fun _ => UBFreeOracleIndepAStack.copyCharge_zero cfg fun a ha => (harg a ha).1
  rcases hcal with ⟨f, rfl⟩ | ⟨d, rfl⟩
  · simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.funcs[f]? with
    | none =>
      simp only [codeTy, Module.func?, hg, throwIllFormed, bind_assoc]
      exact SK.of_memFree (memFree_throw_bind _ _)
    | some g =>
      obtain ⟨hpa, hgr, hgv⟩ := hfun f g hg
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.func?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr, hgv, Bool.false_eq_true, ↓reduceIte]
        have hps' : ∀ i, (g.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          refine getD_nil_of fun x hx => ?_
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
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, Equiv.Sim.Call.siteAddrRefusal_nil 0 args hat, hch]
        exact sk_beginTail cfg hps' harg _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact sk_refusedTail (fun _ => rfl) args harg _
  · simp only [beginCall, Callee.resolve, pure_bind]
    cases hg : m.decls[d]? with
    | none =>
      simp only [codeTy, Module.decl?, hg, throwIllFormed, bind_assoc]
      exact SK.of_memFree (memFree_throw_bind _ _)
    | some dc =>
      obtain ⟨hpa, hgr⟩ := hdecl dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hg))
      simp only [codeTy, Code.paramAttrs, Code.retAttrs, Module.decl?, hg, pure_bind]
      split
      · simp only [pure_bind, hg, hgr]
        have hps0 : ∀ x ∈ dc.paramAttrs.map ParamAttrs.valueChecks, x = {} := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          rw [hpa a ha]; rfl
        have hps' := getD_nil_of hps0
        have hpsV : ∀ i, (if dc.ty.varargs = true then
            varargSources dc.ty.params.length (dc.paramAttrs.map ParamAttrs.valueChecks) args
            else dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
          split
          · refine getD_nil_of fun x hx => ?_
            simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at hx
            rcases hx with (hx | ⟨_, rfl⟩) | ⟨a, ha, rfl⟩
            · exact hps0 x (List.mem_map.mpr hx)
            · rfl
            · rw [(harg a (List.mem_of_mem_drop ha)).1]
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
        simp only [hrd, hmis, href, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.orElse_none, hch]
        have hva' : ∀ vs : List Val, (fun _ : List Val => vaNoteCall dc.ty (Code.decl d) args) vs =
            (pure () : M Unit) := fun _ => by
          unfold vaNoteCall; split <;> rfl
        exact sk_beginTail cfg hpsV harg _ _ _ _ hva'
      · simp only [pure_bind]
        exact sk_refusedTail (fun _ => rfl) args harg _

end BeginKit

/-! ## The arm -/

/-- **The `beginCall` arm**: a function frame at a `call` to a defined or declared callee. -/
theorem callArm_beginCall : CallArmStmt BeginCallG := by
  intro p m f fn hp hc _ _ _ _ l s1 _ x _ hA hG
  obtain ⟨x1, x2⟩ := x
  match x1, hG with
  | .exec (.fn fr) st, hG =>
    obtain ⟨fn', b, c, hf', hb, hi', hk⟩ := hG
    have hcal : (∃ f, c.callee = .defined f) ∨ ∃ d, c.callee = .external d := by
      simp only [strInstKind] at hk
      split at hk <;> simp_all
    obtain ⟨hsa, hsr, harg⟩ := callSite_F6 hp hc hf' hb hi'
    have hdecl := declAttrsNil_F6 hp hc
    have hfun : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
        (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false :=
      fun _ _ hg => modFacts_F6 hp hc hg
    have hbv : fn'.paramAttrs.all (·.byval.isNone) = true :=
      List.all_eq_true.mpr fun a ha => by rw [(modFacts_F6 hp hc hf').1 a ha]; rfl
    letI : Who := Who.main
    have hSK := sk_beginCall (sb := s1.mem.blocks.size) (o := Equiv.Whole.F6.oracleOf6 p m "todo") {} m hdecl hfun
      fn' fr.env c hsa hsr harg hcal
    show SS _ _ _ Eq (mstep (sem {} m) (.exec (.fn fr) st) : M _)
      (mstep (sem {} m) (.exec (.fn fr) st))
    rw [mstep_exec]
    refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
    show SS _ _ _ Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr)
    simp only [fnStep, Module.func?, hf', pure_bind, Func.block?, hb, hi']
    refine SS.bind_eq (Q := fun _ t => t = x2) (hSK.1 _)
      (fun s _ _ t h0 h => (hSK.2.post h).trans h0) fun r => ?_
    cases r with
    | inr v => exact SS.pure rfl
    | inl tgt =>
      have hra : MemFree (tgt.retAttrs m : M ParamAttrs) := by
        unfold CallTarget.retAttrs Code.retAttrs
        split
        · exact (memFree_func? _ _).bind fun _ => MemFree.pure _
        · exact (memFree_decl? _ _).bind fun _ => MemFree.pure _
        · exact MemFree.pure _
      simp only
      split
      · exact SS.bind' (SS.hideFrame_true (fun _ h => h ▸ hA.frames) hbv _) fun _ _ _ =>
          SS.bindS' (SS.of_memFree hra) fun _ => SS.pure rfl
      · exact SS.bindS' (SS.of_memFree hra) fun _ => SS.pure rfl
  | .exec (.env _) _, hG => exact hG.elim
  | .call _ _, hG => exact hG.elim
  | .ret _ _, hG => exact hG.elim

/-- **`StepStrOn .call` up to the suspended frames' shape**: the three arms are `callArm_beginCall`,
`callArm_envAct` (`ArgvStrStepCallEnv`) and `callArm_fnResume_of` (`ArgvStrStepCallResume`). The
premise `CallResumeShapeStmt` is discharged at the argc-drop assembly by
`ArgvStrAvoidResumeShape.callResumeShape_of_shape strShape_reach`. -/
theorem callStrOf_of_resumeShape (hRS : CallResumeShapeStmt) : CallStrOfStmt :=
  callStrOf_of_arms ⟨callArm_beginCall, callArm_envAct, callArm_fnResume_of hRS⟩

end Equiv.Whole.ArgvStrEq

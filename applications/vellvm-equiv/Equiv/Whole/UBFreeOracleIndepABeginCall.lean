import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepBM4
import Equiv.Whole.UBFreeOracleIndepBCtl
import Equiv.Corr.FragmentF4Examples

/-!
# `BeginCallOwnCase`

It proves
`UBFreeOracleIndepAFnStep.BeginCallOwnCase`, the named hypothesis of `fnStep_case_of` at a call of
a definition or a declaration, from `UBFreeOracleIndepAAux.auxReach_stmt`, which `fnStep_case_of`
already takes:

* `beginCallOwnCase_of (hAux : auxReach_stmt) : BeginCallOwnCase`;
* `fnStep_case_of_ret (hAux : auxReach_stmt) (hR : RetOwnCase) : FnStepCase`, so `FnStepCase`
  hangs on `RetOwnCase` only.

The route is the one of `UBFreeOracleIndepBCtl.beginCall_at` (share K of (B)), with `.ops`'s
`Keeps` in place of `SelfAA`:

* `keeps_beginCall_callee`: at an F4 call (`callL4`) whose callee is not an intrinsic, from
  registers owned at depth `d` and `vOwned_of_opsBlk`'s condition on the null and global blocks,
  `beginCall` keeps the address table and the memory (`Keeps`), and a value it returns is a call
  target whose arguments are owned at depth `d`. A defined callee's attributes are plain (`funcL4`:
  `attrs_of`, `varargs_of`), a declaration's too (`DeclAttrsNilL`, from `Setting` by
  `declAttrsNilL_of_setting`), and the call site's (`callL4`), so the ABI checks pass, the copy
  charge is `0`, and every pending refusal is `unsupported` (no value).
* The arguments: `keeps_checkCallArgs_owned` (each by `.ops`'s `keeps_opdEval_vOwned`, then
  `checkArg` at `[{}, {}]`, which is `applyPoison {}` three times: `BlkSub`, so ownership is kept)
  and `keeps_evalCallArgs_owned`.

Why `auxReach_stmt`: an F4 argument may be a global's address (`constL4`: `.global _ 0`), whose
block is owned at every depth only by `GlobOk` (`hG_of_globOk`), which `auxReach_stmt` gives at
every reached configuration.
-/

namespace Equiv.Whole.UBFreeOracleIndepABeginCall
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep
open Equiv.Whole.UBFreeOracleIndepAReachInit (BlkSub blkSub_refl)
open Equiv.Whole.UBFreeOracleIndepAReachResume (blkSub_trans rets_applyPoison)
open Equiv.Whole.UBFreeOracleIndepB (DeclAttrsNilL declAttrsNilL_of_setting)

set_option autoImplicit false

section
variable [Who] {a : Addrs} {mm : Mem}

omit [Who] in
/-- `Keeps` and `Rets` together. -/
theorem keeps_and_rets {α : Type} {P Q : α → Prop} {x : M α} (hk : Keeps a mm P x) (hr : Rets Q x) :
    Keeps a mm (fun v => P v ∧ Q v) x := fun o s l r s₁ h1 h2 hx =>
  let ⟨e1, e2, e3⟩ := hk o s l r s₁ h1 h2 hx
  ⟨e1, e2, fun v hv => ⟨e3 v hv, by subst hv; exact hr o s l v s₁ hx⟩⟩

/-- `checkAttrsAll` at `[{}, {}]`, `{}` and `pend := true` (`checkArg`'s) is `applyPoison {}` three
times (`UBFreeOracleIndepB.R.checkAttrsAll_empty` at `pend := false`). -/
theorem checkAttrsAll_empty_pend (what : String) (v : Val) :
    (checkAttrsAll what [{}, {}] {} v true : M Val) =
      (do let a ← ValMd.applyPoison {} v; let b ← ValMd.applyPoison {} a; ValMd.applyPoison {} b) := by
  unfold checkAttrsAll
  simp [show ParamAttrs.unchecked {} = none from rfl, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]

/-- `checkArg` at `[{}, {}]` returns a plain value, `BlkSub` of its argument. -/
theorem rets_checkArg_plain (what : String) (v : Val) :
    Rets (fun x => ∃ w, x = ArgPre.val w ∧ BlkSub v w) (checkArg what [{}, {}] v : M ArgPre) := by
  unfold checkArg
  rw [checkAttrsAll_empty_pend]
  refine Rets.bind_of (Q := BlkSub v) (Rets.bind_of (rets_applyPoison v) fun v1 h1 =>
    Rets.bind_of (rets_applyPoison v1) fun v2 h2 => fun o s l c s' h =>
      blkSub_trans h1 (blkSub_trans h2 (rets_applyPoison v2 o s l c s' h))) fun w hw => ?_
  unfold checkAbi
  have h0 : ([{}, {}] : List ParamAttrs).any (·.abiAction) = false := rfl
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  rw [argPre_eq_val (by decide)]
  exact Rets.pure ⟨w, rfl, hw⟩

/-- `checkArg` at a call site without attributes keeps an owned value owned. -/
theorem keeps_checkArg_owned (what : String) {d : Nat} {v : Val} (hv : VOwned mm d v) :
    Keeps a mm (fun x => ∃ w, x = ArgPre.val w ∧ VOwned mm d w) (checkArg what [{}, {}] v : M ArgPre) :=
  Keeps.mono (keeps_and_rets (keeps_checkArg_plain what v) (rets_checkArg_plain what v))
    fun _ ⟨_, w, hw, hs⟩ => ⟨w, hw, hs mm d hv⟩

variable {ρ : Env} {d : Nat}
  (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
  (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
    BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d)
include hρ hG

/-- The check pass of an F4 call's arguments (`opdL4`, no attributes) against a callee side
without attributes: plain values, owned at depth `d`. -/
theorem keeps_checkCallArgs_owned {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), (∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) →
      Keeps a mm (fun pre => ∃ vs : List Val, pre = vs.map ArgPre.val ∧ ∀ v ∈ vs, VOwned mm d v)
        (checkCallArgs ρ ps i args : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact Keeps.pure' ⟨[], rfl, by simp⟩
  | i, ⟨t, o, at'⟩ :: as, h => by
    obtain ⟨ho, hat⟩ := h _ List.mem_cons_self
    simp only at ho hat; subst hat
    unfold checkCallArgs
    rw [hps i]
    refine Keeps.bind' (keeps_opdEval_vOwned hρ hG o ho) fun v hv => ?_
    refine Keeps.bind' (keeps_checkArg_owned _ hv) fun x hx => ?_
    refine Keeps.bind' (keeps_checkCallArgs_owned hps (i + 1) as fun y hy =>
      h y (List.mem_cons_of_mem _ hy)) fun xs hxs => ?_
    obtain ⟨w, rfl, hw⟩ := hx
    obtain ⟨ws, rfl, hws⟩ := hxs
    exact Keeps.pure' ⟨w :: ws, rfl, fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hw
      · exact hws u hu⟩

/-- `evalCallArgs` of an F4 call without copies (`copyCharge = 0`), at any pending refusal: the
arguments' values, owned at depth `d`. -/
theorem keeps_evalCallArgs_owned (cfg : SemCfg) {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) (pend : Option String) :
    Keeps a mm (fun vs => ∀ v ∈ vs, VOwned mm d v) (evalCallArgs cfg 0 ρ ps 0 args pend : M (List Val)) := by
  unfold evalCallArgs
  refine Keeps.bind' (keeps_checkCallArgs_owned hρ hG hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, hvs⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  refine Keeps.bind' (Keeps.ofFixes (Equiv.Ops.AddrsKeep.akeeps_raiseRefused _ _)
    (mkeeps_raiseRefused _ _)) fun _ _ => ?_
  rw [chargeCopies_zero, pure_bind, Equiv.Sim.L.makeCopies_vals]
  exact Keeps.pure' hvs

/-- A refused call target: the arguments' check pass, then `unsupported` (no value). -/
theorem keeps_refusedTail {β : Type} {P : β → Prop} {ps : List ParamAttrs}
    (hps : ∀ i, ps.getD i {} = {}) (args : List Arg)
    (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {}) (why : String) :
    Keeps a mm P (do
      let pre ← checkCallArgs ρ ps 0 args
      checkStoreBacks pre
      unsupported why : M β) := by
  refine Keeps.bind' (keeps_checkCallArgs_owned hρ hG hps 0 args h) fun pre hpre => ?_
  obtain ⟨vs, rfl, _⟩ := hpre
  rw [Equiv.Sim.L.checkStoreBacks_vals, pure_bind]
  exact Keeps.throw' _

/-- The end of `beginCall`'s callee arm, once the callee's attributes are plain: the target
refusal, or the arguments' evaluation, which give a call target with owned arguments. -/
theorem keeps_beginTail (cfg : SemCfg) {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {})
    {args : List Arg} (h : ∀ x ∈ args, Equiv.Corr.opdL4 x.val = true ∧ x.attrs = {})
    (tr : Option String) (code : Code) (pend : Option String)
    (k : List Val → M Unit) (hk : ∀ vs, k vs = pure ()) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ ∀ v ∈ tgt.args, VOwned mm d v)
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
  | some why => exact keeps_refusedTail hρ hG hps args h why
  | none =>
    refine Keeps.bind' (keeps_evalCallArgs_owned hρ hG cfg hps args h pend) fun vs hvs => ?_
    rw [hk, pure_bind]
    exact Keeps.pure' ⟨_, rfl, hvs⟩

/-- **`beginCall` at a defined or declared callee keeps the memory and owns its arguments**: at an
F4 call (`callL4`) whose callee is not an intrinsic, in an F4 module (`InF4L`) whose declarations
have no attributes (`DeclAttrsNilL`), from registers owned at depth `d` and under
`vOwned_of_opsBlk`'s condition on the null and global blocks, `beginCall` keeps the address table
and the memory, and returns a call target whose arguments are owned at depth `d`. -/
theorem keeps_beginCall_callee (cfg : SemCfg) (m : Module) (hm : Equiv.Corr.InF4L m)
    (hdecl : DeclAttrsNilL m) (fn : Func) (c : Call) (ha : Bool)
    (hc : Equiv.Corr.callL4 ha c = true) (hci : ∀ i, c.callee ≠ .intrinsic i) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ ∀ v ∈ tgt.args, VOwned mm d v)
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
        exact keeps_beginTail hρ hG cfg hps' hargs' _ _ _ _ fun _ => by
          simp only [vaNoteCall, hgv, Bool.false_eq_true, ↓reduceIte]
      · simp only [pure_bind]
        exact keeps_refusedTail hρ hG (fun _ => rfl) args hargs' _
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
        exact keeps_beginTail hρ hG cfg hpsV hargs' _ _ _ _ hva'
      · simp only [pure_bind]
        exact keeps_refusedTail hρ hG (fun _ => rfl) args hargs' _

end

/-- **`BeginCallOwnCase` from `auxReach_stmt`**: `auxReach_stmt` gives `GlobOk` at the reached
configuration, hence `.ops`'s `hG` (`hG_of_globOk`); `InvOwn4` gives the registers' ownership
(`env_owned`); `Setting` gives `InF4L` and `DeclAttrsNilL`. Then `keeps_beginCall_callee`: the
memory is kept equal, so `MemKeeps` is reflexivity. -/
theorem beginCallOwnCase_of (hAux : UBFreeOracleIndepAAux.auxReach_stmt) : BeginCallOwnCase := by
  intro m f args o hC fr st s hx hI fn c _ hc hci l r s' hrun
  letI : Who := Who.main
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  have hde : DeclAttrsNilL m := by
    obtain ⟨p, file, hs, -, -⟩ := hC
    exact declAttrsNilL_of_setting hs
  have hG := UBFreeOracleIndepAAux.hG_of_globOk (hAux m f args o hC _ hx).2
    (fnCount (.fn fr :: st))
  have hρ := env_owned hI
  obtain ⟨-, hmm, hP⟩ := keeps_beginCall_callee hρ hG {} m hm hde fn c _ hc hci o s l (.ok r) s'
    rfl rfl hrun
  obtain ⟨tgt, rfl, hown⟩ := hP r rfl
  exact ⟨tgt, rfl, by rw [hmm]; exact memKeeps_refl _, hown⟩

/-- **`FnStepCase` from `auxReach_stmt` and `RetOwnCase` alone**: `fnStep_case_of` with its
`BeginCallOwnCase` premise discharged by `beginCallOwnCase_of`. -/
theorem fnStep_case_of_ret (hAux : UBFreeOracleIndepAAux.auxReach_stmt) (hR : RetOwnCase) :
    FnStepCase :=
  fnStep_case_of hAux (beginCallOwnCase_of hAux) hR

/-! ## Rule 6 -/

/-- `call i32 @f(i32 41)`, the shape of `@main`'s call in `FragmentF4Examples.nofreeL` (`@f` is
definition `0`). -/
def callFEx : Call :=
  { callee := .defined 0, fty := { params := [.int 32], ret := .int 32 },
    args := [⟨.int 32, .const (.int 32 41), {}⟩] }

theorem callL4_callFEx : Equiv.Corr.callL4 false callFEx = true := by decide

theorem declAttrsNilL_nofreeL : DeclAttrsNilL Equiv.Corr.FragmentF4Examples.nofreeL := by
  intro d hd
  have h0 : Equiv.Corr.FragmentF4Examples.nofreeL.decls.toList = [] := by decide +kernel
  rw [h0] at hd; cases hd

/-- Instance: `keeps_beginCall_callee` at `callFEx` in the F4 module `nofreeL` (`inF4L_nofree`),
with empty registers; every premise but `hG` (a fact of the reached state, from `GlobOk`) is closed. -/
example [Who] (a : Addrs) (mm : Mem) (d : Nat) (fn : Func)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d) :
    Keeps a mm (fun r : CallTarget ⊕ Val => ∃ tgt, r = .inl tgt ∧ ∀ v ∈ tgt.args, VOwned mm d v)
      (beginCall {} Equiv.Corr.FragmentF4Examples.nofreeL fn #[] callFEx : M (CallTarget ⊕ Val)) :=
  keeps_beginCall_callee (ρ := #[]) (fun _ _ h => by simp at h) hG {} Equiv.Corr.FragmentF4Examples.nofreeL
    Equiv.Corr.FragmentF4Examples.inF4L_nofree declAttrsNilL_nofreeL fn callFEx false callL4_callFEx
    (fun _ h => by cases h)

/-- Mutation: the same call with a `noundef` argument is outside `callL4`, so `hc` fails (the
argument check could then raise UB and the plain-attribute route does not apply). -/
example : Equiv.Corr.callL4 false
    { callFEx with args := [⟨.int 32, .const (.int 32 41), { noundef := true }⟩] } = false := by
  decide

/-- Mutation: an intrinsic callee is excluded by `hci` (it is `.mem`'s `copyRun_beginCall_intr`). -/
example : ¬ ∀ i, (UBFreeOracleIndepAMem.memsetCallEx).callee ≠ .intrinsic i :=
  fun h => h _ rfl

end Equiv.Whole.UBFreeOracleIndepABeginCall

import Equiv.Sim.Call
import Equiv.Corr.Examples

/-! # corpus instances and mutations of `Equiv.Sim.Call`

Non-vacuity of `call_sim` (rule 6) on the call `%r = call i32 @f(i32 1000)` of `recurse.ll`'s
`@main` (Vellvm's OCaml-parser dump and LLVM2Lean's elaborated module, as `Equiv.Corr.Examples`).
Every hypothesis (`InstRel`, `callOkD`, `Inst.wf`, the module's attributes) is discharged by the
kernel (`decide +kernel`), and the conclusions are used:

* `call_sim_recurse`: the callee is LLVM2Lean's function `0` (`@f`), the argument is
  `i32 1000` on both sides (Vellvm's `atomVal`, LLVM2Lean's `ws`, related by `ValRel`), and
  LLVM2Lean's block step of the call is the run of `@f` on `[1000]` followed by `kL`, which on
  the return `i32 0` is the rest of the block (`blockStep_call_F1`'s clause).
* `call_sim_recurse_tail`: the same call marked `tail` on both sides (`InstRel` relates
  Vellvm's `tail` annotation to LLVM2Lean's `tail`): the callee runs from the hidden state and the
  block resumes from the revealed state (`blockStep_call_F1_tail`'s clause).
* `call_sim_recurse_inner` (**recursion**): the call `%r = call i32 @f(i32 %m)` inside `@f`
  itself, at `%m = 999` in agreeing environments (`hEr`): the argument comes from the local
  environment on both sides, and LLVM2Lean's block step runs `@f` again on `[999]`.
* **Mutations** (the hypotheses reject them): a `musttail` call and a call with an argument
  attribute (`noundef`) are not `callOkD`, so `call_sim` does not apply (they are outside F1); a
  `tail` call on Vellvm's side against LLVM2Lean's untagged call, and a call of `@main` on
  LLVM2Lean's side against Vellvm's `@f`, are not `InstRel`.
* **`hnd`** (`instRel_declCallee`, `not_hnd_declCallee`): in `recurse.ll`'s module with an extra
  declaration `f`, LLVM2Lean's call of the declaration is `InstRel` to Vellvm's `@f` (`CalleeRel.external`),
  but its callee is not `.defined g`; `m.decls.size = 0` fails, so `call_sim` does not apply.
-/

open ITree Vellvm.Numeric Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean.IR (Module Func FnId Inst Who SemCfg St Label Val Env Ctx)
open Equiv.Bridge (TyRel ValRel)
open FVM (Orc blockStep)
open Equiv.Corr.Examples

set_option autoImplicit false

namespace Equiv.Sim.Call.Examples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `recurse.ll`'s `@main`: `%r = call i32 @f(i32 1000)` -/

def mBlk : Equiv.Corr.VBlock := ((recurseV.m_definitions.getD 1 default).df_instrs.blks.getD 0 default)
def mCall := mBlk.blk_code.getD 0 default
def mInst : Inst := recurseM.funcs[1]!.blocks[0]!.insts[0]!
def defsR : List function_id := recurseV.m_definitions.map (fun d => d.df_prototype.dc_name)

theorem hI : Equiv.Corr.InstRel recurseM [] mCall.1.1 mCall.1.2 mCall.2 mInst :=
  Equiv.Corr.inst?_sound (by decide +kernel)
theorem hF : Equiv.Corr.callOkD defsR mCall.1.1 mCall.1.2 = true := by decide +kernel
theorem hw : LLVM2Lean.IR.Inst.wf recurseM #[] mInst = .ok () := by decide +kernel
theorem hMb : recurseM.funcs.all (fun fn => fn.paramAttrs.all (· == {}) && fn.retAttrs == {}) = true := by
  decide +kernel

theorem hM : ∀ (g : FnId) (fn : Func), recurseM.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn h
  have := Array.all_eq_true.mp hMb g (Array.getElem?_eq_some_iff.mp h).1
  rw [(Array.getElem?_eq_some_iff.mp h).2] at this
  simpa using this

/-- **`call_sim` on `recurse.ll`'s call of `@f`**: LLVM2Lean's block step is the run of `@f`
(function `0`) on `i32 1000`, then `kL`; on the return `i32 0`, `kL` is the rest of the block. -/
theorem call_sim_recurse [Who] (cfg : SemCfg) (caller : Func) (lb : Label)
    (k : Val → LLVM2Lean.IR.BMl LLVM2Lean.IR.Ret) (o : Orc) (s₀ : St) :
    ∃ kL, (blockStep (LLVM2Lean.IR.stepI cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb
        #[] k mInst)).run o s₀ =
        thenK ((LLVM2Lean.IR.Module.call cfg recurseM
          ⟨.fn 0, [.int 32 (.val 1000#32)], [.int 32], {}⟩).run o s₀) kL ∧
      kL (.ret (.int 32 (.val 0#32))) = fun s₂ => (blockStep (k (.int 32 (.val 0#32)))).run o s₂ := by
  obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, hdvs, -, hwl, -, -, -, -, hrel, -, -, hL, -⟩ :=
    call_sim (ι := Equiv.Bridge.PtrMap.empty) (l := Maps.empty) (Equiv.Sim.Instr.EnvRel.nil _ _) hI hF hw hM (by decide +kernel)
  have h0 : g = 0 := by
    have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
    cases this; rfl
  subst h0
  have hd : dvs = [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1000))] :=
    (Option.some.inj (hdvs.symm.trans (by rfl))).symm ▸ rfl
  subst hd
  have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
  match ws, hl1 with
  | [w], _ =>
  have hv := (hrel 0 _ _ _ w rfl rfl rfl rfl).2
  have hw' : w = .int 32 (.val 1000#32) := by
    cases hv with
    | int _ x => rfl
  subst hw'
  obtain ⟨kL, h1, h2⟩ := hL (by decide +kernel) cfg (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb k o s₀
  exact ⟨kL, h1.trans (by rfl),
    funext fun s₂ => h2 _ _ s₂ (Equiv.Bridge.ValRel.int 32 (Vellvm.Numeric.Integers.repr 32 0))⟩

/-! ## The same call, `tail` -/

def withAnns (anns : List (annotation dtyp)) : instr dtyp → instr dtyp
  | .INSTR_Call f args _ obs => .INSTR_Call f args anns obs
  | i => i

def withTail : Inst → Inst
  | .call c => .call { c with tail := .tail }
  | i => i

def tCall : instr dtyp := withAnns [ANN_tail Tail] mCall.1.2
def tInst : Inst := withTail mInst

theorem hIt : Equiv.Corr.InstRel recurseM [] mCall.1.1 tCall mCall.2 tInst :=
  Equiv.Corr.inst?_sound (by decide +kernel)
theorem hFt : Equiv.Corr.callOkD defsR mCall.1.1 tCall = true := by decide +kernel
theorem hwt : LLVM2Lean.IR.Inst.wf recurseM #[] tInst = .ok () := by decide +kernel

/-- **`call_sim` on the `tail` call**: the callee runs from the hidden state, the block resumes
from the revealed one. -/
theorem call_sim_recurse_tail [Who] (cfg : SemCfg) (caller : Func) (lb : Label)
    (k : Val → LLVM2Lean.IR.BMl LLVM2Lean.IR.Ret) (o : Orc) (s₀ : St)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) :
    ∃ kL, (blockStep (LLVM2Lean.IR.stepI cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb
        #[] k tInst)).run o s₀ =
        thenK ((LLVM2Lean.IR.Module.call cfg recurseM
          ⟨.fn 0, [.int 32 (.val 1000#32)], [.int 32], {}⟩).run o (s₀.setMem (s₀.hideMem true))) kL ∧
      kL (.ret (.int 32 (.val 0#32))) =
        fun s₂ => (blockStep (k (.int 32 (.val 0#32)))).run o (s₂.setMem (s₂.hideMem false)) := by
  obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, hdvs, -, hwl, -, -, -, -, hrel, -, -, -, hL⟩ :=
    call_sim (ι := Equiv.Bridge.PtrMap.empty) (l := Maps.empty) (Equiv.Sim.Instr.EnvRel.nil _ _) hIt hFt hwt hM (by decide +kernel)
  have h0 : g = 0 := by
    have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
    cases this; rfl
  subst h0
  have hd : dvs = [.DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1000))] :=
    (Option.some.inj (hdvs.symm.trans (by rfl))).symm ▸ rfl
  subst hd
  have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
  match ws, hl1 with
  | [w], _ =>
  have hv := (hrel 0 _ _ _ w rfl rfl rfl rfl).2
  have hw' : w = .int 32 (.val 1000#32) := by
    cases hv with
    | int _ x => rfl
  subst hw'
  obtain ⟨kL, h1, h2⟩ := hL (by decide +kernel) cfg (LLVM2Lean.IR.Module.call cfg recurseM) 1 caller lb k o s₀ hcb
  exact ⟨kL, h1.trans (by rfl),
    funext fun s₂ => h2 _ _ s₂ (Equiv.Bridge.ValRel.int 32 (Vellvm.Numeric.Integers.repr 32 0))⟩

/-! ## The recursive call inside `@f`: `%r = call i32 @f(i32 %m)` -/

def fBlk : Equiv.Corr.VBlock := ((recurseV.m_definitions.getD 0 default).df_instrs.blks.getD 2 default)
def fCall := fBlk.blk_code.getD 1 default
def fInst : Inst := recurseM.funcs[0]!.blocks[1]!.insts[1]!
def xn : raw_id := .Name (string.ofString "n")
def xc : raw_id := .Name (string.ofString "c")
def xm : raw_id := .Name (string.ofString "m")
def scF : Equiv.Corr.Scope := [some xn, some xc, some xm]
def ΓF : Ctx := #[.int 32, .int 1, .int 32]
def lF : local_env :=
  Maps.add xm (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 999)))
    (Maps.add xc (DVALUE_Base (DVALUE_I 1 (Integers.repr 1 0)))
      (Maps.add xn (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1000))) Maps.empty))
def ρF : Env := #[.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 1000))),
  .int 1 (.val (Equiv.Bridge.Int.toBV 1 (Integers.repr 1 0))),
  .int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 999)))]
theorem hIr : Equiv.Corr.InstRel recurseM scF fCall.1.1 fCall.1.2 fCall.2 fInst :=
  Equiv.Corr.inst?_sound (by decide +kernel)
theorem hFr : Equiv.Corr.callOkD defsR fCall.1.1 fCall.1.2 = true := by decide +kernel
theorem hwr : LLVM2Lean.IR.Inst.wf recurseM ΓF fInst = .ok () := by decide +kernel
theorem hxmn : xm ≠ xn := by decide +kernel
theorem hxmc : xm ≠ xc := by decide +kernel
theorem hxcn : xc ≠ xn := by decide +kernel
theorem hEr : Equiv.Sim.Instr.EnvRel Equiv.Bridge.PtrMap.empty scF ΓF lF ρF := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [scF, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.int 32, ValRel.int 32 _⟩
    rw [lF, Equiv.Sim.RMLaw.lookup_add_ne _ _ hxmn, Equiv.Sim.RMLaw.lookup_add_ne _ _ hxcn,
      Equiv.Sim.RMLaw.lookup_add_eq]
  | 1, hx =>
    simp only [scF, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.int 1, ValRel.int 1 _⟩
    rw [lF, Equiv.Sim.RMLaw.lookup_add_ne _ _ hxmc, Equiv.Sim.RMLaw.lookup_add_eq]
  | 2, hx =>
    simp only [scF, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.int 32, ValRel.int 32 _⟩
    rw [lF, Equiv.Sim.RMLaw.lookup_add_eq]
  | n+3, hx => simp [scF] at hx
/-- **`call_sim` on the recursive call** `%r = call i32 @f(i32 %m)` inside `@f` (block `s`), at
`%n = 1000`, `%c = false`, `%m = 999`: the caller is `@f` itself (function `0`), so this is a call at
depth 2 of `@f`, and its argument is read from the local environment (`EnvRel`). -/
theorem call_sim_recurse_inner [Who] (cfg : SemCfg) (caller : Func) (lb : Label)
    (k : Val → LLVM2Lean.IR.BMl LLVM2Lean.IR.Ret) (o : Orc) (s₀ : St) :
    ∃ kL, (blockStep (LLVM2Lean.IR.stepI cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 0 caller lb
        ρF k fInst)).run o s₀ =
        thenK ((LLVM2Lean.IR.Module.call cfg recurseM
          ⟨.fn 0, [.int 32 (.val 999#32)], [.int 32], {}⟩).run o s₀) kL ∧
      kL (.ret (.int 32 (.val 999#32))) = fun s₂ => (blockStep (k (.int 32 (.val 999#32)))).run o s₂ := by
  obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, hdvs, -, hwl, -, -, -, -, hrel, -, -, hL, -⟩ :=
    call_sim hEr hIr hFr hwr hM (by decide +kernel)
  have h0 : g = 0 := by
    have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
    cases this; rfl
  subst h0
  have hd : dvs = [DVALUE_Base (DVALUE_I 32 (Integers.repr 32 999))] := by
    have hm : Maps.lookup xm lF = some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 999))) := by
      rw [lF, Equiv.Sim.RMLaw.lookup_add_eq]
    have : some dvs = some [DVALUE_Base (DVALUE_I 32 (Integers.repr 32 999))] := by
      rw [← hdvs]
      show List.mapM _ [_] = _
      simp only [List.mapM_cons, List.mapM_nil]
      have hm' : Equiv.Sim.VInstr.atomVal lF (some (DTYPE_Base (DTYPE_I 32))) (EXP_Ident (ID_Local xm)) =
          some (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 999))) := hm
      rw [show (Name (string.String (Ascii true false true true false true true false) EmptyString)) = xm by decide +kernel,
        hm']
      rfl
    exact Option.some.inj this
  subst hd
  have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
  match ws, hl1 with
  | [w], _ =>
  have hv := (hrel 0 _ _ _ w rfl rfl rfl rfl).2
  have hw' : w = .int 32 (.val 999#32) := by
    cases hv with
    | int _ x => rfl
  subst hw'
  obtain ⟨kL, h1, h2⟩ := hL (by decide +kernel) cfg (LLVM2Lean.IR.Module.call cfg recurseM) 0 caller lb k o s₀
  exact ⟨kL, h1.trans (by rfl),
    funext fun s₂ => h2 _ _ s₂ (Equiv.Bridge.ValRel.int 32 (Integers.repr 32 999))⟩
/-! ## Mutations -/

def withArgAttr : instr dtyp → instr dtyp
  | .INSTR_Call f args anns obs => .INSTR_Call f (args.map fun (a, _) => (a, [PARAMATTR_Noundef])) anns obs
  | i => i

def withCallee (g : FnId) : Inst → Inst
  | .call c => .call { c with callee := .defined g }
  | i => i

/-- **Rejected:** a `musttail` call is outside F1 (`callOkD`). -/
theorem not_callOk_musttail :
    Equiv.Corr.callOkD defsR mCall.1.1 (withAnns [ANN_tail Musttail] mCall.1.2) = false := by
  decide +kernel

/-- **Rejected:** a call with an argument attribute is outside F1 (`callOkD`). -/
theorem not_callOk_argAttr : Equiv.Corr.callOkD defsR mCall.1.1 (withArgAttr mCall.1.2) = false := by
  decide +kernel

/-- **Rejected:** Vellvm's `tail` call against LLVM2Lean's untagged call is not `InstRel`. -/
theorem not_instRel_tail : ¬ Equiv.Corr.InstRel recurseM [] mCall.1.1 tCall mCall.2 mInst := fun h => by
  have := Equiv.Corr.inst?_complete h
  revert this; decide +kernel

/-- **Rejected:** LLVM2Lean calling `@main` (function `1`) against Vellvm's `@f` is not `InstRel`. -/
theorem not_instRel_callee :
    ¬ Equiv.Corr.InstRel recurseM [] mCall.1.1 mCall.1.2 mCall.2 (withCallee 1 mInst) := fun h => by
  have := Equiv.Corr.inst?_complete h
  revert this; decide +kernel

/-! ### `hnd`: a declaration named like the callee

`CalleeRel` relates Vellvm's `@f` either to a definition or (F4) to a declaration named `f`. In a
module that also declares `f`, LLVM2Lean's call of the declaration is `InstRel` to Vellvm's call of
`@f`, but its callee is not `.defined g`: `call_site_sim`/`call_sim`'s conclusion would fail, and
their hypothesis `hnd : m.decls.size = 0` is what excludes the case (F4 lifts it with an
external-callee case). -/

/-- `recurse.ll`'s module with an extra declaration of `f` (its type copied from the definition). -/
def recurseMd : Module :=
  { recurseM with decls := #[{ name := "f", ty := (recurseM.funcs[0]!).ty }] }

def withExtCallee : Inst → Inst
  | .call c => .call { c with callee := .external 0 }
  | i => i

/-- **Mutation, `hnd`**: the call of the declaration `f` is `InstRel` to Vellvm's call of `@f`… -/
theorem instRel_declCallee :
    Equiv.Corr.InstRel recurseMd [] mCall.1.1 mCall.1.2 mCall.2 (withExtCallee mInst) :=
  Equiv.Corr.inst?_sound (by decide +kernel)

def calleeOf : Inst → Option LLVM2Lean.IR.Callee
  | .call c => some c.callee
  | _ => none

/-- … its callee is the declaration, not a definition, so the conclusion `c.callee = .defined g`
of `call_site_sim`/`call_sim` is false here, and `hnd` fails. -/
theorem not_hnd_declCallee :
    calleeOf (withExtCallee mInst) = some (.external 0) ∧ ¬ recurseMd.decls.size = 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Equiv.Sim.Call.Examples

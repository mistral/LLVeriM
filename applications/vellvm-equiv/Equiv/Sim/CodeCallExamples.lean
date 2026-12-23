import Equiv.Sim.CodeCall
import Equiv.Sim.CallExamples
import Equiv.Sim.InstrExamples

/-! # A corpus instance and a mutation of `Equiv.Sim.CodeCall`

Non-vacuity of `code_call_sim` (rule 6) on `recurse.ll`'s `@f`, block `s`:

```
s:  %m = sub i32 %n, 1
    %r = call i32 @f(i32 %m)
    %r1 = add i32 %r, 1
    ret i32 %r1
```

at `%n = 1000`, `%c = false` (Vellvm's OCaml-parser dump and LLVM2Lean's elaborated module, as
`Equiv.Corr.Examples`).

* `code_call_recurse`: `code_call_sim` splits the block at the call; its undefined-behaviour
  disjunct is refuted (Vellvm's `codeLocals` of the prefix is defined), so LLVM2Lean's run of the
  whole block equals its run from the call in an environment `ρ'` holding `%m = 999` at level 2.
  Chained with `call_sim` (at the scope and context that `code_call_sim` returns), that run is the
  run of `@f` (function `0`) on `i32 999`, then `kL`, which on the return `i32 999` is the rest of
  the block (`%r1 = add`, `ret`).
* **Mutation** `not_prefix_ok_call`: a prefix that contains the call itself is not call-free
  (`instrOkD false none` is false), so `code_call_sim`'s hypothesis `hF` rejects the split at the
  second call site; `code_first_call` picks the first one.
-/

open ITree Vellvm.Numeric Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open LLVM2Lean.IR (Module Func FnId Inst Who SemCfg St Label Val Env Ctx CallTarget M Ret instsB)
open Equiv.Bridge (TyRel ValRel)
open FVM (Orc blockStep)
open Equiv.Corr.Examples Equiv.Sim.Call.Examples

set_option autoImplicit false

namespace Equiv.Sim.CodeCall.Examples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def preF : code dtyp := fBlk.blk_code.take 1
def restF : code dtyp := fBlk.blk_code.drop 2
def fnF : Func := recurseM.funcs[0]!
def sIns : List Inst := fnF.blocks[1]!.insts
def sc0 : Equiv.Corr.Scope := [some xn, some xc]
def Γ0 : Ctx := #[.int 32, .int 1]
def l0 : local_env :=
  Maps.add xc (DVALUE_Base (DVALUE_I 1 (Integers.repr 1 0)))
    (Maps.add xn (DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1000))) Maps.empty)
def ρ0 : Env := #[.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 1000))),
  .int 1 (.val (Equiv.Bridge.Int.toBV 1 (Integers.repr 1 0)))]

theorem hsplit : fBlk.blk_code = preF ++ ((fCall.1.1, fCall.1.2), fCall.2) :: restF := rfl
theorem hC : Equiv.Corr.CodeRel recurseM sc0 (preF ++ ((fCall.1.1, fCall.1.2), fCall.2) :: restF) sIns :=
  hsplit ▸ Equiv.Corr.code?_sound (by decide +kernel)
theorem hOk : preF.all (fun p => Equiv.Corr.instrOkD false none p.1) = true := by decide +kernel
theorem hN : ((sc0 ++ Equiv.Corr.codeSlots preF).filterMap id).Nodup := by decide +kernel
theorem hw : LLVM2Lean.IR.Inst.wfList recurseM Γ0 0 sIns = .ok () := by decide +kernel
theorem hE : Equiv.Sim.Instr.EnvRel Equiv.Bridge.PtrMap.empty sc0 Γ0 l0 ρ0 := by
  refine ⟨rfl, rfl, fun lvl x hx => ?_⟩
  match lvl, hx with
  | 0, hx =>
    simp only [sc0, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.int 32, ValRel.int 32 _⟩
    rw [l0, Equiv.Sim.RMLaw.lookup_add_ne _ _ hxcn, Equiv.Sim.RMLaw.lookup_add_eq]
  | 1, hx =>
    simp only [sc0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx
    refine ⟨_, _, _, ?_, rfl, rfl, _, TyRel.int 1, ValRel.int 1 _⟩
    rw [l0, Equiv.Sim.RMLaw.lookup_add_eq]
  | n+2, hx => simp [sc0] at hx

/-- Vellvm's prefix `%m = sub i32 %n, 1` at `%n = 1000` writes `%m = 999` (kernel-checked test). -/
theorem codeLocals_pre :
    Equiv.Sim.Instr.Examples.isI32 999 ((Equiv.Sim.VInstr.codeLocals l0 preF).bind (Maps.lookup xm)) = true := by
  decide +kernel

/-- `CodeRel` relates codes of the same length. -/
theorem codeRel_length {m : Module} {sc : Equiv.Corr.Scope} {c : code dtyp} {is : List Inst}
    (h : Equiv.Corr.CodeRel m sc c is) : is.length = c.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

/-- **`code_call_sim` on `recurse.ll`'s block `s`, chained into `call_sim`.** At `%n = 1000`,
LLVM2Lean's run of the block (with the module's call meaning) is, after the prefix, the run of
`@f` on `i32 999` followed by `kL`; on the return `i32 999`, `kL` is the rest of the block in the
environment `ρ'` extended by the call's result. The prefix's undefined-behaviour disjunct is ruled
out by Vellvm's `codeLocals`. -/
theorem code_call_recurse [Who] (cfg : SemCfg) (t : LLVM2Lean.IR.Term) (o : Orc) (s₀ : St) :
    ∃ (ρ' : Env) (isr : List Inst) (kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except LLVM2Lean.IR.Outcome ((Label × Env) ⊕ Ret) × St)),
      ρ'[2]? = some (.int 32 (.val 999#32)) ∧
      (blockStep (instsB cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 0 fnF 1 t ρ0 sIns)).run o s₀ =
        Equiv.Sim.Call.thenK ((LLVM2Lean.IR.Module.call cfg recurseM
          ⟨.fn 0, [.int 32 (.val 999#32)], [.int 32], {}⟩).run o s₀) kL ∧
      kL (.ret (.int 32 (.val 999#32))) = fun s₂ =>
        (blockStep (instsB cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 0 fnF 1 t
          (ρ'.push (.int 32 (.val 999#32))) isr)).run o s₂ := by
  obtain ⟨isp, ic, isr, heq, hCp, hI, -, hwc, -, hrun⟩ :=
    code_call_sim cfg 0 fnF 1 0 hE hC hOk hN hw
  have hp1 : preF.length = 1 := by decide +kernel
  have hlen : isp.length = 1 := (codeRel_length hCp).trans hp1
  obtain ⟨i0, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hic : ic = fInst := by
    have h1 : sIns[1]? = some ic := by rw [heq]; rfl
    have h2 : sIns[1]? = some fInst := by unfold sIns fnF fInst; rfl
    exact Option.some.inj (h1.symm.trans h2)
  subst hic
  rcases hrun with ⟨l', ρ', hl, hE', -, hL⟩ | ⟨msg, why, hl, -⟩
  · have h1 := codeLocals_pre
    rw [hl, Option.bind_some] at h1
    obtain ⟨dv0, hdv0⟩ : ∃ dv0, Maps.lookup xm l' = some dv0 := by
      revert h1; cases Maps.lookup xm l' <;> simp [Equiv.Sim.Instr.Examples.isI32]
    rw [hdv0] at h1
    -- `%m` in `ρ'`, from `EnvRel` at level 2
    obtain ⟨dv, w2, t2, hdv, hρ, -, dt2, -, hv2⟩ := hE'.2.2 2 xm (by decide +kernel)
    rw [hdv0] at hdv; cases hdv
    have hρ2 : ρ'[2]? = some (.int 32 (.val 999#32)) := by
      rw [hρ, Equiv.Sim.Instr.Examples.isI32_val h1 hv2 (by decide)]; rfl
    obtain ⟨s, g, fn, dvs, ws, post, -, -, hce, -, -, -, -, hdvs, -, hwl, -, -, -, -, hrel, -, -, hLc, -⟩ :=
      Equiv.Sim.Call.call_sim hE' hI hFr hwc hM (by decide +kernel)
    have h0 : g = 0 := by
      have : (LLVM2Lean.IR.Callee.defined g) = .defined 0 := hce.symm.trans (by decide +kernel)
      cases this; rfl
    subst h0
    have hd : dvs = [dv0] := by
      have : some dvs = some [dv0] := by
        rw [← hdvs]
        show List.mapM _ [_] = _
        simp only [List.mapM_cons, List.mapM_nil]
        have hm' : Equiv.Sim.VInstr.atomVal l' (some (DTYPE_Base (DTYPE_I 32))) (EXP_Ident (ID_Local xm)) =
            some dv0 := hdv0
        rw [show (Name (string.String (Ascii true false true true false true true false) EmptyString)) = xm by
          decide +kernel, hm']
        rfl
      exact Option.some.inj this
    subst hd
    have hl1 : ws.length = 1 := hwl.trans (by decide +kernel)
    match ws, hl1 with
    | [w], _ =>
    have hv := (hrel 0 _ _ _ w rfl rfl rfl rfl).2
    have hw' : w = .int 32 (.val 999#32) := Equiv.Sim.Instr.Examples.isI32_val h1 hv (by decide)
    subst hw'
    obtain ⟨kL, e1, e2⟩ := hLc (by decide +kernel) cfg (LLVM2Lean.IR.Module.call cfg recurseM) 0 fnF 1
      (fun v => instsB cfg recurseM (LLVM2Lean.IR.Module.call cfg recurseM) 0 fnF 1 t (ρ'.push v) isr) o s₀
    refine ⟨ρ', isr, kL, hρ2, (hL _ t o s₀).trans (e1.trans (by rfl)), funext fun s₂ => e2 _ _ s₂ (Equiv.Bridge.ValRel.int 32 (Integers.repr 32 999))⟩
  · have h1 := codeLocals_pre
    rw [hl] at h1; cases h1

/-! ## Mutation -/

/-- **Rejected:** the prefix up to and including the call is not call-free, so `code_call_sim`'s
`hF` fails for the split after the call (`code_first_call` splits at the first call). -/
theorem not_prefix_ok_call :
    (fBlk.blk_code.take 2).all (fun p => Equiv.Corr.instrOkD false none p.1) = false := by
  decide +kernel

end Equiv.Sim.CodeCall.Examples

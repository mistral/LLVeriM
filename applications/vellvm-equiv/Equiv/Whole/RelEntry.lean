import Equiv.Whole.RelInit
import Equiv.Whole.CallGlue

/-!
# The entry state of a called function

**Status: proved.** `RelInit` generalised from `@main` to any defined
callee `g` (`fng`) related by `FuncRel` to its Vellvm definition `dfg`: at the call's entry, with
arguments related pointwise (`call_sim`'s per-index conclusion), the callee's entry block is related
on both sides. This is the environment part of `R_F1` at `GlueF1.entryV`/`entryL` (`StepF1`,
alternative 4):

* Vellvm's locals at entry are `argFrame dfg args` (`callSt`); each argument name looks up its value
  (`lookup_argFrame`, from SSA: the arguments are distinct, `Scope.ssa`);
* the environments agree on the arguments' scope (`envRel_callee_entry`);
* `BlockAt` holds at label `0` (`R_callee_entry`), and LLVM2Lean's innermost frame is empty
  (`CallGlue.topFrameEmpty_enterSt`, restated in `R_callee_entry_top`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.CFG
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (FuncRel FnWit Scope VDef VBlock)
open LLVM2Lean.IR (Env Ctx Val Func Module Block Label)
open Equiv.Whole.RelInit (BlockAt entry_block)

set_option autoImplicit false

namespace Equiv.Whole.RelEntry

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm's locals at a callee's entry -/

/-- A fold of `Maps.add` over pairs with distinct keys finds each pair's value. -/
theorem lookup_foldr_add {V : Type} :
    ∀ (L : List (local_id × V)), (L.map Prod.fst).Nodup → ∀ (j : Nat) (x : local_id) (v : V),
      L[j]? = some (x, v) →
      Maps.lookup x (List.foldr (fun (p : local_id × V) (acc : rmap V) => Maps.add p.1 p.2 acc)
        (Maps.empty : rmap V) L) = some v
  | [], _, _, _, _, h => by simp at h
  | (y, u) :: L, hN, 0, x, v, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  | (y, u) :: L, hN, j + 1, x, v, h => by
      simp only [List.map_cons, List.nodup_cons] at hN
      simp only [List.getElem?_cons_succ] at h
      have hxy : y ≠ x := by
        rintro rfl
        exact hN.1 (List.mem_map.2 ⟨(y, v), List.mem_of_getElem? h, rfl⟩)
      simp only [List.foldr_cons]
      rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy]
      exact lookup_foldr_add L hN.2 j x v h

/-- **Vellvm's locals at a callee's entry**: with distinct argument names, the `j`-th name looks up
the `j`-th argument value. -/
theorem lookup_argFrame (s1 : FusedS) (dfg : VDef) (args : List (dtyp × dvalue))
    (hN : (df_args dfg).Nodup) (hlen : args.length = (df_args dfg).length)
    {j : Nat} {x : local_id} {a : dtyp × dvalue}
    (hx : (df_args dfg)[j]? = some x) (ha : args[j]? = some a) :
    Maps.lookup x (locals (callSt s1 dfg args)) = some a.2 := by
  simp only [locals, callSt, argFrame]
  apply lookup_foldr_add _ _ j
  · have hz : (List.zip (df_args dfg) args)[j]? = some (x, a) :=
      List.getElem?_zip_eq_some.2 ⟨hx, ha⟩
    simp only [List.getElem?_map, hz, Option.map_some]
  · have : ((List.zip (df_args dfg) args).map
        (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v))).map Prod.fst = df_args dfg := by
      rw [List.map_map]
      have : (Prod.fst ∘ fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) =
          (Prod.fst : local_id × (dtyp × dvalue) → local_id) := by funext p; rfl
      rw [this, List.map_fst_zip (by omega)]
    rw [this]; exact hN

/-! ## The environments at a callee's entry -/

/-- The arguments are related pointwise: types (`TyRel`) and values (`ValRel`), at the callee's
parameter types (`call_sim`'s per-index conclusion, with `fn.ty = c.fty`). -/
def ArgsRel (ι : PtrMap) (args : List (dtyp × dvalue)) (tys : List LLVM2Lean.IR.Ty)
    (vs : List Val) : Prop :=
  args.length = vs.length ∧ tys.length = vs.length ∧
  ∀ (j : Nat) (a : dtyp × dvalue) (t : LLVM2Lean.IR.Ty) (v : Val),
    args[j]? = some a → tys[j]? = some t → vs[j]? = some v → TyRel a.1 t ∧ ValRel ι a.1 a.2 v

/-- **The environments agree at a callee's entry** on the arguments' scope. -/
theorem envRel_callee_entry (ι : PtrMap) (s1 : FusedS) (dfg : VDef) {tys : List LLVM2Lean.IR.Ty}
    {args : List (dtyp × dvalue)} {vs : List Val}
    (hN : (df_args dfg).Nodup) (hlen : (df_args dfg).length = tys.length)
    (hA : ArgsRel ι args tys vs) :
    EnvRel ι ((df_args dfg).map some) tys.toArray
      (locals (callSt s1 dfg args)) vs.toArray := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨by simp; omega, by simp; omega, fun lvl x hx => ?_⟩
  rw [List.getElem?_map, Option.map_eq_some_iff] at hx
  obtain ⟨x', hx', hxx⟩ := hx
  cases hxx
  have hl : lvl < (df_args dfg).length := (List.getElem?_eq_some_iff.1 hx').1
  have ha : args[lvl]? = some args[lvl] := List.getElem?_eq_getElem (by omega)
  have ht : tys[lvl]? = some tys[lvl] := List.getElem?_eq_getElem (by omega)
  have hv : vs[lvl]? = some vs[lvl] := List.getElem?_eq_getElem (by omega)
  obtain ⟨hT, hV⟩ := h3 lvl _ _ _ ha ht hv
  refine ⟨_, vs[lvl], tys[lvl],
    lookup_argFrame s1 dfg args hN (by omega) hx' ha, by simp [hv], by simp [ht], _, hT, hV⟩

variable {m : Module} {w : FnWit} {d : VDef} {fn : Func}

/-- **`R_callee_entry`**: at the entry of a callee `dfg`/`fn` (`FuncRel`, `Func.wf`) called with
related arguments, Vellvm's frame `argFrame dfg args` (`callSt`, `GlueF1.entryV`) and LLVM2Lean's
`vs.toArray` (`GlueF1.entryL`) agree at label `0`, Vellvm's `init`. -/
theorem R_callee_entry (ι : PtrMap) (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (s1 : FusedS) {args : List (dtyp × dvalue)} {vs : List Val}
    (hA : ArgsRel ι args fn.ty.params vs) :
    BlockAt ι w d fn 0 d.df_instrs.init (locals (callSt s1 d args)) vs.toArray := by
  obtain ⟨b, vb, hb, hvb, hid, -, -, -, -, hpar, hin, -, hsc⟩ := entry_block hR hW
  refine ⟨b, vb, d.df_args.map some, hb, hvb, hid, hsc, ?_⟩
  rw [hin, hpar, Array.empty_append]
  exact envRel_callee_entry ι s1 d (Equiv.Whole.Scope.ssa hR).1 hR.len hA

/-- `R_callee_entry` with LLVM2Lean's innermost frame empty at `enterSt` (no `alloca` yet), the
`TopFrameEmpty` the call glue keeps (`CallGlue.topFrameEmpty_enterSt`). -/
theorem R_callee_entry_top (ι : PtrMap) (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (s1 : FusedS) {args : List (dtyp × dvalue)} {vs : List Val}
    (hA : ArgsRel ι args fn.ty.params vs) [LLVM2Lean.IR.Who] (g : LLVM2Lean.IR.FnId) (sL : LLVM2Lean.IR.St) :
    BlockAt ι w d fn 0 d.df_instrs.init (locals (callSt s1 d args)) vs.toArray ∧
      LLVM2Lean.IR.TopFrameEmpty (LLVM2Lean.IR.enterSt {} g (fn.attrs.meet {}) sL).mem :=
  ⟨R_callee_entry ι hR hW s1 hA, Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} g _ sL⟩

end Equiv.Whole.RelEntry

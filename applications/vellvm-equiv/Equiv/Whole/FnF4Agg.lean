import Equiv.Whole.FnF4

/-!
# Function-level equivalence at F4, aggregate and vector returns: statements

**Status: proved** (3 standard axioms). The proofs are `FnF4Glue.call_key_params` applied as in
`FnF4Glue.equiv_F4_call`/`_mem`.

`FnF4.equiv_F4_call` and `FnF4.equiv_F4_call_mem`
cover functions with integer parameters and an integer return (`ScalarCall`). This keeps the
integer parameters and widens the **return** to first-class aggregates and vectors whose leaves are
integers: `{i16}`, `[4 x i16]`, `<2 x i64>`, `{i16, [2 x i8]}`. The premise is `ScalarParamsCall`,
which is `ScalarCall` without the return clause; the return is whatever `InF4L` admits (`sigL3?`:
`tyL2` or `void`), so no new return predicate is needed.

**Coverage.** These statements reach the return-only call sites (scalar parameters, aggregate or
vector return) in programs that satisfy `Corr.scalarParamsD`. They do not reach those in programs
where some *other* function has an aggregate or vector parameter, since `CorrP p` (which includes
the program-wide `scalarParamsD`) fails there. Relaxing that premise to the
callee alone would not help: the call lock (`call_sim4`'s `argsOKr`, through `InF4L`/`sigL3?`)
needs it for every call the callee makes. Those sites become reachable with no extra per-call work
with the whole-program lift of aggregate-parameter handling to F4/F4fr.

The two statements differ from the scalar ones only in `hsc : ScalarParamsCall fn` in place of
`hsc : ScalarCall fn`; the binder lists are otherwise identical, so the headers diff line by line.
Every other definition is reused unchanged from `FnF4Defs.lean`: `runVCall`, `fnIdx`, `E1okCall`,
`CallRet`, `EntryMap`, `ArgsRelEntry`, `RunHypF4Call`, `VEndsAt`. `FnF4.lean` and `FnF4Defs.lean` are
untouched. Since `ScalarCall fn → ScalarParamsCall fn` (`scalarParamsCall_of_scalarCall`), the scalar theorems
are instances.

## Why the conclusion needs no new notion

`CallRet μ0 dt v w` is `∃ μ ≥ μ0, ValRel μ.ι dt v w`, and `Bridge.ValRel` already relates aggregates
field by field (`struct`, `arr`, `vec`) and Vellvm's single aggregate poison to LLVM2Lean's aggregate of
poisons (`ValRel.poison_iff`, `ValRel.canonicalize_agg`). With integer leaves the map `μ.ι` plays no
role. `hdt : TyRel dt fn.ty.ret` fixes the shape on both sides: Vellvm's `DTYPE_Struct`/`DTYPE_Array`
against LLVM2Lean's `.struct`/`.arr`/`.vec`.

## Scope

* **In:** integer parameters (as `ScalarCall`), not variadic; any return `InF4L` admits: an integer,
  an integer vector, or arrays and non-packed structs of those, nested (`tyL2`), or `void`.
  A `void` return is covered by `TyRel.void` and `ValRel.none` (`DVALUE_None` ↔ `.unit`); the
  scalar theorems (`ScalarCall`) are the integer case.
* **Out:** aggregate or vector **parameters**; pointer leaves (in F4 a non-`main`
  result type containing a pointer is rejected, `FragmentX.protoX`, D-0001); float leaves.
* **Empty aggregates** (`{}`, `[0 x i32]`) are `tyL2` vacuously. `ValRel` relates both
  Vellvm's `DVALUE_Struct _ []` and its poison at an empty type to `agg []` (`Bridge/Val.lean`, the
  poison note); the conclusion only needs some Vellvm value related to LLVM2Lean's, so this is
  harmless, and the proof may use `dtyp_is_empty` where it cares.

## Proof

`FnF4Glue.call_key` never used `ScalarCall`'s integer-return clause: it uses the integer parameters
(`lock_call_F4`, `scalar_args_ptrFree`) and `varargs = false` (`entryOKa_F2`). The return is carried by
`TyRel dt fn.ty.ret` and the lock's `ValRel` at any `tyL2` type, so the callee's `ret` of an aggregate
needs no new step. This is explicit: `call_key`'s body is `call_key_params`, whose
premises are those two clauses, and `call_key` is its instance at a `ScalarCall`
(statement unchanged). The two theorems below are `equiv_F4_call`/`_mem`'s bodies over
`call_key_params`.
-/

namespace Equiv.Whole.FnF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A function with integer parameters that is not variadic: `ScalarCall` without its return
clause. `InF4L` (`sigL3?`) already limits a non-`main` result to an F2 register type (`tyL2`:
integers, integer vectors, arrays and non-packed structs of those) or `void`. -/
def ScalarParamsCall (fn : LLVM2Lean.IR.Func) : Prop :=
  (∀ t ∈ fn.ty.params, ∃ w, t = .int w) ∧ fn.ty.varargs = false

/-- The scalar calls are calls with integer parameters. -/
theorem scalarParamsCall_of_scalarCall {fn : LLVM2Lean.IR.Func} (h : ScalarCall fn) :
    ScalarParamsCall fn :=
  ⟨h.1, h.2.2⟩

/-- **F4, per call, integer parameters, any `InF4L` return**: aggregate, vector,
integer or `void`.
`equiv_F4_call` with `ScalarParamsCall fn` in place of `ScalarCall fn`. Under the call's run hypotheses,
Vellvm's call (`interpreter_gen`) and LLVM2Lean's call (`runAt`) agree at every `LibOk` oracle, with
the returned values related field by field (`CallRet`, through `ValRel`'s `struct`/`arr`/`vec`).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_agg (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarParamsCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a) :
    E1okCall p m dt f a vs := by
  obtain ⟨-, -, ⟨oV, hV, -⟩, -⟩ :=
    Equiv.Whole.FnF4Glue.call_key_params p m hp hi hc f g fn hg hfn hsc.1 hsc.2 dt hdt a vs hA hrun
      FVM.Orc.zero (libOk_zero m "")
  refine ⟨g, hg, oV, hV, fun o ho => ?_⟩
  obtain ⟨μ0, hEM, ⟨oV', hV', hag⟩, -⟩ :=
    Equiv.Whole.FnF4Glue.call_key_params p m hp hi hc f g fn hg hfn hsc.1 hsc.2 dt hdt a vs hA hrun o ho
  rw [ObsV.unique hV hV']
  exact ⟨μ0, hEM, hag⟩

/-- **F4, per call, any `InF4L` return, final memory**.
`equiv_F4_call_mem` with `ScalarParamsCall fn` in place of `ScalarCall fn`: at a `LibOk` oracle `o`, if both
calls return (`.ret` only, N3), there is an entry map `μ0` at `o` and an extension `μ` of it relating
the final memories (`Bridge.MemRel`) and the returned values.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_agg_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarParamsCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  obtain ⟨μ0, hEM, -, hmem⟩ :=
    Equiv.Whole.FnF4Glue.call_key_params p m hp hi hc f g fn hg hfn hsc.1 hsc.2 dt hdt a vs hA hrun o ho
  exact ⟨μ0, hEM, hmem sV v l w st hV hL⟩

end Equiv.Whole.FnF4

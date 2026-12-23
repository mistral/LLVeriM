import Equiv.Whole.FnF4Agg
import Equiv.Corr.AggParams

/-!
# Function-level equivalence at F4, aggregate and vector parameters: statements

**Status: statements only**. The two statements
are `Prop` definitions, `equiv_F4_call_aggp_stmt` and `equiv_F4_call_aggp_mem_stmt` (no `sorry`).

`FnF4.equiv_F4_call_agg`/`_agg_mem` (tier (i)) cover a callee with integer parameters
(`ScalarParamsCall`) and any return `InF4L` admits, in a program satisfying the program-wide premise
`hi : Corr.scalarParamsD p` (every non-`main` definition has integer or pointer parameters only).
This file states tier (ii): the callee's parameters may be any F2 register type, i.e. integers,
integer vectors, and arrays and non-packed structs of those, nested (`Corr.tyL2`), and the program
may contain such parameters anywhere.

## The two changes against `equiv_F4_call_agg`

The binder lists are `equiv_F4_call_agg`'s/`_agg_mem`'s, line by line, with two replacements:

1. `hi : Corr.scalarParamsD p = true` becomes `hi : Corr.aggParamsD p = true` (`Corr/AggParams.lean`):
   every parameter of a non-`main` definition is a pointer or has no pointer leaf. Since `InF4 p`
   already limits parameters to F4's register types (`FragX.protoX 4`), the only parameter types
   `aggParamsD` excludes are arrays and structs **with pointer leaves**
   (`{i32, ptr}`, `[2 x ptr]`; F4 has no pointer vectors). A pointer inside an aggregate argument
   needs provenance at the callee's entry, as a `ptr` parameter does.
   `scalarParamsD p → aggParamsD p` (`aggParamsD_of_scalarParamsD`), so the new premise is weaker.
   In the generated pools it costs nothing: the generator's aggregate and vector parameter types have
   integer leaves only.
2. `hsc : ScalarParamsCall fn` becomes `hsc : ArgsCall fn`: every parameter of the callee is a `tyL2`
   type (an integer, an integer vector, or an array or non-packed struct of those), and the callee is
   not variadic. `ScalarParamsCall fn → ArgsCall fn` (`argsCall_of_scalarParamsCall`), so tier (i) is
   the instance with integer parameters. A `ptr` parameter stays out (`PtrCall`).

Every other definition is reused unchanged from `FnF4Defs.lean`: `runVCall`, `fnIdx`, `E1okCall`,
`CallRet`, `EntryMap`, `ArgsRelEntry`, `RunHypF4Call`, `VEndsAt`.

## Why the argument relation needs no new notion

`ArgsRelEntry p m a fn.ty.params vs` asks `ArgsRel μ0.ι a fn.ty.params vs` at every entry map: the
lists have equal lengths, and each argument has `TyRel` types and `ValRel μ0.ι`-related values.
`Bridge.ValRel` already relates aggregates and vectors leaf by leaf (`struct`, `arr`, `vec`) and
Vellvm's single aggregate `DVALUE_Poison` to LLVM2Lean's aggregate of poisons (`ValRel.poison`). At a
`tyL2` type every leaf is an integer, so the map `μ0.ι` plays no role and `ArgsRelEntry` stays
independent of the entry map, as for scalar parameters.

## Proof plan

* `FnF4Lock.scalar_arg`/`scalar_args` (:55/:68) generalise from `TyRel dt (.int w)` to
  `TyRel dt t` with `tyL2 t = true`: a value related at a `tyL2` type has no pointer leaf
  (`dvPtrs v = []`, `dvAids v = []`) and no provenance-less pointer (`valNoprov u = false`), by
  induction on `ValRel` (each leaf is `int` or `poison`).
* The callee entry (`FnF4Glue.call_key_params`, through `entryOKa_F2`) then takes the generalised
  `scalar_args`; `varargs = false` is unchanged.
* The program-wide premise: `call_key_params` derives `InF4L m` from `scalarParamsD p`
  (`Corr.inF4L_of_corrP`), and `call_sim4`'s `argsOKr` and `RelF3Lock`/`RelF3frLock` use `sigL3?`'s
  `params.all scalarTyL` for every call the callee makes. The generalised premise is `aggParamsD p`
  (or a weaker premise).
-/

namespace Equiv.Whole.FnF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A call with F2 register parameters**: every parameter of `fn` is a `tyL2` type (an integer, an
integer vector, or an array or non-packed struct of those, nested), and `fn` is not variadic.
`ScalarParamsCall` with "an integer" widened to `tyL2`. The return is whatever `InF4L` admits, as in
`ScalarParamsCall`. -/
def ArgsCall (fn : LLVM2Lean.IR.Func) : Prop :=
  (∀ t ∈ fn.ty.params, Equiv.Corr.tyL2 t = true) ∧ fn.ty.varargs = false

/-- Integer parameters are `tyL2` parameters. -/
theorem argsCall_of_scalarParamsCall {fn : LLVM2Lean.IR.Func} (h : ScalarParamsCall fn) :
    ArgsCall fn := by
  refine ⟨fun t ht => ?_, h.2⟩
  obtain ⟨w, rfl⟩ := h.1 t ht
  rfl

set_option linter.unusedVariables false in
/-- **F4, per call, aggregate and vector parameters** (tier (ii)). `equiv_F4_call_agg` with
`aggParamsD p` in place of `scalarParamsD p` and `ArgsCall fn` in place of `ScalarParamsCall fn`.
Under the call's run hypotheses, Vellvm's call (`interpreter_gen`) and LLVM2Lean's call (`runAt`)
agree at every `LibOk` oracle, with the arguments related leaf by leaf (`ArgsRelEntry`, through
`ValRel`'s `struct`/`arr`/`vec`) and the returned values related by `CallRet`.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4_call_aggp_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.aggParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ArgsCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a),
    E1okCall p m dt f a vs

set_option linter.unusedVariables false in
/-- **F4, per call, aggregate and vector parameters, final memory** (tier (ii)).
`equiv_F4_call_agg_mem` with `aggParamsD p` in place of `scalarParamsD p` and `ArgsCall fn` in place
of `ScalarParamsCall fn`: at a `LibOk` oracle `o`, if both calls return (`.ret` only), there is
an entry map `μ0` at `o` and an extension `μ` of it relating the final memories (`Bridge.MemRel`)
and the returned values.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4_call_aggp_mem_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.aggParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ArgsCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)),
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w

/-- Tier (i) is an instance of the new statement's premises: a `scalarParamsD` program and a
`ScalarParamsCall` callee meet `aggParamsD` and `ArgsCall`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem aggp_premises_of_agg {p : Equiv.Fragment.Prog} {fn : LLVM2Lean.IR.Func}
    (hi : Equiv.Corr.scalarParamsD p = true) (hsc : ScalarParamsCall fn) :
    Equiv.Corr.aggParamsD p = true ∧ ArgsCall fn :=
  ⟨Equiv.Corr.aggParamsD_of_scalarParamsD hi, argsCall_of_scalarParamsCall hsc⟩

end Equiv.Whole.FnF4

import Equiv.Whole.FnF4Glue

/-!
# Function-level equivalence at F4: statements

**Status: proved.** Their proofs are `FnF4Glue.equiv_F4_call` and `FnF4Glue.equiv_F4_call_mem`.
The definitions the statements use are in `FnF4Defs.lean`, so that the leaves can import them and
this file can import the proofs.

The whole-program theorems (`equiv_F4`) cover a closed module run from `@main` with no input.
This file states the **per-call** version: a defined function `f` of `p`, called with arguments
`a` (Vellvm) and `vs` (LLVM2Lean) that are related by `ValRel μ0.ι` at `f`'s parameter types, where
`μ0` is the entry map (`EntryMap`), not a free map.

## Entry points (rule 5)

* **Vellvm**: `runVCall p dt f a := TopLevel.interpreter_gen dt (Name f) (pure a)
  (TopLevel.link_all [p] [])`, at the interpreter's parameters `ParamsV IPZ IPZTheory`. This is
  Vellvm's own entry point for a call with arguments. It is the run that Vellvm's test driver makes
  of `; ASSERT EQ: <dt> <v> = call <dt> @f(<args>)` (`vCall`). The program
  is linked as `runV` links it (`Vellvm in Lean`, `VellvmDriver/Main.lean:56-57`), so the program it
  denotes is `Corr.lower p`, the `mcfg` that `CorrP` relates. `arg_gen := pure a` does not touch the
  state.
* **LLVM2Lean**: `LLVM2Lean.IR.runAt {} m g vs o`, the whole-call run of the function at index `g`
  (`Sem/Run.lean:138`): `initModule m` from `{ mem := Mem.empty }`, then the call above `rootStack`,
  with an uncaught unwind mapped to `trap`. Here `g` is the index whose name is `f` (`fnIdx`, found
  the same way `mainIdx` finds `main`).

## Start states: none is assumed; the argument map is the entry map

"Related start states, globals as initialised" is not a hypothesis. Both runs start from their own
entry points: Vellvm from `initial_state` and `build_global_environment` (`VPreCall`), LLVM2Lean
from `St.init` and `initModule m` (`runAt`'s first step). `EntryMap p m o μ0` names the maps that
relate the two initialised memories at oracle `o` (`MemInv`, `GlobalsRel`, `GlobalsBlk`, as
`memInv_init_F4_main0_blk` concludes for `@main`). Proving that one exists is not a premise. The
arguments are related at **every** entry map (`ArgsRelEntry`: `ArgsRel μ0.ι`), not
at a free `ι`: a free map could relate pointer arguments to blocks that the initialised memories do not
relate. For scalar arguments, `ArgsRel`
does not depend on the map. A level-2 lemma over states that satisfy an exported invariant bundle
is internal, and `equiv_F4_call` is its corollary.

## The notion and where the oracle quantifier goes

`E1okCall p m dt f a vs` is `E1ok` (`Whole/Defs.lean:216`) at a call. There is an index `g` of `f`
in `m`, and **one** Vellvm observation `oV` (unique, `ObsV.unique`). For **every** `LibOk` oracle `o`
there is an entry map `μ0` at `o`, and LLVM2Lean's observation at `o` agrees with `oV`
(`Agree (CallRet μ0 dt)`: returned values related by `ValRel μ.ι dt` at an extension `μ ≥ μ0`). That
means the same output, exactly, and related returned values, or the same UB/oom/trap/stack overflow,
or both diverging with the same output. The quantifiers are
`∃ oV, ObsV … oV ∧ ∀ o, LibOk m "" o → ∃ μ0, EntryMap p m o μ0 ∧ …`: `oV` does not depend on `o`, and
`μ0` depends on `o` only (`initModule` draws addresses from the oracle). `LibOk` is F4's (malloc and
output succeed, `Whole/Defs.lean:203`), and it does not read its file argument.

**Final memory.** It is not part of `Obs`, so it is a separate theorem,
`equiv_F4_call_mem`, for **`.ret` only**: UB, oom, trap and divergence carry no memory
conjunct. If LLVM2Lean's run at a `LibOk` oracle `o` returns `w` in state `st`, and Vellvm's tree
returns `v` in state `sV` (`VEndsAt`: finitely many `Tau`, `Debug` and output nodes, then `Ret`),
then `∃ μ0, EntryMap p m o μ0 ∧ ∃ μ, MemMap.Le μ0 μ ∧ Bridge.MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w`:
an entry map at `o` (globals at their blocks, padding `padF4 m`) and an extension of it.

## Run hypotheses, scoped to the call's run

`RunHypF4Call p dt f a` is `RunHypF4`'s six conjuncts (`RunF3On4`, `NoConstWrite`, `MallocBound`,
`PutsDefined`, `IntrAccessOk`, `FreeOk`), over the positions of **this call's run**
(`Reach4Call p dt f a`) instead of `@main`'s (`Reach4 p`). Only the root of the run changes:

* the tree is `runVCall p dt f a`, not `runV p`;
* the entry is `f`'s (`VFnEntry … f`, `VMainEntry` with the name as a parameter:
  `vMainEntry_eq` checks `VMainEntry = VFnEntry "main"` by `rfl`);
* the pins (`PinsCall`), in place of `Reach4`'s `EntryPinF4`, `GenvPin` and `ArgsPin`: the
  entry state, both memory and global environment, is `interpreter_gen`'s own (`VPreCall`:
  `build_global_environment` from `initial_state`, `VPre` without `build_main_args`), a single state
  (`vPreCall_det`). The arguments given to `denote_mcfg` are the call's `a`;
* the steps are `VSteps4`, F4's machine, unchanged.

The six conjuncts are not copied. `RunHypF4At q R` states them once over a position predicate `R`,
and `runHypF4_eq_at : RunHypF4 p = RunHypF4At (lower p) (Reach4 p)` is `rfl`.

## Scalar parameters

`ScalarCall fn` requires that every parameter of `fn` is an integer, that the return type is an
integer, and that `fn` is not variadic. With `ArgsRel μ0.ι a fn.ty.params vs` (`RelEntry.lean:87`:
equal lengths, and `TyRel` and `ValRel` at each index), each argument is an integer or `poison`
on both sides, so the map plays no role in the arguments. For pointer arguments, the rule-6
mutation must not be UB on both sides.

## Rule 6

`FnF4Examples.lean`: the instance is `recurse.ll`'s `@f` called with `i32 3` (`= i32 3`), with an
evaluated twin of LLVM2Lean's `runAt` (kernel). The mutations are an off-by-one observation that
Vellvm rejects, and a mismatched argument pair (`i32 3` / `i32 4`) that `ArgsRel` rejects. Entry maps
exist (`entryMap_recurse`), so `ArgsRelEntry` is not vacuous. For `equiv_F4_call_mem`: instances on
`recurse.ll`'s `@f(i32 3)` and `data/fn-call/fn_call.ll`'s `@set(i32 7)` (stores to the global `@g`);
mutations: a returned `i32 4` (`ValRel`), a changed byte of `@g` (`.bits 8 0`), and a poison byte of
`@g` (`@setp(i32 INT_MAX)`) replaced by `.bits 0 0`, which only the pinned padding rejects. The run
hypotheses are scoped to the arguments: `@get(i64 1)` holds, `@get(i64 5)` (a load past `@a`) fails.
-/

namespace Equiv.Whole.FnF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Whole.RunHypF3 (FTab VPos entryFrm VMainEntry)
open Equiv.Whole.GlueF4 (VSteps4 withLogG BadConstWrite BadBoundMalloc BadPutsByte BadIntrAccess
  BadFree Reach4)
open Equiv.Whole.RelEntry (ArgsRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **F4, per call, scalar parameters**. `p` is in F4 and corresponds to `m`. `f` is
defined in `m` at index `g` and has scalar parameters, its return type is related to `dt`, and the
arguments are related at its parameter types. Under the call's run hypotheses, Vellvm's call
(`interpreter_gen`) and LLVM2Lean's call (`runAt`) agree at every `LibOk` oracle.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4_call (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a) :
    E1okCall p m dt f a vs := by
  exact Equiv.Whole.FnF4Glue.equiv_F4_call p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun

/-- **F4, per call, final memory**. Under
`equiv_F4_call`'s hypotheses, at a `LibOk` oracle `o`, if both calls return (`.ret` only: UB, oom,
trap and divergence carry no memory conjunct), then there is an entry map `μ0` at `o` and an extension
`μ` of it that relates the final memories (`Bridge.MemRel`) and the returned values (`ValRel μ.ι dt`).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
theorem equiv_F4_call_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : ScalarCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w := by
  exact Equiv.Whole.FnF4Glue.equiv_F4_call_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hrun o ho hV hL

end Equiv.Whole.FnF4

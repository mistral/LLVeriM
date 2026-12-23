import Equiv.Whole.FnF4
import Equiv.Whole.FnF4PtrGlue

/-!
# Function-level equivalence at F4, pointer parameters: statements

**Status: proved**. The proofs are `FnF4PtrGlue.equiv_F4_call_ptr`/`_mem`. `PtrCall`,
`PtrArgsPinned` and their lemmas are in `FnF4PtrDefs.lean`, so that the glue can use them.

`FnF4.equiv_F4_call` and `FnF4.equiv_F4_call_mem`
cover functions with integer parameters (`ScalarCall`). This file adds their versions for functions
whose parameters are integers **or pointers** (`PtrCall`). The two statements differ from the scalar
ones in `hsc : PtrCall fn` in place of `hsc : ScalarCall fn`, and one added premise,
`hpin : PtrArgsPinned a vs`. Every other
definition is reused unchanged from `FnF4Defs.lean`: `runVCall`, `fnIdx`, `E1okCall`, `CallRet`,
`EntryMap`, `ArgsRelEntry`, `RunHypF4Call`, `VEndsAt`.
Since `ScalarCall fn → PtrCall fn` (`ptrCall_of_scalarCall`) and integer arguments are pinned
(`ptrArgsPinned_of_ints`), the scalar theorems are instances.

## Conventions

* **The argument map is the entry map.** `ArgsRelEntry p m a fn.ty.params vs` is
  `∀ o μ0, LibOk m "" o → EntryMap p m o μ0 → ArgsRel μ0.ι a fn.ty.params vs`: a pointer argument is
  related by `PtrRel μ0.ι` at the map that `EntryMap` gives for the initialised memories at `o`.
  There is no free `ι`. A free map could relate a Vellvm pointer to any LLVM2Lean block.
* **Start states are the initial states.** Both runs start from their own entry points:
  Vellvm from `initial_state` and `build_global_environment` (`VPreCall`), LLVM2Lean from
  `St.init` and `initModule m` (`runAt`'s first step). Nothing has been allocated at a call's entry
  except the globals (and Vellvm's function-pointer blocks), so a related pointer argument points
  **into a global**, or into the null block, or is poison. A call
  from a mid-run state, with arguments pointing into stack or heap blocks of an earlier run, is
  **not** claimed here.
  **Scope, measured**: the theorems cover pointer arguments that are global, null or
  poison; a poison argument pins no block (`PtrArgsPinned` admits it). A call passing a
  pointer into a caller `alloca` or `malloc` block fails `ArgsRelEntry`, since `EntryMap` relates
  only the initial memories. 49.3% of the generator's F4 pointer-argument calls fail
  `ArgsRelEntry` (a property of its draw, not a corpus rate). Over the corpus, a static estimate on
  programs outside F4, a necessary condition only: 30.6% of the 382 pointer-argument call sites pass
  the argument-kind filter (11.5% a real global object); at most 46.9% can satisfy `ArgsRelEntry`
  (62 sites undecided; no static lower bound on the scope). The in-scope sites: 44 global, 51 null,
  22 poison. Caller-allocated arguments need a call-time memory relation instead of `EntryMap`.
* **Returned pointers and the final memory live at an extension of the entry map.** `CallRet μ0 dt`
  and `equiv_F4_call_ptr_mem` conclude `∃ μ, MemMap.Le μ0 μ ∧ …`: a returned pointer, or a byte of
  the final memory, may name a block that the call allocated, and `μ` extends the map at which the
  arguments were related.
* **Final memory on `.ret` only.** UB, oom, trap and divergence carry no memory conjunct.
* **The rule-6 mutation is not UB on both sides.** In `FnF4PtrExamples.lean` both sides are
  defined and disagree: Vellvm's `@rd` reads `@g` (`5`) and LLVM2Lean's reads `@h` (`7`), and
  Vellvm's `@st` writes `@g` while LLVM2Lean's writes `@h` (same return value, different memory).

* **Pinned pointer arguments (`PtrArgsPinned`).** `PtrRel` relates a
  Vellvm wildcard pointer `(a, none)` to LLVM2Lean's null-block pointer `⟨0, a, []⟩`
  (`nullBlockWild`) and to `noprov a` (`noprovWild`), and `(a, some [])` to `noprov a`
  (`noprovNil`). None of them pins a block, and the two sides then access memory differently:
  Vellvm's wildcard reads whatever allocation lies at `a`, while LLVM2Lean's null-block access is UB
  and its `noprov` access is `unsupported` or depends on `res`. `Bridge/Val.lean` forbids concluding
  access behaviour from `PtrRel` alone. So the theorems take `PtrArgsPinned a vs`: no Vellvm
  argument is a wildcard pointer, and no LLVM2Lean argument is a `noprov` pointer. The `PtrRel`
  cases left for a pointer argument are `alloc` (into a global, block `i + 1`) and `nullBlock`
  (`(a, some [])` against `⟨0, a, []⟩`, where any access is UB on both sides), plus poison
  (`ValRel.poison`). Integer arguments satisfy it trivially (`ptrArgsPinned_of_ints`, for the
  scalar instances). The rule-6 mutation `FnF4PtrExamples.not_e1ok_rd_wild` shows the premise is
  needed: `@rd((A, none))` against `⟨0, A, []⟩` is related by `ArgsRelEntry`, Vellvm reads `@g`
  and LLVM2Lean is UB.
  **The excluded pairs exist only in the call-entry relation `PtrRel`; no whole program reaches
  them**. The statements are F4-only (`InF4 p`),
  and F4 has no `inttoptr` (`FragmentX.opF6`), so no F4 caller makes a Vellvm wildcard `(a, none)`.
  LLVM2Lean makes `⟨0, a, []⟩` from no integer with `a ≠ 0` (its `inttoptr` gives `.noprov a`), so
  the `nullBlockWild` pair of the mutation arises only when the caller chooses the arguments. Under
  F6 programs do not reach the excluded in-bounds disagreement either: LLVM2Lean's `inttoptr` gives
  `.noprov a res sole` (never `⟨0, a, []⟩` for `a ≠ 0`). If a pointer contributes to the integer,
  `res` resolves to that block: an access inside it agrees with Vellvm's wildcard access, and one
  that leaves it is D-0038 (UB against a value, also when the other object's address is exposed);
  neither is an in-bounds read of another object through a block-0 pointer, as in the mutation. If no
  pointer contributes, LLVM2Lean is `unsupported`, a no-claim end. So the excluded pairs need a
  caller that picks the arguments directly, which only the call-entry relation does; no DIFFERENCES
  entry applies. (D-0038, an `inttoptr` access past its object, is a different case.)

## Proof outline (not part of the statement)

The glue is `FnF4Glue`'s. The lock's argument clauses (`ArgsLiveF4`, `ArgvOnly4`, `LocalsInLogG`,
`NoFrag4`'s locals), which `scalar_args` makes vacuous for integer arguments, stop being vacuous. They
should follow from `EntryMap`'s `GlobalsBlk`/`GlobalsRel`, since every allocation that an argument
names is a global's: alive, not hidden, block `i + 1`, no padding outside the initialiser's
(`padF4`). The `RunHypF4Call` premise is unchanged; for a callee that makes a call, its
`BadPutsByte` clause needs the ghost-F lemma.
-/

namespace Equiv.Whole.FnF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **F4, per call, integer and pointer parameters**. `equiv_F4_call` with `PtrCall fn`
in place of `ScalarCall fn`, and pointer arguments pinned (`PtrArgsPinned`). The arguments are
related at every entry map (`ArgsRelEntry`), so a pointer argument points into a global, or into
the null block, or is poison. Under the call's run
hypotheses, Vellvm's call (`interpreter_gen`) and LLVM2Lean's call (`runAt`) agree at every `LibOk`
oracle, with returned values (pointers included) related at an extension of the entry map
(`CallRet`).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_ptr (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : PtrCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hpin : PtrArgsPinned a vs) (hrun : RunHypF4Call p dt f a) :
    E1okCall p m dt f a vs :=
  Equiv.Whole.FnF4PtrGlue.equiv_F4_call_ptr p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun

/-- **F4, per call, integer and pointer parameters, final memory**. `equiv_F4_call_mem`
with `PtrCall fn` in place of `ScalarCall fn`: at a `LibOk` oracle `o`, if both calls return (`.ret`
only), there is an entry map `μ0` at `o` and an extension `μ` of it relating the final memories
(`Bridge.MemRel`) and the returned values. Writes through a pointer argument land in a global's
block, which `μ0` already maps.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F4_call_ptr_mem (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hi : Equiv.Corr.scalarParamsD p = true)
    (hc : Equiv.Corr.CorrP p m)
    (f : String) (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (hg : fnIdx m f = some g) (hfn : m.funcs[g]? = some fn) (hsc : PtrCall fn)
    (dt : dtyp) (hdt : Equiv.Bridge.TyRel dt fn.ty.ret)
    (a : List (dtyp × dvalue)) (vs : List LLVM2Lean.IR.Val) (hA : ArgsRelEntry p m a fn.ty.params vs)
    (hpin : PtrArgsPinned a vs) (hrun : RunHypF4Call p dt f a)
    (o : FVM.Orc) (ho : LibOk m "" o)
    {sV : FusedS} {v : dvalue} (hV : VEndsAt (runVCall p dt f a) sV v)
    {l : List LLVM2Lean.IR.Event} {w : LLVM2Lean.IR.Val} {st : LLVM2Lean.IR.St}
    (hL : LLVM2Lean.IR.runAt {} m g vs o = .ret l (.ok (.ret w), st)) :
    ∃ μ0, EntryMap p m o μ0 ∧ ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι dt v w :=
  Equiv.Whole.FnF4PtrGlue.equiv_F4_call_ptr_mem p m hp hi hc f g fn hg hfn hsc dt hdt a vs hA hpin hrun
    o ho hV hL

end Equiv.Whole.FnF4

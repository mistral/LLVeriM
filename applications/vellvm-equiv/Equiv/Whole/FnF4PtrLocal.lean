import Equiv.Whole.FnF4Ptr
import Equiv.Whole.PrefixLockL4
import Equiv.Whole.PrefixLockClose

/-!
# Function-level equivalence at F4, pointer arguments into caller blocks: statements

**Statements.** The two statements are `Prop` definitions (`…_stmt`, the `PrefixLock*` convention),
so `main` stays `sorry`-free.

`FnF4Ptr.equiv_F4_call_ptr`/`_mem` (proved) start a call from the two
initial states (`interpreter_gen` after `build_global_environment`, `runAt` after `initModule`), so a
related pointer argument points into a global, the null block, or is poison. A call passing a pointer
into a caller's `alloca` or `malloc` block fails their `ArgsRelEntry`: `EntryMap` (`FnF4Defs.lean:135`)
relates only the initial memories. That is 49.3% of the generator's F4 pointer-argument calls.
This file states the per-call theorem at a **call-time start state**.

## The call-time start state (design)

The start state is not a free pair of related memories. It is a **reachable call site of a whole
program**: a position `x` of Vellvm's run of `@main` (`Reach4 p F x`, the real entry point, rule 5)
at which the prefix lock's layer-4 relation holds (`R_F4X … μ x cv cl`, `UBFreePrefixLockProofF4.lean:337`,
the relation `Lk` carries; `PrefixLockL4.lean`). `x`'s next instruction is a call (`CallPrem`, the
premise of `VStep.call`): Vellvm's call event `Call dt cc fv a` in state `st1`. LLVM2Lean's segment
`cl` at `x` calls `g` with `vs` in state `s1` (`cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) …`,
`GlueF4.EndsF4.callRet`'s premise, verbatim). At the call the two memories are related by
`Ops.MemF3 μ` (whose `inv` is `Bridge.MemRel`'s `MemInv`) at **the lock's own `μ`**, and the arguments
by `RelEntry.ArgsRel μ.ι` at that same `μ`, so a pointer into the caller's `alloca` block is related by
`PtrRel.alloc` through `μ`'s entry for the block. No relation is local to this file: `MemF3`,
`ArgsRel`, `ValRel`, `MemRel`, `MemMap.Le` are `Bridge`/`Ops`/`RelEntry`'s; the liveness of the
pointed-to blocks is `RelF4.ArgsLiveF4` (the caller's `LiveF4` clause, which the lockstep's own call
case uses), and the pinning is `FnF4.PtrArgsPinned`.

`PtrArgsPinned` is **generalised by context, not by text**: in `FnF4Ptr` the pinned blocks are
globals because `ArgsRelEntry` is at an entry map; here the same predicate, with `ArgsRel μ.ι` and
`ArgsLiveF4 μ x s1.mem`, admits any `μ`-mapped block that is alive (stack, heap or global/const, by
`ArgsLiveF4`'s three disjuncts). No new pinning predicate is introduced.

**Run hypotheses.** `UBFreeL m file` (LLVM2Lean's run of `@main` is UB-free at every `LibOk`
oracle) plus `LegCtx`'s `Setting`/`Kept`: the setting of `UBFreeF4.equiv_F4_of_ubfree`. The callee's
positions are `Reach4` positions of `@main`'s run (one more caller), so `PrefixLockClose.runHypF4_of_ubfree`
covers them; there is no per-call `RunHypF4Call`.

**The two observed runs.**
* Vellvm: `denote_mcfg F dt fv a` (the `mrec` of `mcfg_ctx F` on the call) interpreted from the call
  state `st1`, then `mainK` (`VMain.lean:108`), the tree `Reach4Call` (`FnF4Defs.lean:99`) already
  observes for a call.
* LLVM2Lean: `GlueF1.callL m o g vs tys s1`, i.e. `(Module.call {} m ⟨.fn g, vs, tys, {}⟩).run o s1`, the
  same call that `cl.run` makes at `X := Module.call {} m`.

## Rulings

* **N3: final memory on `.ret` only** (`equiv_F4_call_ptr_local_mem_stmt`).
* **Returned values and the final memory live at an extension `μ'` of the call-time `μ`**
  (`CallRet μ dt`, `MemMap.Le μ μ'`): the callee may allocate.
* **N4: the rule-6 mutation is both-defined** (`FnF4PtrLocalExamples.lean`, program
  `data/fn-call/fn_call_ptr_local.ll`): `@main` allocates `%p`, stores 5 and calls `@wr9(%p)`, which
  writes 9 through `%p` and returns the 9 it reads back; the mutation calls `@wr7` (writes and returns 7)
  on the LLVM2Lean side. Both are defined and disagree, in the returned value and in the caller's
  `alloca` block afterwards.

## Open design questions

1. **Reachable form vs. a `CallStartF4` bundle.** The statements quantify over reachable lock
   positions (`Reach4` + `R_F4X`), so no invariant is assumed. The alternative, a named bundle
   `CallStartF4 μ st s` over arbitrary related states, is more general but can disguise assumptions.
   Proposed: the reachable form.
2. **Which `μ`.** `μ` is the lock's (`R_F4X`'s) map at `x`, quantified with it; `MemF3 μ st1.1 s1.mem`
   at the call state is a premise (the lockstep's call case establishes it from `MidBlockF4`). It could
   instead be derived inside the proof and dropped from the statement; it is kept so that the
   statement names the call-time relation.
3. **The run hypotheses** are `UBFreeL` (whole program), not a per-call `RunHypF4Call`.

Standard axioms only; no `sorry` (the statements are `Prop` definitions).
-/

namespace Equiv.Whole.FnF4PtrLocal

open Equiv.Bridge (MemMap ValRel MemRel TyRel)
open Equiv.Corr (CorrWith FnWit)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos isCall)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.GlueF1 (SegV SegL callL thenL)
open Equiv.Whole.UBFreeF4 (UBFreeL)
open Equiv.Whole.UBFreePrefixLockProofF4 (R_F4X)
open Equiv.Whole.PrefixLockL4 (LegCtx)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Whole.FnF4 (fnIdx PtrCall PtrArgsPinned CallRet VEndsAt)
open Equiv.Whole.RelEntry (ArgsRel)
open LLVM2Lean.IR (Module St Event Outcome Ret CallTarget M FnId Label Env Func Val Ty)
open FVM (Orc)

set_option autoImplicit false

/-- **Vellvm's run of a call from a mid-run state** `st1`: the call event's `mrec` (`denote_mcfg`,
`Denotation.lean:996`) interpreted from `st1`, then `mainK`; the tree `Reach4Call` observes. -/
def runVCallAt (F : FTab) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue)) (st1 : FusedS) : V.Tree :=
  ITree.bind (interp_mcfg (denote_mcfg F dt fv a) st1) mainK

/-- **A reachable pointer call site at F4** (the call-time start state). In the setting `LegCtx`
(`Setting`, `Kept`, `CorrWith ws`, `startL`, `LibOk m file o`):
* `x` is a reachable position of Vellvm's run of `@main` (`Reach4`), at which the lock's layer-4
  relation holds at `μ` with segments `cv`/`cl` (`R_F4X`);
* `x`'s next instruction `i` is a call, and Vellvm's walk of it reaches the call event
  `Call dt cc fv a` in state `st1` with continuation `kV` (`CallPrem`, `VStep.call`'s premise); `fv`
  is the definition `dfg` of `q`, named `f`;
* LLVM2Lean's segment `cl` calls `g = fnIdx m f` (`fn`, a `PtrCall` function) with `vs`, types `tys`,
  in state `s1` (`EndsF4.callRet`'s premise), and `dt` is `fn`'s return type;
* at the call, `MemF3 μ st1.1 s1.mem`, the arguments are related at `μ.ι` (`ArgsRel`), pinned
  (`PtrArgsPinned`) and point into live `μ`-mapped blocks (`ArgsLiveF4 μ x s1.mem`). -/
def PtrCallSite (p : Equiv.Fragment.Prog) (m : Module) (ws : List FnWit) (o : Orc) (F : FTab)
    (x : VPos) (μ : MemMap) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue)) (st1 : FusedS)
    (g : FnId) (fn : Func) (vs : List Val) (tys : List Ty) (s1 : St) : Prop :=
  Reach4 p F x ∧
  ∃ (genv : rmap dvalue) (cv : SegV) (cl : SegL) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
      (cc : cconv) (kV : exc ⊕ dvalue → CFGtop Unit) (dfg : definition dtyp (cfg dtyp)) (f : String)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    R_F4X (Equiv.Corr.lower p) ws m F genv o μ x cv cl ∧
    x.top.code = i :: c ∧ isCall i = true ∧
    CallPrem F (denote_instr i x.top.va) x.st dt cc fv a kV st1 ∧
    lookup_defn fv F = some (denote_function dfg) ∧ dfg ∈ (Equiv.Corr.lower p).m_definitions ∧
    dc_name (df_prototype dfg) = Name (string.ofString f) ∧
    fnIdx m f = some g ∧ m.funcs[g]? = some fn ∧ PtrCall fn ∧ TyRel dt fn.ty.ret ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    Equiv.Ops.MemF3 μ st1.1 s1.mem ∧
    ArgsRel μ.ι a fn.ty.params vs ∧ PtrArgsPinned a vs ∧
    Equiv.Whole.RelF4.ArgsLiveF4 μ x s1.mem a vs

/-- **F4, per call, pointer arguments into caller blocks**. In the
setting of `equiv_F4_of_ubfree` (`LegCtx`, `UBFreeL`), at every reachable pointer call site
(`PtrCallSite`), Vellvm's call from `st1` (`runVCallAt`) has an observation `oV`, and LLVM2Lean's
call from `s1` (`callL`) agrees with it, returned values (pointers included) related at an extension
of the call-time map `μ` (`CallRet μ dt`).
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4_call_ptr_local_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → UBFreeL m file →
  ∀ (F : FTab) (x : VPos) (μ : MemMap) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue))
    (st1 : FusedS) (g : FnId) (fn : Func) (vs : List Val) (tys : List Ty) (s1 : St),
    PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1 →
    ∃ oV, ObsV (runVCallAt F dt fv a st1) oV ∧ Agree (CallRet μ dt) oV (ObsL (callL m o g vs tys s1))

/-- **F4, per call, pointer arguments into caller blocks, final memory**.
At a reachable pointer call site, if both calls return (`.ret` only, N3), an extension
`μ'` of the call-time map relates the memories after the call (`Bridge.MemRel`) and the returned
values: a write through a pointer into the caller's `alloca` or heap block is visible to the caller,
in the block `μ` already maps.
LLVM2Lean side: llvm2lean 0.4.1 on FVM 0.6.0. -/
def equiv_F4_call_ptr_local_mem_stmt : Prop :=
  ∀ p m file ws o f args, LegCtx p m file ws o f args → UBFreeL m file →
  ∀ (F : FTab) (x : VPos) (μ : MemMap) (dt : dtyp) (fv : dvalue) (a : List (dtyp × dvalue))
    (st1 : FusedS) (g : FnId) (fn : Func) (vs : List Val) (tys : List Ty) (s1 : St),
    PtrCallSite p m ws o F x μ dt fv a st1 g fn vs tys s1 →
    ∀ (sV : FusedS) (v : dvalue) (l : List Event) (w : Val) (s2 : St),
      VEndsAt (runVCallAt F dt fv a st1) sV v →
      callL m o g vs tys s1 = .ret l (.ok (.ret w), s2) →
      ∃ μ' : MemMap, MemMap.Le μ μ' ∧ MemRel μ' sV.1 s2.mem ∧ ValRel μ'.ι dt v w

end Equiv.Whole.FnF4PtrLocal

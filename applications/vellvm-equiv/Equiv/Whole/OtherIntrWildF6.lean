import Equiv.Whole.WalkLibF6
import Equiv.Whole.ProvGe2Defs
import Equiv.Whole.PtrOpStepF6
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.WalkOkF6WildExamples
import Equiv.Whole.OtherIntrStepF6

/-!
# `malloc`/`free` at `wild := true`

`WalkStepF6.OtherIntrStep6 p ws m F genv o true` is F6's code step at a head that calls a Vellvm
intrinsic other than the memory intrinsics (`memIntrName6 n = false`: at F6 `malloc` and `free`), in
the walk at `wild := true`, where locals may hold `inttoptr` results (Vellvm `(a, none)`, LLVM2Lean
`.noprov a …`). F6a's `OtherIntrF6.otherIntrStep6` proves it at
`false`.

## Route

As at F6a, intrinsics do not go through `CodeStep6`: `LibStep6 … P true` →
`WalkLibF6.walkStep6On_of_lib` → `WalkLibF6.otherIntrStep6_of_lib` at `wild := true` (all over
`{wild}` and proved). This file states the per-head obligation
`libStep6_heapW` and derives `otherIntrStep6W` from it.

## What `wild` changes at a `free` head

LLVM2Lean's `Mem.free` of `.noprov a …` is `ok` (a no-op) at `a = 0` and *unsupported*
(`Mem.noprovFree`) otherwise. Vellvm frees whatever heap block starts at `a`, or is UB. The census
lists 3 such programs: `free_noprov`, `prv_free_offset` and
`prv_free_roundtrip`. **In Lean all three are `Bad6`, so they are excused at the head**:
`RunHypF3.ptrOf (a, none) = none` (`VPtr.aid?` reads only `some [aid]`), so a `free` of a wild
pointer with a nonzero address is `GlueF4.BadFree` (`badFree_wild`), which is `Bad4`'s 6th clause,
and `LibStep6` receives `¬ Bad6`. This is the known over-exclusion (`FreeOk`, `noprov`), read on the definitions, not a new premise.
The census lists the 3 as all-premise and tap-limited, so on the definitions the tap's reading of
them is weaker than `BadFree`. So the wild `free` sites that
`libStep6_heapW` has to simulate are only:
* `free` of a wild **zero** address (`inttoptr 0`, Vellvm `(0, none)`): a no-op on both sides
  (`handle_free` compares the address with null; LLVM2Lean's `.noprov 0 …` arm is `.ok m`, whatever
  the stamp). It is not `BadFree` (`not_badFree_wild0`). On the Vellvm side it is already F6a's null
  arm (`FreeSiteF6.FreeNullArg`'s local disjunct: address `0`, provenance not `some [aid]`); what is
  new is LLVM2Lean's side, a possibly stamped `.noprov 0 r sole st` admitted by `LocalsLive6 … true`
  (`PtrRel.noprovWild`), where F6a's `freeNull_sim6` reads `LocalsLive6 … false`.
* every F6a arm (null, poison, `@g`, zero with provenance, local root), now under `InvF6 … true`
  and with `CodeSim6L … true` as the output.
A `malloc` head reads no pointer operand. Its obligation changes only in the invariant's form
(`InvF6`/`LocalsLive6 … true` in and out).

## Premises (each one's discharger)

`InF6` plus the additions listed below. Nothing else; in particular no `NoNoprov`.

| premise | statement | discharged by |
|---------|-----------|---------------|
| `hc`, `hC`, `hp`, `hrun` | `CorrP p m`, `CorrWith ws (lower p) m`, **`InF6 p`** (not `InF6a`), `RunHypF6 p` | glue's context (`GlueF6.equiv_F6_of_parts`) |
| `hprov` | `ProvGe2Defs.ProvGe2 p F` (`malloc`'s `hna`) | `ProvGe2F6.provGe2_reach6` (premise-free), as at F6a |
| `hAS` | `PtrOpStepF6.ArgvSealedOpd p F` (`free`'s zero-with-provenance arm) | `ArgvSealedF6.argvSealed_opd`, as at F6a (`StepPartsF6.stepParts6_of_classes`'s `hAS F`) |
| `hMPS` (`otherIntrStep6W` only) | `MemPtrsCode6 p F true` (locals may hold `inttoptr` results) | the walk's premise at full F6, discharged with the byte layer |

`¬ BadWild` ("address operands get an `aid? = some _`") is not needed separately at a `free`
head: `free`'s operand is not in `F6.headAccessOps`, and `¬ BadFree` already gives
`ptrOf v = some _` at every nonzero address.

## Rule 6

* `badFree_wild` (**instance**, `free_noprov.ll`'s head): a `free` of a local bound to Vellvm's
  `(4096, none)` is `BadFree`, so `¬ Bad6` excludes it;
* `not_badFree_wild0` (**mutation**: the address `0`, i.e. `inttoptr 0`): the same head with
  `(0, none)` is not `BadFree`, so `libStep6_heapW` must simulate it (the no-op arm above);
* the locals at either position are `LocalsLive6 … true` and not `LocalsLive6 … false`
  (`WalkOkF6.WildExamples.localsLive6_wild`/`not_localsLive6_wild`, same `lW a`), so this is the
  `wild := true` invariant's case.

Status: no `sorry` in this file. `libStep6_heapW` is F6a's dispatch (`OtherIntrF6.libStep6_heap`)
over the F6a heap lemmas generalised in place to `{wild}`. On the `free` side, the root arm's
`ArgNoNoprov` at `true` is `FreeLocalF6.argNoNoprov_wild`. On the `malloc` side, the chain is
`PlaceF6.malloc_eq_vellvm`, `HeapF6.lockF6_malloc`/`memF6_malloc`,
`HeapF6Step.localsLive6_add_heap_extend` and `HeapF6Sites.mallocSite_core6`/`mallocCall_sim6`. The
result's pairing clause is `WildPairsF6.wildPair_alloc` through `WildPairsF6.EnvRel6.push`.
`otherIntrStep6W` and the rule-6 lemmas are proved.

At a standard request map: `freeHeadArm6WRq` is
the `free` arm at `wild := true`, any `Rq` with `F6.RqStd Rq`, default `Ad`/`Bx`, and
`hrun : RunHypF6X Adm p` for any `Adm` (likewise `libStep6_heapWRq`/`otherIntrStep6WRq`), which assemble the class
through `OtherIntrF6.libStep6_other_of_arms`/`otherIntrStep6_of_arms` (see `OtherIntrStepF6`'s
module doc). `libStep6_heapW`/`otherIntrStep6W` keep their statements as the `Rq6` instances; the
premise table above is theirs.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Corr (CorrP CorrWith FnWit)
open Equiv.Whole.RunHypF3 (VPos VFrm VInstrT VTermT EvalTo FTab)
open Equiv.Whole.ProvGe2Defs (ProvGe2)
open Equiv.Whole.F6 (RunHypF6)
open Equiv.Whole.WalkStepF6 (OtherIntrStep6 memIntrName6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OtherIntrWildF6

open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (VDef VBlock)
open Equiv.Whole.RunHypF3 (SegAt)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.OtherIntrF6

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The `free` arm at a standard request map and any address relation with a carry**
(`FreeHeadArm6 … true (Rq := Rq) (Ad := Ad) (Bx := Bx)`): `OtherIntrF6.freeHeadArm6RqAdW` at
`wild := true` (the one copy of the `free` arm), with `Ad` carried through `RelF6.AdCarry Ad E New`
(`HeapF6Sites.freeCall_sim6` by `memF6_free`; the zero-address read by
`FreeZeroAddrF6.addr?_zeroAd`). `hBx`: off a `malloc` head the excuse `Bx` implies `Bad6` (a `free`
head is not one, `FreeSiteF6.headMalloc_of_free`), which the glob and root arms read (`BadFree`).
`hZ`: the zero-address arm's freed allocation is outside `E` (`FreeSiteF6.FreeZeroOk`; at the
default, `freeZeroOk_of_sealed` from `hAS`). `freeHeadArm6WRq` is the instance at the defaults. -/
theorem freeHeadArm6WRqAd {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x → ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F E Bx) :
    FreeHeadArm6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  freeHeadArm6RqAdW p ws m F genv o hc hC hp hrun hRqS hBx hZ

/-- **The `free` arm at `wild := true` and a standard request map** (`OtherIntrF6.FreeHeadArm6 … true
(Rq := Rq)` with `F6.RqStd Rq`, default `Ad`/`Bx`): the module docstring's `free` arms (F6a's five,
under `InvF6 … true`, and the wild zero address). A wild nonzero `free` is `BadFree`, hence excused
by the `¬ Bad6` that `LibStep6` passes in. `RqStd` gives `Rq x = Rq6 x = []`. `hrun` is
`RunHypF6X Adm p` at any `Adm` (clause 1 is not read). -/
theorem freeHeadArm6WRq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : Equiv.Whole.F6.RqStd Rq) :
    FreeHeadArm6 p ws m F genv o true (Rq := Rq) :=
  freeHeadArm6WRqAd p ws m F genv o hc hC hp hrun hRqS (fun _ _ h => h)
    (FreeSiteF6.freeZeroOk_of_sealed p F hAS _)

/-- **The per-head obligation at `malloc`/`free`, at `wild := true` and a standard request map**
(`WalkLibF6.LibStep6 … true (Rq := Rq)` at the class of `OtherIntrStep6`, with `F6.RqStd Rq`):
`OtherIntrF6.libStep6_other_of_arms` with `freeHeadArm6WRq` and the `malloc` arm as the named
hypothesis `hMal : MallocArm6 … true (Rq := Rq)`. `libStep6_heapW` is the instance at `Rq6`. -/
theorem libStep6_heapWRq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hMal : MallocArm6 p ws m F genv o true (Rq := Rq)) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) true (Rq := Rq) :=
  libStep6_other_of_arms p ws m F genv o hp hMal (freeHeadArm6WRq p ws m F genv o hc hC hp hrun hAS hRqS)

/-- **The per-head obligation at `malloc`/`free`, at `wild := true`** (`WalkLibF6.LibStep6` at the
class of `OtherIntrStep6`): `libStep6_heapWRq` at `Rq6` (`F6.rqStd_rq6`), with the `malloc` arm
`OtherIntrF6.mallocArm6` at `wild := true`. -/
theorem libStep6_heapW (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hprov : ProvGe2 p F)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) true :=
  libStep6_heapWRq p ws m F genv o hc hC hp hrun hAS Equiv.Whole.F6.rqStd_rq6
    (mallocArm6 p ws m F genv o hC hp hprov)

/-- **`OtherIntrStep6` at `wild := true` and a standard request map**, given the `malloc` arm at
`Rq`: `OtherIntrF6.otherIntrStep6_of_arms` with `freeHeadArm6WRq`. -/
theorem otherIntrStep6WRq {Rq : VPos → List Req6} (hc : CorrP p m)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hMal : MallocArm6 p ws m F genv o true (Rq := Rq)) :
    OtherIntrStep6 p ws m F genv o true (Rq := Rq) :=
  otherIntrStep6_of_arms p ws m F genv o hc hC hp hrun hMPS hMal
    (freeHeadArm6WRq p ws m F genv o hc hC hp hrun hAS hRqS)

/-- **The `otherIntr` class wrapper at `{Rq}{Ad}{Bx}`** (`StepParts6F`'s `otherIntr` field
shape): `OtherIntrStep6 … true (Rq := Rq) (Ad := Ad) (Bx := Bx)` at any `Ad` with an
`AdCarry Ad E New` instance and any `Bx`, from `RunHypF6X Adm p`, `F6.RqStd Rq`, the free arm's two
obligations `hBx`/`hZ` (as `freeHeadArm6WRqAd`) and the `malloc` arm as the named hypothesis `hMal`
(`RqStd` says nothing at a `malloc` head). `otherIntrStep6W` keeps its statement; at the defaults
this wrapper gives it with `hMal := mallocArm6`, `hBx := fun _ _ h => h` and
`hZ := freeZeroOk_of_sealed` (`RqStdExamples`). On the relocation route the instance is
`OtherIntrFreeAA.otherIntrStep6AA_ofZ`. -/
theorem otherIntrStep6W_rq {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {E : N → Prop} {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : VPos → Prop} (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true) (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : FreeSiteF6.FreeZeroOk p F E Bx)
    (hMal : MallocArm6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    OtherIntrStep6 p ws m F genv o true (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  otherIntrStep6_of_arms p ws m F genv o hc hC hp hrun hMPS hMal
    (@freeHeadArm6WRqAd p ws m F genv o Rq hc hC hp Adm hrun Ad E New _ Bx hRqS hBx hZ)

/-- **`OtherIntrStep6` at `wild := true`** (G4's `otherIntr` class): `libStep6_heapW` through
`WalkLibF6.otherIntrStep6_of_lib` at `wild := true`. -/
theorem otherIntrStep6W (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true) (hprov : ProvGe2 p F)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    OtherIntrStep6 p ws m F genv o true :=
  Equiv.Whole.WalkLibF6.otherIntrStep6_of_lib p ws m F genv o hC hc hp hrun hMPS
    (libStep6_heapW p ws m F genv o hc hC hp hrun hprov hAS)

end

/-! ## Rule 6 -/

section Examples
open Equiv.Whole.WalkOkF6.LeafExamples (xp)
open Equiv.Whole.WalkOkF6.WildExamples (vW lW)

/-- `call void @free(ptr %p)`, `free_noprov.ll`'s second instruction. -/
def freeI : VInstrT :=
  ((IVoid 0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "free"))))
    [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local xp)), [])] [] []), [])

/-- The block's terminator (`free_noprov.ll` returns `i32 0`; the terminator plays no part here). -/
def retT : VTermT :=
  ((IVoid 1, TERM_Ret_void), [])

/-- A position at `free(%p)` with `%p` bound to Vellvm's `(a, none)` (`%p = inttoptr i64 a to ptr`):
`free_noprov.ll` at `a = 4096`. -/
def xF (a : Z) : VPos :=
  ⟨⟨Maps.empty, none, .Name (string% "b0"), [freeI], retT⟩, [],
    (initial_state, ((⟨lW a, none, none⟩, []), RM.empty)), fun _ => none⟩

theorem headFree_xF (a : Z) :
    GlueF4.headFree (xF a) = some (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local xp)) := by
  have hF : GlueF4.isFreeExp (.EXP_Ident (.ID_Global (.Name (string% "free")))) = true := by
    decide +kernel
  simp only [GlueF4.headFree, xF, freeI, hF, ite_true]

theorem evalTo_xF (a : Z) (F : FTab) :
    EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Local xp)) (xF a).st (vW a) :=
  fun r _ k => VRun_atom r _ _ k _ _ (by
    simp [atomVal, xF, lW, locals, Equiv.Sim.RMLaw.lookup_add_eq])

/-- **Instance** (`free_noprov.ll`'s head): the `free` of the wild `(4096, none)` is `BadFree`, so
`¬ Bad6` excludes it and `libStep6_heapW` does not simulate it. -/
theorem badFree_wild (F : FTab) : GlueF4.BadFree F (xF (Z.ofInt 4096)) :=
  ⟨_, _, vW (Z.ofInt 4096), Z.ofInt 4096, headFree_xF _, evalTo_xF _ F, ⟨_, rfl, rfl⟩,
    by decide, by
      rintro ⟨aid, h, -⟩
      simp [Equiv.Whole.RunHypF3.ptrOf, vW, Equiv.Bridge.VPtr.aid?] at h⟩

/-- **Mutation** (the address `0`, `inttoptr 0`): the same head with `(0, none)` is not `BadFree`,
so it is in scope at `wild := true` (a no-op on both sides). -/
theorem not_badFree_wild0 (F : FTab) : ¬ GlueF4.BadFree F (xF (Z.ofInt 0)) := by
  rintro ⟨t, e, v, addr, hh, he, ⟨a', hv, ha⟩, h0, -⟩
  rw [headFree_xF] at hh
  simp only [Option.some.injEq, Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have hv' := Equiv.Whole.RunHypF3Reach.EvalTo.det he (evalTo_xF _ F)
  subst hv'
  simp only [vW, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hv
  subst hv ha
  exact h0 (by decide)

/-- **The positions are the `wild := true` case**: `xF a`'s locals are `LocalsLive6 … true` (with
LLVM2Lean's `%p` a `noprov` pointer) and not `LocalsLive6 … false` (`WildExamples`). -/
theorem xF_locals_wild (a : Z) (b : BitVec 64) (st : Option LLVM2Lean.IR.I2PStamp) :
    locals (xF a).st = lW a ∧
      Equiv.Whole.WalkOkF6.LocalsLive6 Equiv.Whole.WalkOkF6.LeafExamples.μH
        Equiv.Whole.WalkOkF6.LeafExamples.sH.mem none (lW a)
        (Equiv.Whole.WalkOkF6.WildExamples.ρW b st) true ∧
      ¬ Equiv.Whole.WalkOkF6.LocalsLive6 Equiv.Whole.WalkOkF6.LeafExamples.μH
        Equiv.Whole.WalkOkF6.LeafExamples.sH.mem none (lW a) #[] :=
  ⟨rfl, Equiv.Whole.WalkOkF6.WildExamples.localsLive6_wild a b st,
    Equiv.Whole.WalkOkF6.WildExamples.not_localsLive6_wild a⟩

end Examples

end Equiv.Whole.OtherIntrWildF6

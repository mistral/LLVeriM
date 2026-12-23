import Equiv.Whole.GlueF6Full
import Equiv.Whole.OpStepWildF6
import Equiv.Whole.MemIntrF6W
import Equiv.Whole.OtherIntrWildF6
import Equiv.Whole.CallStepWildF6
import Equiv.Whole.TermStepF6RetW
import Equiv.Whole.MemPtrsCodeF6W
import Equiv.Whole.StoreNoBVF6W
import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.ArgvSealedMemF6
import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Sim.LdStStepW6
import Equiv.Whole.GepSimWildF6
import Equiv.Whole.GlueF6GeneralAssembly

/-!
# `StepParts6F` from the full-F6 class lemmas (assembly)

`stepParts6F_of_F6W` assembles `GlueF6Full.StepParts6F` from the
`wild := true` class lemmas, with no hypothesis beyond `InF6`, `CorrP`, `CorrWith` and
`F6.RunHypF6` (clause 7, `NoInboundsWild`).
`load`/`store` are `LdStStepW6.loadStep6W`/`storeStep6W` and `storeSim6W`.
`op`'s gep arm (G5) is `GepSimWildF6.gepSimW6_of_F6`, which takes `RunHypF6`.

**The full-F6 headline** `equiv_F6F : F6Full.equiv_F6F_stmt` (the statement of F6Full.lean,
not restated) is `GlueF6Full.equiv_F6F_of_parts` with: the entry parts of
`GlueF6GeneralAssembly.equiv_F6a_general` (every leaf proved: `entryOf_scopedP`, `entryMain0_scopedN`,
`entryArgc_scopedN` at `partsN lRet6_leaf`, `memF6InitMain0/Argc_of_leaves`, `globInitPtr6_of_F6`),
the oracle statements of `GlueF6OracleParts`, and `stepParts6F_of_F6W` for `hS`. It has no premise.
Its axioms are propext, Classical.choice, Quot.sound. `TermF5EdgeSlot.term_jump_slots5` discharges
the `sorryAx` from `TermStepF6.termStep6`'s jump arm.

Also discharged: `ptrOp` (`PtrOpI2PSimF6.ptrOpStep6W'`, G1 + G6) and `PutsArgv6 p F`
(`GlueF6Argv.putsArgv6_of_F6`, which is `wild`-free). The entry fact `EntrySealedP p` comes from
`MemF6InitF6Ext6.entrySealedP_of_inF6`.
-/

namespace Equiv.Whole.GlueF6FullParts

open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR

/-- **`StepParts6F` at every full-F6 program**, from the `wild := true` class lemmas (module
docstring). -/
theorem stepParts6F_of_F6W {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m := by
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  have hMPS : ∀ F, Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true := fun F =>
    Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrun F
  have hSBR : ∀ F genv o, Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true :=
    fun F genv o => Equiv.Whole.StoreNoBVF6W.storeNoBVR6_true_of_inF6 hC hp F genv o
  have hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F := fun _ =>
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hrun.2.2.2.1
  have hPA : ∀ F, Equiv.Whole.PutsStrF6.PutsArgv6 p F := fun _ =>
    Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hC hp hS0 hrun.2.2.2.1
  refine
    { op := fun F genv o _ => ?_, ptrOp := fun F genv o _ => ?_, alloca := fun F genv o _ => ?_,
      load := fun F genv o _ => ?_, store := fun F genv o _ => ?_, memIntr := fun F genv o _ => ?_,
      otherIntr := fun F genv o _ => ?_, callStep := fun F genv o _ => ?_,
      termStep := fun F genv o _ => ?_ }
  · exact Equiv.Whole.OpStepWildF6.opStep6W p ws m F genv o hC hc hp hrun (hMPS F) (hSBR F genv o)
      (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6 p ws m F genv o hC hc hp hrun)
  · exact Equiv.Whole.PtrOpI2PSimF6.ptrOpStep6W' p ws m F genv o hC hc hp hrun (hAS F) (hMPS F)
      (hSBR F genv o)
  · exact Equiv.Whole.OpStepWildF6.allocaStep6W p ws m F genv o hC hc hp hrun (hMPS F)
      (hSBR F genv o)
  · exact Equiv.Sim.LdStStepW6.loadStep6W p ws m F genv o hC hc hp hrun
      (Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hp hS0 hrun.2.2.2.1) (hMPS F) (hSBR F genv o)
  · exact Equiv.Sim.LdStStepW6.storeStep6W p ws m F genv o hC hc hp hrun (hAS F) (hMPS F)
      (hSBR F genv o)
  · exact Equiv.Whole.MemIntrF6.memIntrStep6W p ws m F genv o hc hC hp hrun (hMPS F)
  · exact Equiv.Whole.OtherIntrWildF6.otherIntrStep6W p ws m F genv o hc hC hp hrun (hMPS F)
      (fun x hx => Equiv.Whole.ProvGe2F6.provGe2_reach6 p F x hx) (hAS F)
  · exact Equiv.Whole.CallStepWildF6.callStep6W p ws m F genv o hC hp (hPA F)
  · exact Equiv.Whole.CallStepWildF6.termStep6W p ws m F genv o hC hp
      (Equiv.Whole.TermStepF6RetW.retProd6W p ws m F genv o hC hp)

/-! ## `StepParts6F` at `{Rq}{Ad}{Bx}`

`stepParts6F_of_rq` assembles `StepParts6F p ws m Rq Ad Bx` from the classes' `_rq` wrappers at
`RunHypF6X Adm p`, a standard request map (`F6.RqStd Rq`), an address agreement with an `AdCarry Ad E New`
instance, and a per-function excuse `Bx : FTab → VPos → Prop`. Each wrapper is applied at `Bx F`.
The assembly uses:
* `op`: `OpStepWildF6.opStep6W_rq` with the gep arm `GepSimWildF6.gepSimW6_of_F6_rq`;
* `ptrOp`: `PtrOpI2PSimF6.ptrOpStep6W'_hd`, from the head form
  `hAS : ∀ F, AARelocSink.ExemptHeadOpd E p F`, which is L4's interface.
  At the defaults it is `exemptHeadOpd_of_exemptSealed` of `ArgvSealedOpd`. On AA (`E = ArgvAid ∨ R`) it
  is `AARelocSink.exemptHeadOpd_AA`. `ExemptSealedOpd (ArgvAid ∨ R)` would not hold there, because it
  does not follow from `NoRelocObs`. The sealed form survives as the corollary
  `stepParts6F_of_rq_sealed`;
* `memIntr`: `MemIntrF6.memIntrStep6W_rq`;
* `termStep`: `CallStepWildF6.termStep6W_rq` with `TermStepF6RetW.retProd6WRq`;
* `otherIntr`: `OtherIntrWildF6.otherIntrStep6W_rq`, from its named premises `hBx`, `hZ`
  (`FreeZeroOk p F E (Bx F)`) and `hMal` (the `malloc` arm `MallocArm6` at `Bx F`), which the route
  supplies: `freeZeroOk_of_sealed`/`mallocArm6` at the defaults, `freeZeroOk_AA`/`mallocArm6AA` on AA;
* `callStep`: `CallStepWildF6.callStep6W_of`: the call of a definition is `callDef6WRq` (any `Bx`),
  and the `puts`/`putchar` arms are hypotheses `hPuts`/`hPutchar` at `Bx F` until their `Bx` lift.
  At the defaults they are `callPuts6W`/`callPutchar6W`.

* `load`/`store`: `LdStStepW6.loadStep6W_X`/`storeStep6W_X`. The load takes the head-local
  fragment premise `hFH : LoadFragHead E p F` (default: `loadFragHead_of_argvSealedMem`; AA:
  `loadFragHead_AA`). The store's `ArgvSealedOpd p F` is the default exemption and comes from `hrun`
  (`argvSealedOpd_of_F6`). `StoreNoBVR6` at `Ad`, which op/ptrOp/load/store take, is
  `storeNoBVR6W_of_inF6` at `{Ad}`.

* `alloca`: `OpStepWildF6.allocaStep6W_rq`, from its three premises at `Bx F`: `hBxA`
  (`Bx F` contains `BadPlaceAlloca F`), `hplace` (`place` at a `PlaceOk` address on a `MemF6 … Ad`
  memory) and `hNew` (the new stack block meets the carry's `New`). At the defaults they are
  `bad6_of_badPlaceAlloca`, `AllocaF6.place_alloca` and the address equation; on AA they come from
  `AllocaF6AA`.

Every class is wired; the per-route premises are the named ones above.

**The per-head log guard**. The four link-derived premises are `hAS` (`ExemptHeadOpd`), `hFH` (`LoadFragHead`),
`hZ` (`FreeZeroOk`) and `PutsScanOk` inside `hPuts`. Each one asks its condition only at a reached
head `x` that also satisfies `hLC : AALogClosed.LogClosedAt (lower p) x`, which is the binder right
after `Reach6 p F x`. So the premises are weaker. The wrappers here only pass them through, so no
statement here changes text. The guard is discharged at the class sites, from the `Mid6`/`CodeStep6`
facts `LocalsInLogG (lower p) x (argvOf d)` and `MemInLogG (lower p) x` at the same `x`, through
`logClosedAt_of`/`logClosedAt_of_pair`:
* the op `_hd` arms (`PtrOpI2PProofF6`, `PtrOpPtrToIntW6`, `PtrOpStepF6`);
* `LdStW6Load.loadSim6Wild_X`;
* `FreeSiteF6.freeZeroProv_sim6E`;
* `CallLibF6.callPuts6_scan`.

The default discharges (`exemptHeadOpd_of_exemptSealed`, `loadFragHead_of_argvSealedMem`,
`freeZeroOk_of_sealed`) ignore `hLC`. The default `example` below is therefore unchanged.
`stepParts6F_of_F6W` is the default instance (`RunHypF6`, `Rq6`, `AddrAgreeNoArgv`, `Bad6`), with the
default class lemmas for the hypotheses. -/

section RqWire

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`StepParts6FAt` at one table `F`, at `{Rq}{Ad}{Bx}`**, from the
`_rq`/`_hd` wrappers of all nine classes. Every route premise is asked only at `F`: `hAS` (ptrOp,
`ExemptHeadOpd E p F`), `hBxA`, `hplace` and `hNew` (alloca; `hplace` does not mention `F`), `hFH`
(load), `hBx`, `hZ` and `hMal` (otherIntr), and `hPuts`/`hPutchar` (call). `hrun`, `hRqN` and the
`AdCarry` instance are shared by every class. `stepParts6F_of_rq` is this at every `F`. -/
theorem stepParts6F_of_rq_at {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.FTab → Equiv.Whole.RunHypF3.VPos → Prop}
    (F : Equiv.Whole.RunHypF3.FTab)
    (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    (hBxA : ∀ x, Equiv.Whole.AllocaSimGlueF6.BadPlaceAlloca F x → Bx F x)
    (hplace : ∀ {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem} {size align : Nat}
      {c : Int}, Equiv.Whole.RelF6.MemF6 μ σ mem true Ad → Equiv.Whole.F6.PlaceOk σ size align c →
      mem.place .alive size align c.toNat = some c.toNat)
    (hNew : ∀ (x : Equiv.Whole.RunHypF3.VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ∀ (size align : Nat) (cA : Int) (base : Z) (k' : BlockMeta),
      Equiv.Whole.F6.PlaceOk x.st.1 size align cA → base.toInt = cA →
      k'.addr = BitVec.ofInt 64 cA → k'.size = size → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) base k')
    (hFH : Equiv.Sim.InstrF6LoadArgv.LoadFragHead E p F)
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : Equiv.Whole.FreeSiteF6.FreeZeroOk p F E (Bx F))
    (hMal : ∀ genv o, Equiv.Whole.OtherIntrF6.MallocArm6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPuts : ∀ genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPutchar : ∀ genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq)
      (Ad := Ad) (Bx := Bx F)) :
    Equiv.Whole.GlueF6Full.StepParts6FAt p ws m F (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  have hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true :=
    Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W hp hrun.2.2.2.1 F
  have hSBR : ∀ genv o, Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq)
      (Ad := Ad) := fun genv o =>
    Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_of_inF6 (Rq := Rq) (Ad := Ad) hC hp F genv o true
  have hASt : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F :=
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp
      (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc) hrun.2.2.2.1
  refine
    { op := fun genv o _ => ?_, ptrOp := fun genv o _ => ?_, alloca := fun genv o _ => ?_,
      load := fun genv o _ => ?_, store := fun genv o _ => ?_, memIntr := fun genv o _ => ?_,
      otherIntr := fun genv o _ => ?_, callStep := fun genv o _ => ?_,
      termStep := fun genv o _ => ?_ }
  · exact Equiv.Whole.OpStepWildF6.opStep6W_rq p ws m F genv o hC hc hp hrun hRqN (Bx := Bx F)
      hMPS (hSBR genv o)
      (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hc hp hrun hRqN)
  · exact Equiv.Whole.PtrOpI2PSimF6.ptrOpStep6W'_hd p ws m F genv o hC hc hp hrun hRqN hAS
      (Bx := Bx F) hMPS (hSBR genv o)
  · exact Equiv.Whole.OpStepWildF6.allocaStep6W_rq p ws m F genv o hC hc hp hrun hRqN (Bx := Bx F)
      hMPS (hSBR genv o) hBxA hplace hNew
  · exact Equiv.Sim.LdStStepW6.loadStep6W_X p ws m F genv o hC hc hp hrun hRqN hFH (Bx := Bx F)
      hMPS (hSBR genv o)
  · exact Equiv.Sim.LdStStepW6.storeStep6W_X p ws m F genv o hC hc hp hrun hASt hRqN
      (Bx := Bx F) hMPS (hSBR genv o)
  · exact Equiv.Whole.MemIntrF6.memIntrStep6W_rq p ws m F genv o hc hC hp hrun hRqN (Bx := Bx F)
      hMPS
  · exact Equiv.Whole.OtherIntrWildF6.otherIntrStep6W_rq p ws m F genv o (Bx := Bx F) hc hC hp hrun
      hMPS hRqN hBx hZ (hMal genv o)
  · exact Equiv.Whole.CallStepWildF6.callStep6W_of p ws m F genv o hC hp hRqN (Bx := Bx F)
      (hPuts genv o) (hPutchar genv o)
  · exact Equiv.Whole.CallStepWildF6.termStep6W_rq p ws m F genv o hC hp hRqN (Bx := Bx F)
      (Equiv.Whole.TermStepF6RetW.retProd6WRq p ws m F genv o hC hp)

/-- **`StepParts6F` at `{Rq}{Ad}{Bx}`** from the merged `_rq`/`_hd` wrappers of all nine classes, with
each wrapper's route-specific premises named (section docstring). The per-route premises are:
`hAS` (ptrOp, `ExemptHeadOpd E`), `hBxA`, `hplace` and `hNew` (alloca), `hFH` (load), `hBx`, `hZ` and
`hMal` (otherIntr), and `hPuts`/`hPutchar` (call). `hrun`, `hRqN` and the `AdCarry` instance are shared
by every class. It is `stepParts6F_of_rq_at` at every `F`, through `GlueF6Full.stepParts6F_iff_at`. -/
theorem stepParts6F_of_rq {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.FTab → Equiv.Whole.RunHypF3.VPos → Prop}
    (hAS : ∀ F, Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    (hBxA : ∀ F x, Equiv.Whole.AllocaSimGlueF6.BadPlaceAlloca F x → Bx F x)
    (hplace : ∀ {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem} {size align : Nat}
      {c : Int}, Equiv.Whole.RelF6.MemF6 μ σ mem true Ad → Equiv.Whole.F6.PlaceOk σ size align c →
      mem.place .alive size align c.toNat = some c.toNat)
    (hNew : ∀ F (x : Equiv.Whole.RunHypF3.VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ∀ (size align : Nat) (cA : Int) (base : Z) (k' : BlockMeta),
      Equiv.Whole.F6.PlaceOk x.st.1 size align cA → base.toInt = cA →
      k'.addr = BitVec.ofInt 64 cA → k'.size = size → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) base k')
    (hFH : ∀ F, Equiv.Sim.InstrF6LoadArgv.LoadFragHead E p F)
    (hBx : ∀ F x, GlueF4.headMalloc x = none → ¬ Bx F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : ∀ F, Equiv.Whole.FreeSiteF6.FreeZeroOk p F E (Bx F))
    (hMal : ∀ F genv o, Equiv.Whole.OtherIntrF6.MallocArm6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPuts : ∀ F genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPutchar : ∀ F genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq)
      (Ad := Ad) (Bx := Bx F)) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  Equiv.Whole.GlueF6Full.stepParts6F_iff_at.mpr fun F =>
    stepParts6F_of_rq_at hp hc hC hrun hRqN F (hAS F) (hBxA F) hplace (hNew F) (hFH F) (hBx F) (hZ F)
      (hMal F) (hPuts F) (hPutchar F)

/-- **`stepParts6F_of_rq` from the sealed exemption** `ExemptSealedOpd E` (the form before the head
switch), through `PtrOpStepF6.exemptHeadOpd_of_exemptSealed`. The other premises are as in
`stepParts6F_of_rq`. -/
theorem stepParts6F_of_rq_sealed {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : Equiv.Whole.RunHypF3.FTab → Equiv.Whole.RunHypF3.VPos → Prop}
    (hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ExemptSealedOpd E p F)
    (hBxA : ∀ F x, Equiv.Whole.AllocaSimGlueF6.BadPlaceAlloca F x → Bx F x)
    (hplace : ∀ {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {mem : Mem} {size align : Nat}
      {c : Int}, Equiv.Whole.RelF6.MemF6 μ σ mem true Ad → Equiv.Whole.F6.PlaceOk σ size align c →
      mem.place .alive size align c.toNat = some c.toNat)
    (hNew : ∀ F (x : Equiv.Whole.RunHypF3.VPos) (id : Vellvm.Syntax.LLVMAst.raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ∀ (size align : Nat) (cA : Int) (base : Z) (k' : BlockMeta),
      Equiv.Whole.F6.PlaceOk x.st.1 size align cA → base.toInt = cA →
      k'.addr = BitVec.ofInt 64 cA → k'.size = size → k'.kind = .stack →
      New (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) base k')
    (hFH : ∀ F, Equiv.Sim.InstrF6LoadArgv.LoadFragHead E p F)
    (hBx : ∀ F x, GlueF4.headMalloc x = none → ¬ Bx F x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x)
    (hZ : ∀ F, Equiv.Whole.FreeSiteF6.FreeZeroOk p F E (Bx F))
    (hMal : ∀ F genv o, Equiv.Whole.OtherIntrF6.MallocArm6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPuts : ∀ F genv o, Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o true (Rq := Rq) (Ad := Ad)
      (Bx := Bx F))
    (hPutchar : ∀ F genv o, Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o true (Rq := Rq)
      (Ad := Ad) (Bx := Bx F)) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  stepParts6F_of_rq hp hc hC hrun hRqN
    (fun F => Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed (hAS F))
    hBxA hplace hNew hFH hBx hZ hMal hPuts hPutchar

/-- `stepParts6F_of_rq` at the defaults: `RunHypF6` (`RunHypF6X` at `AddrAdmissible p`), `Rq6`,
`AddrAgreeNoArgv` (instance `adCarry_default`, `E := ArgvAid`) and `Bad6`, with the default class
lemmas for the hypotheses. Same statement as `stepParts6F_of_F6W`. -/
example {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p) :
    Equiv.Whole.GlueF6Full.StepParts6F p ws m :=
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  have hMPS : ∀ F, Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true := fun F =>
    Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrun F
  have hSBR : ∀ F genv o, Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true :=
    fun F genv o => Equiv.Whole.StoreNoBVF6W.storeNoBVR6_true_of_inF6 hC hp F genv o
  have hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F := fun _ =>
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hrun.2.2.2.1
  stepParts6F_of_rq hp hc hC hrun Equiv.Whole.F6.rqStd_rq6
    (fun F => Equiv.Whole.PtrOpStepF6.exemptHeadOpd_of_exemptSealed (hAS F))
    (fun _ _ h => Equiv.Whole.AllocaSimGlueF6.bad6_of_badPlaceAlloca h)
    (fun hM hok => Equiv.Whole.AllocaF6.place_alloca hM hok)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbase hka _ _ _ => by rw [hka, hbase])
    (fun _ => Equiv.Sim.InstrF6LoadArgv.loadFragHead_of_argvSealedMem
      (Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hp hS0 hrun.2.2.2.1))
    (fun _ _ _ h => h) (fun F => Equiv.Whole.FreeSiteF6.freeZeroOk_of_sealed p F (hAS F) _)
    (fun F genv o => Equiv.Whole.OtherIntrF6.mallocArm6 p ws m F genv o hC hp
      (fun x hx => Equiv.Whole.ProvGe2F6.provGe2_reach6 p F x hx))
    (fun F genv o => Equiv.Whole.CallStepWildF6.callPuts6W p ws m F genv o hC hp
      (Equiv.Whole.GlueF6Argv.putsArgv6_of_F6 hC hp hS0 hrun.2.2.2.1))
    (fun F genv o => Equiv.Whole.CallStepWildF6.callPutchar6W p ws m F genv o hC hp)

end RqWire

/-- **The full-F6 block lock** from the same premises, through `blockLockF6F_of_parts`. -/
theorem blockLock6F_of_F6W {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p) :
    Equiv.Whole.GlueF6.BlockLock6 p ws m true :=
  Equiv.Whole.GlueF6Full.blockLockF6F_of_parts p ws m hC (stepParts6F_of_F6W hp hc hC hrun)

open Equiv.Whole.GlueF6GeneralAssembly in
/-- **`equiv_F6F`: the full-F6 headline** (`F6Full.equiv_F6F_stmt`, with `inttoptr`), from
`equiv_F6F_of_parts` at the general entry leaves and `stepParts6F_of_F6W` (module docstring).
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F6F : Equiv.Whole.F6Full.equiv_F6F_stmt :=
  let L : GeneralLeaves :=
    ⟨lRet6_leaf, back0_leaf, backA_leaf, noPad_leaf, noTail_leaf, null0_leaf, nullA_leaf⟩
  let hG := partsN L.lRet
  Equiv.Whole.GlueF6Full.equiv_F6F_of_parts
    (fun p m hp hc ha => Equiv.Whole.EntryF6Ptr.entryOf_scopedP hG.vEntry p m trivial hp hc ha)
    (fun p m hp hc ha => Equiv.Whole.GlueF6General.entryMain0_scopedN hG
      (fun p m hp hc => memF6InitMain0_of_leaves L p m hp hc
        (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)) p m trivial hp hc ha)
    (fun p m file hp hc ha hf => Equiv.Whole.GlueF6General.entryArgc_scopedN hG
      (fun p m hp hc => memF6InitArgc_of_leaves L p m hp hc
        (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)) p m file trivial hp hc ha hf)
    Equiv.Whole.GlueF6OracleParts.libOk6Stmt Equiv.Whole.GlueF6OracleParts.tickInit6Stmt
    Equiv.Whole.GlueF6OracleParts.tickSetup6Stmt
    (fun p ws m hp hc hcw hr => stepParts6F_of_F6W hp hc hcw hr)

end Equiv.Whole.GlueF6FullParts

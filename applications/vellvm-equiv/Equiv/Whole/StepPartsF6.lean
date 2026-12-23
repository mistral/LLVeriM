import Equiv.Whole.GlueF6
import Equiv.Whole.RelF6Live
import Equiv.Whole.OpSimF6
import Equiv.Whole.PtrOpStepF6
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.MemIntrLib6
import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.CallDefF6
import Equiv.Whole.CallDefF6RetProof
import Equiv.Whole.CalleeEntryF6
import Equiv.Whole.CallDefF6Wire
import Equiv.Whole.CallLibF6
import Equiv.Whole.ProvGe2Defs
import Equiv.Whole.TermStepF6Ret
import Equiv.Whole.MemPtrsStepF6
import Equiv.Sim.InstrF6StoreNoBV
import Equiv.Sim.InstrF6StoreSerFrag
import Equiv.Sim.LdStW6Load

/-!
# `StepParts6` from the class lemmas

`GlueF6.StepParts6` (the WalkStep6/CallStep6/TermStep6 parts that `blockLockF6_of_parts` consumes)
assembled from the class lemmas at one program `p`, over F6a (`InF6 p`, `noIntToPtr p`):

| field | lemma |
|---|---|
| `op` | `OpSimF6.opStep6'` |
| `ptrOp` | `PtrOpStepF6.ptrOpStep6'` (`hi2p` from F6a) |
| `alloca` | `OpSimF6.allocaStep6'` |
| `load` | `InstrF6Mem.loadStep6` |
| `store` | `InstrF6Mem.storeStep6` |
| `memIntr` | `MemIntrF6.memIntrStep6` |
| `otherIntr` | `OtherIntrF6.otherIntrStep6` |
| `callDef` | `CallDefF6.callDef6_closed` (`callDef6` with `calleeEntry6`, `callDef6Resume`) |
| `callPuts`/`callPutchar` | `CallLibF6.callPuts6`/`callPutchar6` |
| `retProd` | `TermStepF6Ret.retProd6` |

**Named premises** (the theorem's hypotheses; each is a fact about reached positions, `Reach6`/`R_F6`,
with its glue discharger named in its definition's docstring):
* `hMPS : ∀ F, MemPtrsCode6 p F`: `MemPtrsStepF6.memPtrsLive6_step'`.
* `hSBR : ∀ F genv o, StoreNoBVR6 p ws m F genv o`: `InstrF6StoreNoBV.storeNoBVAt_of_rel`.
* `hAS : ∀ F, ArgvSealedOpd p F` (in `PtrOpStepF6`'s and `InstrF6Mem`'s identical forms):
  `ArgvSealedF6.argvSealed_opd`. `PtrOpStepF6`'s form goes to `ptrOpStep6'` and to
  `otherIntrStep6` (`free`'s zero-address arm `FreeSiteF6.freeZeroProv_sim6`).
* `hASM : ∀ F, InstrF6LoadArgv.ArgvSealedMem p F`: a load operand's aids own no byte carrying an
  `argv` id, for `loadSim6`'s pre (c): `ArgvSealedMemF6.argvSealed_mem`, whose conclusion is
  `ArgvSealedMem`'s body verbatim; it uses `ArgvSealedF6.argvSealed_reach6` internally.
* `hPA : ∀ F, PutsArgv6 p F`: `ArgvSealedF6.argvSealed_reach6`.
* `hprov : ∀ F, ProvGe2 p F`: `provGe2_reach6`.
* `hlive : LivePtr4AccessMemF6` (memintr's `LivePtr4` at head-access operands).
* `hSF : InstrF6Store.SerFragFacing`: a closed fact about `ser_ok`'s two serialisations (a Vellvm
  pointer byte faces an LLVM2Lean fragment when the stored value has no `noprov` leaf), for the
  lock's `PtrBytesFrag` after a `store`.

The remaining `sorry`s are inside class lemmas (not here).
-/

namespace Equiv.Whole.StepPartsF6

open Equiv.Corr (CorrP CorrWith FnWit)
open LLVM2Lean.IR

/-- **`StepParts6` at one F6a program from the class lemmas** (module docstring: table and
premises). -/
theorem stepParts6_of_classes (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hpa : Equiv.Whole.F6.InF6a p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : ∀ F, Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : ∀ F genv o, Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F)
    (hAS' : ∀ F, Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    (hASM : ∀ F, Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hPA : ∀ F, Equiv.Whole.PutsStrF6.PutsArgv6 p F)
    (hprov : ∀ F, Equiv.Whole.ProvGe2Defs.ProvGe2 p F)
    (hlive : Equiv.Whole.MemIntrF6.LivePtr4AccessMemF6)
    (hSF : Equiv.Sim.InstrF6Store.SerFragFacing) :
    Equiv.Whole.GlueF6.StepParts6 p ws m where
  op F genv o _ := Equiv.Whole.OpSimF6.opStep6' p ws m F genv o hC hc hpa.1 hrun (hMPS F)
    (hSBR F genv o)
  ptrOp F genv o _ := Equiv.Whole.PtrOpStepF6.ptrOpStep6' p ws m F genv o hC hc hpa.1 hrun (hMPS F)
    (hSBR F genv o) hpa.2 (hAS F)
  alloca F genv o _ := Equiv.Whole.OpSimF6.allocaStep6' p ws m F genv o hC hc hpa.1 hrun (hMPS F)
    (hSBR F genv o)
  load F genv o _ := Equiv.Sim.InstrF6Mem.loadStep6 p ws m F genv o hC hc hpa.1 hrun (hMPS F)
    (hSBR F genv o) (hASM F)
  store F genv o _ := Equiv.Sim.InstrF6Mem.storeStep6 p ws m F genv o hC hc hpa.1 hrun (hAS' F)
    (hMPS F) (hSBR F genv o) hSF
  memIntr F genv o _ := Equiv.Whole.MemIntrF6.memIntrStep6 p ws m F genv o hc hC hpa.1 hrun hlive
    (hMPS F)
  otherIntr F genv o _ := Equiv.Whole.OtherIntrF6.otherIntrStep6 p ws m F genv o hc hC hpa.1 hrun
    (hMPS F) (hprov F) (hAS F)
  callDef F genv o _ := Equiv.Whole.CallDefF6.callDef6_closed p ws m F genv o hC hpa.1
  callPuts F genv o _ := Equiv.Whole.CallLibF6.callPuts6 p ws m F genv o hC hpa.1 (hPA F)
  callPutchar F genv o _ := Equiv.Whole.CallLibF6.callPutchar6 p ws m F genv o hC hpa.1
  retProd F genv o _ := Equiv.Whole.TermStepF6Ret.retProd6 p ws m F genv o hC hpa.1

/-- `BlockLock6` at one F6a program from the class lemmas, through `blockLockF6_of_parts`. -/
theorem blockLock6_of_classes (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hpa : Equiv.Whole.F6.InF6a p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : ∀ F, Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : ∀ F genv o, Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F)
    (hAS' : ∀ F, Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    (hASM : ∀ F, Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hPA : ∀ F, Equiv.Whole.PutsStrF6.PutsArgv6 p F)
    (hprov : ∀ F, Equiv.Whole.ProvGe2Defs.ProvGe2 p F)
    (hlive : Equiv.Whole.MemIntrF6.LivePtr4AccessMemF6)
    (hSF : Equiv.Sim.InstrF6Store.SerFragFacing) :
    Equiv.Whole.GlueF6.BlockLock6 p ws m :=
  Equiv.Whole.GlueF6.blockLockF6_of_parts p ws m hC hpa.1
    (stepParts6_of_classes p ws m hpa hc hC hrun hMPS hSBR hAS hAS' hASM hPA hprov hlive hSF)

/-! ## Discharged premises

`MemPtrsCode6` and `StoreNoBVR6` are glue facts at every F6 program:
`MemPtrsStepF6.memPtrsLive6_step'` and `InstrF6StoreNoBV.storeNoBVAt_of_rel`.
`MemPtrsCodeF6` restates those lemmas' hypotheses (its `StoreNoBVAt`/`ArgvFrame`/`AidMetaKept` are
word-for-word copies of `F6Typing`'s/`MemPtrsStepF6`'s), so the discharges are eta-expansions, with the
mutual `noBV` bridges below rewriting one copy of `noBV` into the other. -/

section NoBV
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

mutual
/-- `MemPtrsCodeF6.noBV` is `F6Typing.noBV` (two copies of one recursive definition). -/
theorem noBV_code_typing : ∀ v,
    Equiv.Whole.MemPtrsCodeF6.noBV v = Equiv.Whole.F6Typing.noBV v
  | .DVALUE_Base b => by cases b <;> rfl
  | .DVALUE_Struct _ fs => by
      simp only [Equiv.Whole.MemPtrsCodeF6.noBV, Equiv.Whole.F6Typing.noBV]; exact noBVL_code_typing fs
  | .DVALUE_Array _ es => by
      simp only [Equiv.Whole.MemPtrsCodeF6.noBV, Equiv.Whole.F6Typing.noBV]; exact noBVL_code_typing es
theorem noBVL_code_typing : ∀ vs,
    Equiv.Whole.MemPtrsCodeF6.noBVL vs = Equiv.Whole.F6Typing.noBVL vs
  | [] => rfl
  | v :: vs => by
      simp only [Equiv.Whole.MemPtrsCodeF6.noBVL, Equiv.Whole.F6Typing.noBVL]
      rw [noBV_code_typing v, noBVL_code_typing vs]
end

mutual
/-- `InstrF6Store.noBV` is `MemPtrsCodeF6.noBV`. -/
theorem noBV_store_code : ∀ v,
    Equiv.Sim.InstrF6Store.noBV v = Equiv.Whole.MemPtrsCodeF6.noBV v
  | .DVALUE_Base b => by cases b <;> rfl
  | .DVALUE_Struct _ fs => by
      simp only [Equiv.Sim.InstrF6Store.noBV, Equiv.Whole.MemPtrsCodeF6.noBV]; exact noBVL_store_code fs
  | .DVALUE_Array _ es => by
      simp only [Equiv.Sim.InstrF6Store.noBV, Equiv.Whole.MemPtrsCodeF6.noBV]; exact noBVL_store_code es
theorem noBVL_store_code : ∀ vs,
    Equiv.Sim.InstrF6Store.noBVL vs = Equiv.Whole.MemPtrsCodeF6.noBVL vs
  | [] => rfl
  | v :: vs => by
      simp only [Equiv.Sim.InstrF6Store.noBVL, Equiv.Whole.MemPtrsCodeF6.noBVL]
      rw [noBV_store_code v, noBVL_store_code vs]
end

end NoBV

/-- `MemPtrsCode6 p F` at every F6 program (`memPtrsLive6_step'`). -/
theorem memPtrsCode6_of_inF6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) (F : _) :
    Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F :=
  fun hx hxy hB hL hAO hex hG hle hm hg hl h =>
    Equiv.Whole.MemPtrsStepF6.memPtrsLive6_step' hp hx hxy (fun i t e pa a md c v hc he => (noBV_code_typing v) ▸ hB i t e pa a md c v hc he) hL hAO hex hG hle hm hg hl h

/-- **`StoreNoBVR6` at every F6 program and every `wild`** (`storeNoBVAt_of_relW`, bridged to
`MemPtrsCodeF6.noBV` by `noBV_store_code`). Stated here, in `StoreNoBVF6W`'s namespace, so that
`storeNoBVR6_of_inF6` below is its `false` instance. At every request map `Rq`:
`StoreNoBVAt` does not read the oracle; and at every `Ad`: nor the address conjunct. -/
theorem _root_.Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_of_inF6 {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit} {m : LLVM2Lean.IR.Module}
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) (F genv o)
    (wild : Bool) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) :=
  fun hR => fun i t e pa a md c v hc he => (Equiv.Whole.StepPartsF6.noBV_store_code v) ▸
    Equiv.Whole.StoreNoBVF6W.storeNoBVAt_of_relW p ws m F genv o hC hp hR i t e pa a md c v hc he

/-- `StoreNoBVR6` at every F6 program (`storeNoBVAt_of_rel`): `StoreNoBVF6W.storeNoBVR6W_of_inF6` at
`wild := false`. -/
theorem storeNoBVR6_of_inF6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) (F genv o) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o :=
  Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_of_inF6 hC hp F genv o false

/-- `LivePtr4AccessMemF6` is `RelF6.livePtr4_access_memF6`'s statement verbatim. -/
theorem livePtr4AccessMemF6 : Equiv.Whole.MemIntrF6.LivePtr4AccessMemF6 :=
  fun hL hM hD _ ho _ _ he hv hex => Equiv.Whole.RelF6.livePtr4_access_memF6 hL hM hD ho he hv hex

/-- **`BlockLock6` with `MemPtrsCode6`/`StoreNoBVR6`/`LivePtr4AccessMemF6`/`SerFragFacing`
discharged**: the remaining named premises are the argv-sealing facts (`ArgvSealedOpd` in both forms,
`ArgvSealedMem`, `PutsArgv6`; discharger `argvSealed_reach6`, and for `ArgvSealedMem`
`ArgvSealedMemF6.argvSealed_mem`) and `ProvGe2`.
`ArgvSealedMem` is the load pre (c)'s premise. `InstrF6Store.SerFragFacing`
(the store sites' `PtrBytesFrag` step) is the theorem `InstrF6StoreSerFrag.serFragFacing`. -/
theorem blockLock6_of_classes' (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hpa : Equiv.Whole.F6.InF6a p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hAS : ∀ F, Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F)
    (hAS' : ∀ F, Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F)
    (hASM : ∀ F, Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F)
    (hPA : ∀ F, Equiv.Whole.PutsStrF6.PutsArgv6 p F)
    (hprov : ∀ F, Equiv.Whole.ProvGe2Defs.ProvGe2 p F) :
    Equiv.Whole.GlueF6.BlockLock6 p ws m :=
  blockLock6_of_classes p ws m hpa hc hC hrun (memPtrsCode6_of_inF6 hpa.1)
    (storeNoBVR6_of_inF6 hC hpa.1) hAS hAS' hASM hPA hprov livePtr4AccessMemF6
    Equiv.Sim.InstrF6StoreSerFrag.serFragFacing

end Equiv.Whole.StepPartsF6

import Equiv.Whole.OpSimF6
import Equiv.Whole.PtrOpStepF6
import Equiv.Whole.F6OracleAAAgree
import Equiv.Whole.GepSimF6
import Equiv.Whole.GepSimWildF6
import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.PtrOpI2PProofF6
import Equiv.Whole.PtrOpPtrToIntW6
import Equiv.Whole.MemIntrLib6
import Equiv.Whole.MemIntrF6W
import Equiv.Whole.FopSimF6
import Equiv.Whole.CallLibF6
import Equiv.Whole.CallStepWildF6
import Equiv.Whole.TermStepF6Ret
import Equiv.Whole.TermStepF6RetW
import Equiv.Whole.StepPartsF6
import Equiv.Whole.AllocaSimGlueF6
import Equiv.Sim.LdStW6Load
import Equiv.Sim.StoreW6Proof

/-!
# The non-`malloc` class steps at the relocated oracle

`WalkOkF6.CodeStep6 P wild Rq` takes the oracle's request function `Rq` (default `F6.Rq6`). A class whose heads are never a `malloc` call reads `Rq` only through
`Rq x = Rq6 x` at its head. So its `_rq` lemma takes `F6.RqStd Rq`
(`∀ x, headMalloc x = none → Rq x = Rq6 x`). `Rq6` satisfies it by `rfl` (`F6.rqStd_rq6`), which
keeps the statements, and the relocated oracle's `Rq6AA` by `F6OracleAA.rqStd_rq6AA`.

This file states the `_rq` lemmas at `Rq := Rq6AA`. Each statement is one application of the
`_rq` lemma at `F6OracleAA.rqStd_rq6AA` (ascribed at `F6.RqStd Rq6AA`). They are what the AA class
steps consume.
- Five lemmas (six `Rq6` sites) of OpSimF6 and PtrOpStepF6.
- GepSimF6, GepSimWildF6, PtrOpI2PSimF6, PtrOpPtrToIntW6, PtrOpI2PProofF6
  (`icmpSimW6`, `ptrOpSimNIW6`), MemIntrLib6/MemIntrF6W, FopSimF6 (`fop_sim6`, which also reads
  `OracleFrom6` at `Rq` through `oracleAt_op6_rq`) and CallLibF6 (`callPutchar6`, `callPuts6`, against
  `CallStepF6.CallPutchar6`/`CallPuts6 … (Rq := Rq)`). TermStepF6's site is the carrier's
  `TermStepF6.termStep6Rq`.
- The full-F6 lock producers at `Rq6AA`:
  `CallStepWildF6.callDef6WRq` (through `RqStd`), and `TermStepF6RetW.retProd6WRq` and
  `StoreNoBVF6W.storeNoBVR6W_of_inF6` (declared in StepPartsF6), which hold at every `Rq`. Also
  `TermStepF6.termStep6Rq` at `Rq6AA`, for both `wild` values (`termStep6W_AA`, `termStep6_AA`).
- The three `Rq6` sites outside the first two items: `AllocaSimGlueF6.alloca_sim6'`
  (the `.place` answer, which
  `Rq6AA` keeps at an `alloca` head), `LdStW6Load.loadSim6Wild` and `StoreW6Proof.storeSim6W`.

Free of `sorry`; no new Prop.
-/

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps Vellvm.Semantics.DynamicValues

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.F6NonMallocAA

open Equiv.Whole.WalkOkF6 (CodeStep6)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.OpSimF6 (OpHead6 IsGep6 IsSelect6 IsExtract6 IsInsert6)

set_option autoImplicit false

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : FVM.Orc)

/-- `op_sim6_ptrFree` at `Rq6AA`. -/
theorem op_sim6_ptrFree_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o
      (OpHead6 fun e => ¬ IsGep6 e ∧ ¬ IsSelect6 e ∧ ¬ IsExtract6 e ∧ ¬ IsInsert6 e ∧
        Equiv.Sim.InstrF5.isFOpD e = false) wild Rq6AA :=
  Equiv.Whole.OpSimF6.op_sim6_ptrFree_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `select_sim6` at `Rq6AA`. -/
theorem select_sim6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsSelect6) wild Rq6AA :=
  Equiv.Whole.OpSimF6.select_sim6_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `extract_sim6` at `Rq6AA`. -/
theorem extract_sim6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsExtract6) wild Rq6AA :=
  Equiv.Whole.OpSimF6.extract_sim6_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `insert_sim6` at `Rq6AA`. -/
theorem insert_sim6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsInsert6) wild Rq6AA :=
  Equiv.Whole.OpSimF6.insert_sim6_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `ptrOpSimNI6` (both of its `Rq6` sites: `icmp` on pointers and `ptrtoint`) at `Rq6AA`. -/
theorem ptrOpSimNI6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hr : Equiv.Whole.PtrOpStepF6.PtrToIntRange6 p) (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .ptrOp ∧ Equiv.Whole.PtrOpStepF6.isI2P i.1.2 = false)
      false Rq6AA :=
  Equiv.Whole.PtrOpStepF6.ptrOpSimNI6_rq p ws m F genv o hC hc hp hrun hr
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS


/-- `gep_sim6'` at `Rq6AA`. -/
theorem gep_sim6'_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .op ∧
      ∃ e : Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.DynamicTypes.dtyp,
        i.1.2 = .INSTR_Op e ∧ ∃ fl dt pe idxs, e = .OP_GetElementPtr fl dt pe idxs) false Rq6AA :=
  Equiv.Whole.GepSimF6.gep_sim6'_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `gepSimW6_of_F6` at `Rq6AA`. -/
theorem gepSimW6_of_F6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hP : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsGep6) true Rq6AA :=
  Equiv.Whole.GepSimWildF6.gepSimW6_of_F6_rq p ws m F genv o hC hP hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `i2pSim6` at `Rq6AA`. -/
theorem i2pSim6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hr : Equiv.Whole.PtrOpStepF6.PtrToIntRange6 p) (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.PtrOpStepF6.isI2P i.1.2 = true) true Rq6AA :=
  Equiv.Whole.PtrOpI2PSimF6.i2pSim6_rq p ws m F genv o hC hc hp hrun hr
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `ptrtointSimW6` at `Rq6AA`. -/
theorem ptrtointSimW6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hr : Equiv.Whole.PtrOpStepF6.PtrToIntRange6 p) (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .ptrOp ∧
      Equiv.Whole.PtrOpPtrToIntW6.isPtrToInt i.1.2 = true) true Rq6AA :=
  Equiv.Whole.PtrOpPtrToIntW6.ptrtointSimW6_rq p ws m F genv o hC hc hp hrun hr
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS

/-- `icmpSimW6` at `Rq6AA`. -/
theorem icmpSimW6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hr : Equiv.Whole.PtrOpStepF6.PtrToIntRange6 p) (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .ptrOp ∧
      Equiv.Whole.PtrOpStepF6.isI2P i.1.2 = false ∧
      Equiv.Whole.PtrOpPtrToIntW6.isPtrToInt i.1.2 = false) true Rq6AA :=
  Equiv.Whole.PtrOpI2PProofF6.icmpSimW6_rq p ws m F genv o hC hc hp hrun hr
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS

/-- `ptrOpSimNIW6` at `Rq6AA`. -/
theorem ptrOpSimNIW6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hr : Equiv.Whole.PtrOpStepF6.PtrToIntRange6 p) (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .ptrOp ∧
      Equiv.Whole.PtrOpStepF6.isI2P i.1.2 = false) true Rq6AA :=
  Equiv.Whole.PtrOpI2PProofF6.ptrOpSimNIW6_rq p ws m F genv o hC hc hp hrun hr
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hAS

/-- `memIntr_libStep6` at `Rq6AA`. -/
theorem memIntr_libStep6_AA (hc : Equiv.Corr.CorrP p m) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hlive : Equiv.Whole.MemIntrF6.LivePtr4AccessMemF6) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, Equiv.Whole.GlueF4.libIntr? i = some n ∧ Equiv.Whole.WalkStepF6.memIntrName6 n = true)
      false Rq6AA :=
  Equiv.Whole.MemIntrLib6.memIntr_libStep6_rq p ws m F genv o hc hC hp hrun hlive
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `memIntr_libStep6W` at `Rq6AA`. -/
theorem memIntr_libStep6W_AA {wild : Bool} (hc : Equiv.Corr.CorrP p m)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv o
      (fun i => ∃ n, Equiv.Whole.GlueF4.libIntr? i = some n ∧ Equiv.Whole.WalkStepF6.memIntrName6 n = true)
      wild Rq6AA :=
  Equiv.Whole.MemIntrLib6.memIntr_libStep6W_rq p ws m F genv o hc hC hp hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `fop_sim6` at `Rq6AA`. -/
theorem fop_sim6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .op ∧
      ∃ e : Vellvm.Syntax.LLVMAst.exp Vellvm.Syntax.DynamicTypes.dtyp,
        i.1.2 = .INSTR_Op e ∧ Equiv.Sim.InstrF5.isFOpD e = true) wild Rq6AA :=
  Equiv.Whole.FopSimF6.fop_sim6_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `callPutchar6` at `Rq6AA`. -/
theorem callPutchar6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.CallStepF6.CallPutchar6 p ws m F genv o wild (Rq := Rq6AA) :=
  Equiv.Whole.CallLibF6.callPutchar6_rq p ws m F genv o hC hp
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `callPuts6` at `Rq6AA`. -/
theorem callPuts6_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    Equiv.Whole.CallStepF6.CallPuts6 p ws m F genv o wild (Rq := Rq6AA) :=
  Equiv.Whole.CallLibF6.callPuts6_rq p ws m F genv o hC hp hargv
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) (fun _ _ _ _ _ _ hn => hn)


/-- `callDef6W` at `Rq6AA` (`CallStepWildF6.callDef6WRq`). -/
theorem callDef6W_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.CallStepF6.CallDef6 p ws m F genv o true (Rq := Rq6AA) :=
  Equiv.Whole.CallStepWildF6.callDef6WRq p ws m F genv o
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hC hp

/-- `retProd6W` at `Rq6AA` (`TermStepF6RetW.retProd6WRq`, which holds at every `Rq`). -/
theorem retProd6W_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.TermStepF6.RetProd6 p ws m F genv o true (Rq := Rq6AA) :=
  Equiv.Whole.TermStepF6RetW.retProd6WRq p ws m F genv o (Rq := Rq6AA) hC hp

/-- `StoreNoBVR6` at `Rq6AA`, every `wild` (`StoreNoBVF6W.storeNoBVR6W_of_inF6`, every `Rq`). -/
theorem storeNoBVR6W_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (wild : Bool) :
    Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq6AA) :=
  Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_of_inF6 (Rq := Rq6AA) hC hp F genv o wild

/-- The terminator step at `Rq6AA` and `wild := true` (`termStep6Rq` ∘ `retProd6W_AA`). -/
theorem termStep6W_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.RelF6Lock.TermStep6 p ws m F genv o true (Rq := Rq6AA) :=
  Equiv.Whole.TermStepF6.termStep6Rq p ws m F genv o
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hC hp (retProd6W_AA p ws m F genv o hC hp)

/-- The terminator step at `Rq6AA` and `wild := false` (`termStep6Rq` ∘ `TermStepF6Ret.retProd6Rq`). -/
theorem termStep6_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    Equiv.Whole.RelF6Lock.TermStep6 p ws m F genv o false (Rq := Rq6AA) :=
  Equiv.Whole.TermStepF6.termStep6Rq p ws m F genv o
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA) hC hp
    (Equiv.Whole.TermStepF6Ret.retProd6Rq p ws m F genv o (Rq := Rq6AA) hC hp)

/-- `AllocaSimGlueF6.alloca_sim6'` at `Rq6AA`. -/
theorem alloca_sim6'_AA {wild : Bool} (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .alloca) wild Rq6AA :=
  Equiv.Whole.AllocaSimGlueF6.alloca_sim6'_rq p ws m F genv o hC hc hF6 hrun
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `LdStW6Load.loadSim6Wild` at `Rq6AA`. -/
theorem loadSim6Wild_AA (wild : Bool) (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hASM : Equiv.Sim.InstrF6LoadArgv.ArgvSealedMem p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .load) wild Rq6AA :=
  Equiv.Sim.LdStW6.loadSim6Wild_rq p ws m F genv o wild hC hc hp hrun hASM
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

/-- `StoreW6Proof.storeSim6W` at `Rq6AA`. -/
theorem storeSim6W_AA (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F) :
    CodeStep6 p ws m F genv o (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .store) true Rq6AA :=
  Equiv.Sim.StoreW6.storeSim6W_rq p ws m F genv o hC hc hp hrun hAS
    (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Rq6AA)

end

end Equiv.Whole.F6NonMallocAA

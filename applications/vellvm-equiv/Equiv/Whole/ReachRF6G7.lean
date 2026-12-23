import Equiv.Whole.ReachDriverF6
import Equiv.Whole.RunHypG7rtF6
import Equiv.Whole.GlueF6
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.GlueF6OracleParts
import Equiv.Whole.OpStepWildF6
import Equiv.Whole.MemIntrF6W
import Equiv.Whole.OtherIntrWildF6
import Equiv.Whole.MemPtrsCodeF6W
import Equiv.Whole.StoreNoBVF6W
import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.ArgvSealedMemF6
import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Sim.LdStStepW6
import Equiv.Whole.GepSimWildF6
import Equiv.Whole.ProvMonoRunF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith CorrP FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc ArgcFileOk PadG)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Entry6 initAns6 oracleOf6 Reach6 RunHypF6 AddrAdmissible VStep6 VSteps6 Rq6 OracleFrom6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-!
# Reached `R_F6R … true` of a whole walk, or LLVM2Lean UB (open); conditional on `hI`

`g7_roundtrip.ll` (`LdstReachedF6.g7P`/`g7M`): `%a`/`%s` allocas, `%x = ptrtoint %a`,
`%p = inttoptr %x`, `store ptr %p, ptr %s`, `%q = load ptr, ptr %s`, … This file carries both sides'
**real** runs, from `@main`'s entry, to the `load`, in the full-F6 lock at `wild := true`.

* `walkStep6W_of_F6`: `RelF6Lock.WalkStep6 … true` at every full-F6 program, from the `wild := true`
  class lemmas (`opStep6W` with G5's `gepSimW6_of_F6`, `ptrOpStep6W'`, `allocaStep6W`,
  `LdStStepW6.loadStep6W`/`storeStep6W`, `memIntrStep6W`, `otherIntrStep6W`). This is the same
  assembly as `GlueF6FullParts.stepParts6F_of_F6W`'s non-call fields, through
  `WalkStepF6.walk_step6`. Its premises are `InF6`, `CorrP`, `CorrWith` and `RunHypF6`.
* `g7_rf6_reached`: on `g7_roundtrip.ll`, with the oracle `oracleOf6 g7P g7M file` and LLVM2Lean's
  real `initModule` run to `s1`, either some `μ`, `y` with `y.top.code = g7B0.blk_code.drop 5` (the
  `load` and the rest of the block) satisfy **`R_F6R g7P ws g7M F genv o μ y cv cl true`**, where `cl`
  is `entryL4 g7M o f fn [] s1 n`, the run of `@main` on LLVM2Lean's side, or `cl`'s run is UB.
  - The entry is F6's own. `EntryF6Ptr.entryOf_scopedP`, `GlueF6General.entryMain0_scopedN` (every
    leaf proved, as in `GlueF6GeneralAssembly.equiv_F6a_general`), `F6.oracleFrom6_oracleOf6`,
    `GlueF6OracleParts.tickInit6Stmt` and `GlueF6Step.R_F6_main_entry0` give `R_F6 … false` at
    `mainPos0`, with `Reach6` there (as in `GlueF6.e3_main0_F6_key`). `R_F6.toWild` lifts it to
    `true`.
  - The walk is `ReachDriverF6.reach_driver6` over the first five instructions (no user call).
  - **Its only premise** is `hI : ∀ F x, Reach6 g7P F x → G7Facts x`, the run invariant that
    `RunHypG7rtF6.runHypF6_g7_of` turns into `RunHypF6 g7P`. The run-invariant template
    discharges it; it is left as a hypothesis here.
  - **Open: the UB alternative.** It is `reach_driver6`'s LLVM2Lean-UB disjunct, kept as in
    `RunHypTplF6Inst.so_driver_reached`. Refuting it on g7's block 0 needs a reduction of
    `entryL4`'s run through five instructions (pattern: `E3AllOracleRest`'s D0045.call).

## Rule 6

* **Instance**: `g7_rf6_reached` gives a reached instance of the whole `wild := true` walk on a real
  program, at the first position after a stored `inttoptr` result, **once its LLVM2Lean-UB
  alternative is refuted**; until then a proof of `A ∨ B` is not an instance of `A`.
* **Mutation** (`wild := false` is not enough), cited, not restated: `LdstReachedF6.g7_store_reached`
  gives a reached `load` position of the same program (`Reach6 g7P F x`, code
  `%q = load ptr, ptr %s :: c`) where `LockF6 μ x.st.1 m` (the `wild := false` lock) fails for every
  `μ` that maps `%s`'s id and every `m`, while `LockF6 … true` holds there. So a statement at
  `R_F6R … false` would be false at that position; that `y` here is that `x` is not proved in this
  file (it needs `F6.vstep6_det` along the entry block).


Standard axioms only.
-/

namespace Equiv.Whole.ReachRF6G7

/-- **`WalkStep6 … true` at every full-F6 program**, from the `wild := true` class lemmas. -/
theorem walkStep6W_of_F6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hrun : Equiv.Whole.F6.RunHypF6 p) (F : Vellvm.Utils.IntMaps.IntMap
      Vellvm.Semantics.Denotation.function_denotation)
    (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue) (o : FVM.Orc) :
    Equiv.Whole.RelF6Lock.WalkStep6 p ws m F genv o true := by
  have hS0 := Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hc
  have hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true :=
    Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrun F
  have hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true :=
    Equiv.Whole.StoreNoBVF6W.storeNoBVR6_true_of_inF6 (ws := ws) (m := m) hC hp F genv o
  have hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F :=
    Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hC hp hS0 hrun.2.2.2.1
  have hOp : Equiv.Whole.WalkStepF6.OpStep6 p ws m F genv o true :=
    Equiv.Whole.OpStepWildF6.opStep6W p ws m F genv o hC hc hp hrun hMPS hSBR
      (Equiv.Whole.GepSimWildF6.gepSimW6_of_F6 p ws m F genv o hC hc hp hrun)
  refine @Equiv.Whole.WalkStepF6.walk_step6 p ws m F genv o true _ _ _ hOp ?_ ?_ ?_ ?_ ?_
  · exact Equiv.Whole.PtrOpI2PSimF6.ptrOpStep6W' p ws m F genv o hC hc hp hrun hAS hMPS hSBR
  · exact Equiv.Whole.OpStepWildF6.allocaStep6W p ws m F genv o hC hc hp hrun hMPS hSBR
  · exact Equiv.Sim.LdStStepW6.loadStep6W p ws m F genv o hC hc hp hrun
      (Equiv.Whole.ArgvSealedMemF6.argvSealed_mem hC hp hS0 hrun.2.2.2.1) hMPS hSBR
  · exact Equiv.Sim.LdStStepW6.storeStep6W p ws m F genv o hC hc hp hrun hAS hMPS hSBR
  · exact Equiv.Whole.WalkStepF6.intrStep6_of_split p ws m F genv o
      (Equiv.Whole.MemIntrF6.memIntrStep6W p ws m F genv o hc hC hp hrun hMPS)
      (Equiv.Whole.OtherIntrWildF6.otherIntrStep6W p ws m F genv o hc hC hp hrun hMPS
        (fun x hx => Equiv.Whole.ProvGe2F6.provGe2_reach6 p F x hx) hAS)

open Equiv.Whole.LdstReachedF6 (g7P g7V g7M g7Df g7B0 inF6_g7 lower_g7 corrP_g7 g7_facts)
open Equiv.Whole.RunHypG7rtF6 (G7Facts runHypF6_g7_of)

/-- **A reached `R_F6R … true` of a whole walk, or LLVM2Lean UB (open); conditional on `hI`**: on
`g7_roundtrip.ll`, from `@main`'s entry
pair, both sides' real runs reach `%q = load ptr, ptr %s` (the entry block's code after its first five
instructions) in `R_F6R … true`, or LLVM2Lean's rest of the block is UB. -/
theorem g7_rf6_reached (file : String) (hI : ∀ F x, Reach6 g7P F x → G7Facts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      mainIdx g7M = some f ∧ g7M.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule g7M : M Unit)).run (oracleOf6 g7P g7M file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ : MemMap) (y : VPos), y.top.code = g7B0.blk_code.drop 5 ∧
        R_F6R g7P ws g7M F genv (oracleOf6 g7P g7M file) μ y cv
          (GlueF4.entryL4 g7M (oracleOf6 g7P g7M file) f fn [] s1 n) true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 g7M (oracleOf6 g7P g7M file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s'))) := by
  letI : Who := Who.main
  have hp := inF6_g7
  have hc := corrP_g7
  obtain ⟨ws, hC⟩ := hc.1
  have hrun := runHypF6_g7_of hI
  have ha := hrun.2.1
  obtain ⟨hE, df, f, fn, hdf, -, -, -, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry g7P g7M trivial hp hc ha)
  obtain ⟨hdfs, -, hfind, hargs0, -⟩ := g7_facts
  have hdf' := hdf
  rw [lower_g7, hdfs] at hdf'
  have hdfe : df = g7Df := by
    rcases f with _ | f
    · simpa using hdf'.symm
    · simp at hdf'
  subst hdfe
  have hb0e : b0 = g7B0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
  subst hb0e
  have hty : fn.ty = ⟨[], .int 32, false⟩ := by
    rcases hcase with ⟨-, hty, -⟩ | ⟨hlen, -⟩
    · exact hty
    · rw [hargs0] at hlen; simp at hlen
  have hEnt := Equiv.Whole.GlueF6General.entryMain0_scopedN
    (Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf)
    (fun p m hp hc => Equiv.Whole.GlueF6GeneralAssembly.memF6InitMain0_of_leaves
      ⟨Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf, Equiv.Whole.GlueF6GeneralAssembly.back0_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.backA_leaf, Equiv.Whole.GlueF6GeneralAssembly.noPad_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.noTail_leaf, Equiv.Whole.GlueF6GeneralAssembly.null0_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.nullA_leaf⟩ p m hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)) g7P g7M trivial hp hc ha
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp g7M file hE
  obtain ⟨σ1, σ2, va, f', s1, μ0, hx0, hfv, hchk, hpa', hal, hst, hi, hFT, hfs0, hls0, hh1, ha1, hac1,
    hf', hM, hAF, hNS, hNH, hPG, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt g7Df g7B0 f fn hdf hf hmi hb0 hargs0 hty _ he (oracleOf6 g7P g7M file) hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickInit6Stmt g7M f fn hmi hf hty s0
    (oracleOf6 g7P g7M file) s1 [] hi
  rw [← hT1] at hOF
  have hReach : Reach6 g7P F (mainPos0 g7Df g7B0 s0 σ2 va) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := GlueF6Step.R_F6_main_entry0 g7P ws g7M hC hp g7Df g7B0 f fn hdf hf hb0 hargs0 hty
    (oracleOf6 g7P g7M file) F s0 σ2 va f' s1 μ0 hFT ha1 hf' hM hAF hNS hNH hPG hLT hGI hGL hLogI hMLG
    hCG hUO hBK hpadF hac1 hMP hOF
    (Equiv.Whole.RelF4.os_of_run (LLVM2Lean.IR.keepsOs_initModule _) hi rfl)
  have hW : Equiv.Whole.RelF6Lock.WalkStep6 g7P ws g7M F s0.2.2 (oracleOf6 g7P g7M file) true :=
    walkStep6W_of_F6 hp hc hC hrun F s0.2.2 (oracleOf6 g7P g7M file)
  have hcode : (mainPos0 g7Df g7B0 s0 σ2 va).top.code = g7B0.blk_code.take 5 ++ g7B0.blk_code.drop 5 :=
    (List.take_append_drop 5 _).symm
  have hnc : Equiv.Whole.RelF4.nUCalls (g7B0.blk_code.take 5) = 0 := by
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk⟩ := Equiv.Whole.RunHypG7rtF6.g7_code
    rw [hblk]
    simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
  refine ⟨ws, F, s0.2.2, f, fn, s1, n0, entryMainV g7Df g7B0 s0 σ2 va, hmi, hf, hi, ?_⟩
  rcases Equiv.Whole.ReachDriverF6.reach_driver6 g7P ws g7M F s0.2.2 (oracleOf6 g7P g7M file) hrun hW
      ⟨hR0.toWild true, hReach⟩ _ _ hcode hnc with ⟨μ', x', -, -, -, hc', hR'⟩ | hub
  · exact .inl ⟨μ', x', hc', hR'⟩
  · exact .inr hub

end Equiv.Whole.ReachRF6G7

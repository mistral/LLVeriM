import Equiv.Whole.ArgvStrPlaceAlloca
import Equiv.Whole.ArgvStrPlaceExamples
import Equiv.Whole.ReachRF6G7
import Equiv.Whole.RunHypTplF6Inst

/-!
# Rule-6 examples for `ArgvStrPlaceAlloca` (F4b)

* **Instance** (`so_strPlace_alloca_entry`): on `sir_store_ok.ll`, with the oracle
  `oracleOf6 sir_store_okP sir_store_okM file`, F6's own entry pair at `@main`'s entry
  (`EntryF6Ptr.entryOf_scopedP`, `GlueF6General.entryMain0_scopedN`, `F6.oracleFrom6_oracleOf6`,
  `GlueF6OracleParts.tickInit6Stmt`, `GlueF6Step.R_F6_main_entry0`, as in
  `ReachRF6G7.g7_rf6_reached`) is a reached position (`Reach6`) whose LLVM2Lean side is a mid-block
  position (`MidBlockF6At`, through `RelF6Lock.atBlock_mid6` when it is the block-entry arm) and
  whose next instruction is `%x = alloca i32, align 4`. Every premise of
  `strPlace_alloca_of_mid_rq6` holds there, with `RunHypF6` from
  `RunHypTplF6Inst.runHypF6_so_tpl`, and its conclusion is stated: the oracle's answer at the tick
  is `PlaceAt` the frame's memory. The conclusion's own premise is met there (the count is `i32 1`,
  which evaluates to `1`, and `1 * 4 < Mem.maxAlloc`), so the instance is not vacuous.
* **Mutation, same answer moved** (`ArgvStrPlaceExamples.not_placeAt_argvLow`, cited): an answer at
  `argvLow` or above is not `PlaceAt`, so the conclusion is not a consequence of the shape alone.
* **Mutation, `¬ Bx` needed** (`heap_gap_badPlace`): a reached `malloc` on `heap_gap.ll` is
  `BadPlace` (`F6Mutations.heap_gap_reach_bad`), the excluded set `strPlace_alloca_of_mid` asks
  `x` to be outside of (its `alloca` arm, `BadPlaceAlloca`, is the arm this file needs).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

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
open Equiv.Whole.F6Corpus (sir_store_okP sir_store_okM sir_store_okV inF6_sir_store_ok lower_sir_store_ok
  corrP_sir_store_ok)
open Equiv.Whole.F6Mutations (soDf soB0 so_facts)
open Equiv.Whole.ArgvStrEq (MidBlockF6At PlaceAt OpdVal)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ArgvStrPlaceAllocaExamples

set_option maxHeartbeats 1000000 in
/-- **Instance** (`sir_store_ok.ll`): F6's entry pair at `@main` is a reached mid-block position
whose next LLVM2Lean instruction is an `alloca`, and `strPlace_alloca_of_mid_rq6`'s conclusion holds
there: for every count the operand evaluates to, the oracle's answer at the internal tick is
`PlaceAt` the frame's memory at `StrPlace.alloca`'s size and alignment. -/
theorem so_strPlace_alloca_entry (file : String) :
    ∃ (F : FTab) (genv : rmap dvalue) (μ : MemMap) (x : VPos) (w : FnWit)
      (d : VDef) (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (lb : Label) (isp : List Inst)
      (ρ : Env) (s : St) (b : Block) (t : Ty) (cw : Nat) (count : Opd) (al : Nat),
      Reach6 sir_store_okP F x ∧
      MidBlockF6At (Equiv.Corr.lower sir_store_okP) μ F sir_store_okM (oracleOf6 sir_store_okP sir_store_okM file)
        genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower sir_store_okP) d) cv cl
        (OracleFrom6 (VStep6 (Equiv.Corr.lower sir_store_okP) F) Rq6
          (oracleOf6 sir_store_okP sir_store_okM file) x) inv (some x) false lb isp ρ s ∧
      cl.fn.blocks[lb]? = some b ∧ b.insts[isp.length]? = some (.alloca t cw count al false) ∧
      (∃ n, OpdVal (oracleOf6 sir_store_okP sir_store_okM file) s ρ count (.int cw (.val n)) ∧
        n.toNat * t.allocSize < Mem.maxAlloc) ∧
      ∀ n, OpdVal (oracleOf6 sir_store_okP sir_store_okM file) s ρ count (.int cw (.val n)) →
        n.toNat * t.allocSize < Mem.maxAlloc →
        PlaceAt s.mem (n.toNat * t.allocSize) (max (alignOr t al) 1)
          ((oracleOf6 sir_store_okP sir_store_okM file).int s.ticks.int) := by
  letI : Who := Who.main
  have hp := inF6_sir_store_ok
  have hc := corrP_sir_store_ok
  obtain ⟨ws, hC⟩ := hc.1
  have hrun := Equiv.Whole.RunHypTplF6Inst.runHypF6_so_tpl
  have ha := hrun.2.1
  obtain ⟨hE, df, f, fn, hdf, -, -, -, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry sir_store_okP sir_store_okM trivial hp hc ha)
  obtain ⟨hdfs, -, hfind, hargs0, mdA, mdS, mdA2, mdS2, cR, hcodeB⟩ := so_facts
  have hdf' := hdf
  rw [lower_sir_store_ok, hdfs] at hdf'
  have hdfe : df = soDf := by
    rcases f with _ | f
    · simpa using hdf'.symm
    · simp at hdf'
  subst hdfe
  have hb0e : b0 = soB0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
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
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)) sir_store_okP sir_store_okM trivial hp hc ha
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp sir_store_okM file hE
  obtain ⟨σ1, σ2, va, f', s1, μ0, hx0, hfv, hchk, hpa', hal, hst, hi, hFT, hfs0, hls0, hh1, ha1, hac1,
    hf', hM, hAF, hNS, hNH, hPG, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt soDf soB0 f fn hdf hf hmi hb0 hargs0 hty _ he (oracleOf6 sir_store_okP sir_store_okM file) hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickInit6Stmt sir_store_okM f fn hmi hf hty s0
    (oracleOf6 sir_store_okP sir_store_okM file) s1 [] hi
  rw [← hT1] at hOF
  have hReach : Reach6 sir_store_okP F (mainPos0 soDf soB0 s0 σ2 va) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := GlueF6Step.R_F6_main_entry0 sir_store_okP ws sir_store_okM hC hp soDf soB0 f fn
    hdf hf hb0 hargs0 hty (oracleOf6 sir_store_okP sir_store_okM file) F s0 σ2 va f' s1 μ0 hFT ha1 hf'
    hM hAF hNS hNH hPG hLT hGI hGL hLogI hMLG hCG hUO hBK hpadF hac1 hMP hOF
    (Equiv.Whole.RelF4.os_of_run (LLVM2Lean.IR.keepsOs_initModule _) hi rfl)
  obtain ⟨-, d, w, hH, -, -, -, hAM⟩ := hR0
  have hMid := hAM.elim (fun hA => Equiv.Whole.RelF6Lock.atBlock_mid6 _ ws sir_store_okM F _ _ hH hA.toAt) (fun hM => hM.toMid)
  obtain ⟨lb, isp, ρ, s, hMA⟩ := Equiv.Whole.ArgvStrEq.midBlockF6_iff.1 hMid
  have hx : (mainPos0 soDf soB0 s0 σ2 va).top.code =
      ((IId Equiv.Whole.RunHypF3Reach.xId, INSTR_Alloca Equiv.Whole.RunHypF3Reach.i32
        [Equiv.Whole.RunHypF3Reach.al4]), mdA) :: (soB0.blk_code.drop 1) := by
    show soB0.blk_code = _
    rw [hcodeB]; rfl
  obtain ⟨b, t, cw, count, al, hb, hins, ht, hcnt⟩ := Equiv.Whole.ArgvStrEq.mid_alloca_inst hMA hx
  obtain ⟨rfl, rfl⟩ := hcnt rfl
  cases ht
  refine ⟨F, s0.2.2, μ0, _, w, d, _, _, _, lb, isp, ρ, s, b, _, _, _, al, hReach, hMA, hb, hins,
    ⟨1#32, ⟨[], s, by simp only [Opd.eval_const, Const.eval_int]; rfl⟩, by decide⟩,
    Equiv.Whole.ArgvStrEq.strPlace_alloca_of_mid_rq6 hp hC hrun hReach hH hMA hb hins⟩

/-- **Mutation, the answer moved to `argvLow`** (cited): such an answer is never `PlaceAt`, so the
instance's conclusion is a fact about `oracleOf6`'s answer, not about the shape. -/
theorem not_placeAt_argvLow' (mem : LLVM2Lean.IR.Mem) (size align c : Nat)
    (hc : Equiv.Whole.F6.argvLow ≤ c) : ¬ PlaceAt mem size align c :=
  Equiv.Whole.ArgvStrPlaceExamples.not_placeAt_argvLow mem size align c hc

/-- **Mutation, `¬ Bx` needed** (cited): a reached position can be `BadPlace`, the excluded set
`strPlace_alloca_of_mid` asks `x` to avoid (`heap_gap.ll`'s reached `malloc`). -/
theorem heap_gap_badPlace :
    ∃ F x, Reach6 Equiv.Whole.F6Corpus.heap_gapP F x ∧ Equiv.Whole.F6.BadPlace F x :=
  Equiv.Whole.ArgvStrPlaceExamples.heap_gap_reach_bad'

end Equiv.Whole.ArgvStrPlaceAllocaExamples

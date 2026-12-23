import Equiv.Whole.ReachDriverF6
import Equiv.Whole.GlueF6FullParts
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.GlueF6OracleParts
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.CallRetWildReachedF6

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
# g8_callee_store: the reached `call` and `@put`'s entry at `wild := true`

Template: `ReachRF6G7.g7_rf6_reached`, on `RunHypG8csF6`'s `csP`/`csM` (g8_callee_store.ll:
@main allocates `%a` and `%s`, takes `%x = ptrtoint %a` and calls
`@put(ptr %s, i64 %x)`; @put stores `inttoptr %x` (a wild pointer) into `%s` and returns `ret void`;
@main then reloads `%s` and compares it with `%x`).

**What is proved** (both sides' real runs, no quantified run):
- `g8cs_call_rf6_reached`: LLVM2Lean's `initModule` at `oracleOf6 csP csM file` and the real @main
  run `entryL4 …` reach, through `reach_driver6` and the class producers at `wild := true`
  (`walkStep6W_of_parts`, the non-call fields of `GlueF6FullParts.stepParts6F_of_F6W`), the
  `call @put` of @main's entry block (`csMainB0.blk_code.drop 3`) with `R_F6R … true`, **or**
  LLVM2Lean is UB on the 3-instruction prefix (disjunct kept and disclosed).
- `g8cs_call_step`: from any `R_F6R … true` of `csP`, full F6's lock
  (`GlueF6FullParts.blockLock6F_of_F6W`) steps. Its excused alternatives are refuted on this
  program (`ExcusedV6`/`ExcusedVG` by `RunHypF6`, `ExcusedL4` by `LibOk`, `LibStep6` because csM has
  no declarations). What is left: the call alternative (a callee position one frame deeper with
  `R_F6R … true`, here @put's entry), LLVM2Lean UB, or LLVM2Lean returning/jumping.

- `g8cs_callee_rf6_reached`: the two composed. The real runs reach @put's entry (one frame deep)
  with `R_F6R … true`, or one of the disclosed LLVM2Lean alternatives.
- `g8cs_put_walk`: from any `R_F6R … true` inside the call, `reach_driver6` walks @put's block
  (`inttoptr`, the `store` of the wild pointer; no call) to its terminator.
- `g8cs_put_ret_rf6_reached`: all of the above. The real runs reach @put's `ret void` (one frame
  deep, `code = []`, the pop) with `R_F6R … true`, or LLVM2Lean is UB (on @main's prefix, at the
  call, or in @put's segment), or LLVM2Lean returns `ok` at the call.

- `g8cs_resume`: from `R_F6R … true` at an @main position, the lock's call alternative, @put's walk
  (`walkSteps6_R`), the lock's return alternative at @put's `ret void`, and the call alternative's
  `hres` give a position back in @main with `R_F6R … true`, reached from the call position through a
  position one frame deep (the path passes through the callee; `x2 = x` is excluded). The other alternatives at the pop are
  refuted on csP, except UB and jump, which are disclosed. A call there is refuted by `cs_twoFrame`.
- `g8cs_resume_rf6_reached`: the resume on both real runs. The real `initModule` and @main run reach
  the call position (`drop 3`), go through @put (one frame deep) and come back to a position in @main
  after @put's `ret void`, with `R_F6R … true` there.

**Open (disclosed):** the LLVM2Lean disjuncts: UB (on @main's prefix, at the call, or in @put's
segment) and `ok` at the call or in @put's segment (the lock's ret/jump alternatives at a position
whose Vellvm side calls or returns). Also `hI` (`G8csFacts` at every `Reach6`; the premise-free
`runHypF6` for g8cs), and pinning the resumed position's code to
`csMainB0.blk_code.drop 4` (the `%q` load).

**Rule 6:** the wild := false negative at the same program is `CallRetWildReachedF6.g8cs_ret_wild`
(`LockF6 … false` fails at the pop) and G8CalleeWildLock's `not_lock_store`.
-/

namespace Equiv.Whole.CallRetResumeG8csF6
open Equiv.Whole.RunHypG8csF6 (csP csV csM csPutDf csMainDf csPutB0 csMainB0 inF6_cs lower_cs corrP_cs
  cs_facts putName_ne_main G8csFacts runHypF6_g8cs_of callPut)

/-- **`WalkStep6 … true` from the full-F6 step parts** (`GlueF6Full.blockLockF6F_of_parts`'s walk), at
an oracle that never answers `1`. -/
theorem walkStep6W_of_parts {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hS : Equiv.Whole.GlueF6Full.StepParts6F p ws m) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (hLO : ∀ n, o.int n ≠ 1) : Equiv.Whole.RelF6Lock.WalkStep6 p ws m F genv o true :=
  Equiv.Whole.WalkStepF6.walk_step6 p ws m F genv o (hS.op F genv o hLO) (hS.ptrOp F genv o hLO)
    (hS.alloca F genv o hLO) (hS.load F genv o hLO) (hS.store F genv o hLO)
    (Equiv.Whole.WalkStepF6.intrStep6_of_split p ws m F genv o (hS.memIntr F genv o hLO)
      (hS.otherIntr F genv o hLO))

/-- **A reached `R_F6R … true` at g8_callee_store's `call void @put`, or LLVM2Lean UB (open);
conditional on `hI`**: from `@main`'s entry pair, both sides' real runs reach the `call` (the entry
block's code after its first three instructions, `alloca`, `alloca`, `ptrtoint`) in
`R_F6R … true`, or LLVM2Lean's rest of the block is UB. -/
theorem g8cs_call_rf6_reached (file : String) (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      CorrWith ws (Equiv.Corr.lower csP) csM ∧ mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ : MemMap) (y : VPos), y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ y cv
          (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n) true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s'))) := by
  letI : Who := Who.main
  have hp := inF6_cs
  have hc := corrP_cs
  obtain ⟨ws, hC⟩ := hc.1
  have hrun := runHypF6_g8cs_of hI
  have ha := hrun.2.1
  obtain ⟨hE, df, f, fn, hdf, -, -, hname, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    (Equiv.Whole.EntryF6Ptr.entryOf_scopedP
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry csP csM trivial hp hc ha)
  obtain ⟨hdfs, -, -, -, hfind, hargs0, hnPut, -⟩ := cs_facts
  have hdf' := hdf
  rw [lower_cs, hdfs] at hdf'
  have hdfe : df = csMainDf := by
    rcases f with _ | _ | f
    · simp at hdf'; subst hdf'; exact absurd (hnPut ▸ hname) putName_ne_main
    · simpa using hdf'.symm
    · simp at hdf'
  subst hdfe
  have hb0e : b0 = csMainB0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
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
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc)) csP csM trivial hp hc ha
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp csM file hE
  obtain ⟨σ1, σ2, va, f', s1, μ0, hx0, hfv, hchk, hpa', hal, hst, hi, hFT, hfs0, hls0, hh1, ha1, hac1,
    hf', hM, hAF, hNS, hNH, hPG, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt csMainDf csMainB0 f fn hdf hf hmi hb0 hargs0 hty _ he (oracleOf6 csP csM file) hstart
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickInit6Stmt csM f fn hmi hf hty s0
    (oracleOf6 csP csM file) s1 [] hi
  rw [← hT1] at hOF
  have hReach : Reach6 csP F (mainPos0 csMainDf csMainB0 s0 σ2 va) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := GlueF6Step.R_F6_main_entry0 csP ws csM hC hp csMainDf csMainB0 f fn hdf hf hb0
    hargs0 hty (oracleOf6 csP csM file) F s0 σ2 va f' s1 μ0 hFT ha1 hf' hM hAF hNS hNH hPG hLT hGI hGL
    hLogI hMLG hCG hUO hBK hpadF hac1 hMP hOF
    (Equiv.Whole.RelF4.os_of_run (LLVM2Lean.IR.keepsOs_initModule _) hi rfl)
  have hLO : ∀ n, (oracleOf6 csP csM file).int n ≠ 1 :=
    (Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp ha).1
  have hW : Equiv.Whole.RelF6Lock.WalkStep6 csP ws csM F s0.2.2 (oracleOf6 csP csM file) true :=
    walkStep6W_of_parts (Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W hp hc hC hrun) F s0.2.2 _ hLO
  have hcode : (mainPos0 csMainDf csMainB0 s0 σ2 va).top.code =
      csMainB0.blk_code.take 3 ++ csMainB0.blk_code.drop 3 :=
    (List.take_append_drop 3 _).symm
  have hnc : Equiv.Whole.RelF4.nUCalls (csMainB0.blk_code.take 3) = 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, mdC, m5, m6, m7, hblk⟩ := cs_facts
    rw [hblk]
    simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
  refine ⟨ws, F, s0.2.2, f, fn, s1, n0, entryMainV csMainDf csMainB0 s0 σ2 va, hC, hmi, hf, hi, ?_⟩
  rcases Equiv.Whole.ReachDriverF6.reach_driver6 csP ws csM F s0.2.2 (oracleOf6 csP csM file) hrun hW
      ⟨hR0.toWild true, hReach⟩ _ _ hcode hnc with ⟨μ', x', -, -, hxc, hc', hR'⟩ | hub
  · exact .inl ⟨μ', x', hxc, hc', hR'⟩
  · exact .inr hub

/-- **The step at g8_callee_store's reached `call`**: from `R_F6R … true` at a reached position, full
F6's block lock (`GlueF6FullParts.blockLock6F_of_F6W`) gives `StepF6 … true`. Its excused
alternatives are refuted (`ExcusedVG`/`ExcusedV6` by `RunHypF6`, `ExcusedL4` by `LibOk`, `LibStep6`
because g8_callee_store has no declarations). What is left is (a) the call alternative: a callee
position `x1`, one frame deeper and reached from `x`, related at `wild := true`; (b) LLVM2Lean UB; or
(c) LLVM2Lean's rest returns `ok` whatever the callee's meaning `X` is (the `ret`/`jump`
alternatives; open, see the module docstring). -/
theorem g8cs_call_step (file : String) {ws : List FnWit} {F : FTab} {genv : rmap dvalue} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (hC : CorrWith ws (Equiv.Corr.lower csP) csM)
    (hrun : RunHypF6 csP)
    (hR : R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ x cv cl true) :
    (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), μ.Le μ1 ∧
      VSteps6 (Equiv.Corr.lower csP) F x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) ∨
    (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl.run X = .ret [] (.ok r, s')) := by
  have hp := inF6_cs
  have hc := corrP_cs
  have hLib := Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp hrun.2.1
  have hS := Equiv.Whole.GlueF6FullParts.blockLock6F_of_F6W hp hc hC hrun F genv
    (oracleOf6 csP csM file) hLib.1 μ x cv cl hR
  have hnb : ∀ z, VSteps6 (Equiv.Corr.lower csP) F x z → ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
    fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR.2 hz)
  rcases hS with (h1 | h2 | h3 | h4 | h5) | h6 | h7 | h8 | h9
  · obtain ⟨v, w, st', s', μ', -, -, -, hL, -⟩ := h1
    exact .inr (.inr ⟨_, s', hL⟩)
  · obtain ⟨-, msg', s', -, hL⟩ := h2
    exact .inr (.inl ⟨msg', s', hL⟩)
  · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := h3
    exact .inr (.inr ⟨_, s', hL⟩)
  · obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, hle1, x1, hx1, hl1, -, hent, -⟩ := h4
    obtain ⟨n, hR1⟩ := hent
    exact .inl ⟨μ1, x1, _, _, hle1, hx1, hl1, hR1⟩
  · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 h5
    exact absurd hb (hnb z hz)
  · obtain ⟨z, hz, -, hb⟩ := h6
    exact absurd hb (hnb z hz)
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h7
    obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
    obtain ⟨-, -, hnd, -⟩ := cs_facts
    rw [lower_cs, hnd] at hvd
    simp [Equiv.Corr.keptDecls] at hvd
  · exact absurd h8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib cl)
  · obtain ⟨-, msg', s', -, hL⟩ := h9
    exact .inr (.inl ⟨msg', s', hL⟩)

/-- **@put's entry, reached at `wild := true`** (`g8cs_call_rf6_reached` then `g8cs_call_step`): the
real `initModule` and @main run reach a position one frame deep (@put's entry, after @main's
`call @put`) with `R_F6R … true` and the callee's LLVM2Lean segment; or LLVM2Lean is UB on @main's
prefix or at the call; or LLVM2Lean's rest returns `ok` at the call (the ret/jump alternatives of the
lock at a `call`, not refuted here; module docstring). Conditional on `hI`. -/
theorem g8cs_callee_rf6_reached (file : String) (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s'))) := by
  obtain ⟨ws, F, genv, f, fn, s1, n, _cv, hC, hmi, hf, hi, h⟩ := g8cs_call_rf6_reached file hI
  refine ⟨ws, F, genv, f, fn, s1, n, hmi, hf, hi, ?_⟩
  rcases h with ⟨μ, y, hy, -, hR⟩ | hub
  · rcases g8cs_call_step file hC (runHypF6_g8cs_of hI) hR with
      ⟨μ1, x1, cv1, cl1, -, -, hl1, hR1⟩ | hub | hok
    · exact .inl ⟨μ1, x1, cv1, cl1, by rw [hl1, hy]; rfl, hR1⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr hok)
  · exact .inr (.inl hub)

/-- **@put's walk to its `ret void`, at `wild := true`**: from any `R_F6R … true` of `csP` inside a
call (`x.callers ≠ []`, so `x` is in @put by `cs_twoFrame`), `reach_driver6` walks the rest of
@put's block (`inttoptr`, `store`; no call) to the terminator, at the same callers and with the same
LLVM2Lean segment; or LLVM2Lean's segment is UB. -/
theorem g8cs_put_walk (file : String) {ws : List FnWit} {F : FTab} {genv : rmap dvalue} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (hC : CorrWith ws (Equiv.Corr.lower csP) csM)
    (hrun : RunHypF6 csP) (hx : x.callers ≠ [])
    (hR : R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ x cv cl true) :
    (∃ (μ' : MemMap) (y : VPos), μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower csP) F x y ∧
      y.callers = x.callers ∧ y.top.code = [] ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ' y cv cl true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) := by
  have hp := inF6_cs
  have hc := corrP_cs
  have hLO : ∀ n, (oracleOf6 csP csM file).int n ≠ 1 :=
    (Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp hrun.2.1).1
  have hW : Equiv.Whole.RelF6Lock.WalkStep6 csP ws csM F genv (oracleOf6 csP csM file) true :=
    walkStep6W_of_parts (Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W hp hc hC hrun) F genv _ hLO
  have hG : Equiv.Whole.ReachTwoFrameF6.InDef csPutDf x.top := by
    rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hR.2 with ⟨h0, -⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
    · exact absurd h0 hx
    · exact hG
  obtain ⟨b, hb, k, hk⟩ := Equiv.Whole.ReachTwoFrameF6.inDef_drop hG
  obtain ⟨-, -, -, -, -, -, -, -, hgb, -, -, -, ⟨mdI, mdS, hpb⟩, -⟩ := cs_facts
  rw [hgb] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  have hcode : x.top.code = x.top.code ++ [] := (List.append_nil _).symm
  have hnc : Equiv.Whole.RelF4.nUCalls x.top.code = 0 := by
    rw [hk, hpb]
    rcases k with _ | _ | _ | k <;>
      simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
  rcases Equiv.Whole.ReachDriverF6.reach_driver6 csP ws csM F genv (oracleOf6 csP csM file) hrun hW
      hR _ _ hcode hnc with ⟨μ', y, hle, hxy, hyc, hyc', hR'⟩ | hub
  · exact .inl ⟨μ', y, hle, hxy, hyc, hyc', hR'⟩
  · exact .inr hub

/-- **@put's `ret void`, reached at `wild := true`** (`g8cs_callee_rf6_reached` then `g8cs_put_walk`):
the real `initModule` and @main run reach a position inside the call (one frame deep) at a
terminator (`y.top.code = []`, @put's `ret void`, the pop) with `R_F6R … true`; or one of the
disclosed LLVM2Lean alternatives: UB on @main's prefix or at the call, `ok` at the call (ret/jump
alternatives of the lock at a `call`), or UB in @put's segment (`cl1`, the callee's segment the lock
relates to @put's entry). Conditional on `hI`.

"@put's `ret void`" here means `y.callers.length = 1 ∧ y.top.code = []`. That identifies @put's
terminator only through the program's shape: csP has a single callee and no position is two frames
deep (`cs_twoFrame`), so a one-frame-deep position with empty code is @put's `ret void`. -/
theorem g8cs_put_ret_rf6_reached (file : String) (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ1 : MemMap) (y : VPos) (cv1 : SegV) (cl1 : SegL), y.callers.length = 1 ∧ y.top.code = [] ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 y cv1 cl1 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s')) ∨
      (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
        ∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s'))) := by
  obtain ⟨ws, F, genv, f, fn, s1, n, _cv, hC, hmi, hf, hi, h⟩ := g8cs_call_rf6_reached file hI
  have hrun := runHypF6_g8cs_of hI
  refine ⟨ws, F, genv, f, fn, s1, n, hmi, hf, hi, ?_⟩
  rcases h with ⟨μ, y, hy, -, hR⟩ | hub
  · rcases g8cs_call_step file hC hrun hR with ⟨μ1, x1, cv1, cl1, -, -, hl1, hR1⟩ | hub | hok
    · have hl : x1.callers.length = 1 := by rw [hl1, hy]; rfl
      have hx1 : x1.callers ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
      rcases g8cs_put_walk file hC hrun hx1 hR1 with ⟨μ2, y2, -, -, hyc, hyt, hR2⟩ | hub1
      · exact .inl ⟨μ2, y2, cv1, cl1, by rw [hyc]; exact hl, hyt, hR2⟩
      · exact .inr (.inr (.inr ⟨μ1, x1, cv1, cl1, hl, hR1, hub1⟩))
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl hok))
  · exact .inr (.inl hub)

/-- **The resume into @main, at `wild := true`** (rule-6 target): from `R_F6R … true` at
an @main position (`x.callers = []`) whose lock steps by the call alternative, the callee's entry
pair is walked through @put's block (`walkSteps6_R`) to its `ret void`, the lock there steps by its
return alternative (alternative 1), and that return is fed to the call alternative's `hres`. The
result is a position `x2` back in @main (`x2.callers = []`) with `R_F6R … true`, reached from `x`
**through the callee**: `x` steps to a position `x1` one frame deep (`x1.callers.length = 1`, @put's
entry), and `x1` steps to `x2`. So `x2` is not `x` itself; the path leaves @main and comes back.
Otherwise one of the disclosed LLVM2Lean alternatives holds: UB or `ok` of @main's segment at `x`,
or, at a callee position `x1` related with `R_F6R … true`, UB or `ok` of @put's segment (the
lock's jump alternative at @put's `ret void`, not refuted here). The call alternative at @put's
terminator is refuted by `cs_twoFrame` (no position is two frames deep). -/
theorem g8cs_resume (file : String) {ws : List FnWit} {F : FTab} {genv : rmap dvalue} {μ : MemMap}
    {x : VPos} {cv : SegV} {cl : SegL} (hC : CorrWith ws (Equiv.Corr.lower csP) csM)
    (hrun : RunHypF6 csP) (hx : x.callers = [])
    (hR : R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ x cv cl true) :
    (∃ (μ2 : MemMap) (x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
      VSteps6 (Equiv.Corr.lower csP) F x x1 ∧ x1.callers.length = 1 ∧
      VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
    (∃ (msg' : String) (s' : St), ∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) ∨
    (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl.run X = .ret [] (.ok r, s')) ∨
    (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
      R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
      ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
       (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s')))) := by
  have hp := inF6_cs
  have hc := corrP_cs
  have hLib := Equiv.Whole.GlueF6OracleParts.libOk6Stmt csP csM file hp hrun.2.1
  have hlock := Equiv.Whole.GlueF6FullParts.blockLock6F_of_F6W hp hc hC hrun F genv
    (oracleOf6 csP csM file) hLib.1
  have hS := hlock μ x cv cl hR
  have hnb : ∀ z, VSteps6 (Equiv.Corr.lower csP) F x z → ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
    fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR.2 hz)
  rcases hS with (h1 | h2 | h3 | h4 | h5) | h6 | h7 | h8 | h9
  · obtain ⟨v, w, st', s', μ', -, -, -, hL, -⟩ := h1
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨-, msg', s', -, hL⟩ := h2
    exact .inr (.inl ⟨msg', s', hL⟩)
  · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := h3
    exact .inr (.inr (.inl ⟨_, s', hL⟩))
  · obtain ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, hle1, x1, hxx1, hl1, -, ⟨n0, hent⟩, hres⟩ := h4
    have hl : x1.callers.length = 1 := by rw [hl1, hx]; rfl
    have hx1 : x1.callers ≠ [] := fun h0 => by rw [h0] at hl; simp at hl
    -- @put's walk to its terminator
    have hp' := inF6_cs
    have hLO := hLib.1
    have hW : Equiv.Whole.RelF6Lock.WalkStep6 csP ws csM F genv (oracleOf6 csP csM file) true :=
      walkStep6W_of_parts (Equiv.Whole.GlueF6FullParts.stepParts6F_of_F6W hp' hc hC hrun) F genv _ hLO
    have hG : Equiv.Whole.ReachTwoFrameF6.InDef csPutDf x1.top := by
      rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hent.2 with ⟨h0, -⟩ |
        ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩
      · exact absurd h0 hx1
      · exact hG
    obtain ⟨b, hb, k, hk⟩ := Equiv.Whole.ReachTwoFrameF6.inDef_drop hG
    obtain ⟨-, -, -, -, -, -, -, -, hgb, -, -, -, ⟨mdI, mdS, hpb⟩, -⟩ := cs_facts
    rw [hgb] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    have hnc : Equiv.Whole.RelF4.nUCalls x1.top.code = 0 := by
      rw [hk, hpb]
      rcases k with _ | _ | _ | k <;>
        simp [Equiv.Whole.RelF4.nUCalls, Equiv.Whole.RelF4.isUCall]
    rcases Equiv.Whole.ReachDriverF6.walkSteps6_R csP ws csM F genv (oracleOf6 csP csM file) hent
        x1.top.code [] (Equiv.Whole.ReachDriverF6.preSteps6_of_walkStep6 csP ws csM F genv _ hW hnc)
        (List.append_nil _).symm with
      ⟨μ2, y, hle2, hxy, hcy, hlogy, hyt, hR2⟩ | ⟨-, msg', s', -, hL⟩ | ⟨z, hz, -, hb⟩
    · -- the lock at @put's `ret void`
      have hnb2 : ∀ z, VSteps6 (Equiv.Corr.lower csP) F y z →
          ¬ GlueF6Step.Bad6 (Equiv.Corr.lower csP) F z :=
        fun z hz => GlueF6Step.runHypF6_not_bad6 hrun (Equiv.Whole.F6Mutations.Reach6.steps hR2.2 hz)
      rcases hlock μ2 y _ _ hR2 with (g1 | g2 | g3 | g4 | g5) | g6 | g7 | g8 | g9
      · obtain ⟨v, w, st', s', μ', hV, ⟨⟨fm, hfm⟩, hls⟩, hgl, hL, hFB, hle, hval, hwk, hMI, hSK, hFK, hKG,
          hAF, y', hyy', hy'c, hy't, hrt, hLE, hLM, hSL, hAI, hLK⟩ := g1
        obtain ⟨x2, hx2, hx2c, -, n', -, hR3⟩ :=
          hres μ' v w st' fm s' y' (hle2.trans hle) hval hwk
            (Equiv.Whole.F6Mutations.vsteps6_trans hxy hyy') (hy'c.trans hcy) hy't hrt hfm hls hgl hFB hAF
            (hMI fm hfm) hSK hFK hKG (hlogy.trans hLE) hLM hSL hAI hLK
        refine .inl ⟨μ', x1, x2, _, _, hxx1, hl, ?_, hx2c.trans hx, hR3⟩
        exact Equiv.Whole.F6Mutations.vsteps6_trans hxy
          (Equiv.Whole.F6Mutations.vsteps6_trans hyy' (.step hx2 (.refl _)))
      · obtain ⟨-, msg', s', -, hL⟩ := g2
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
      · obtain ⟨-, -, -, j', s', -, -, -, hL, -⟩ := g3
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inr ⟨_, s', hL⟩⟩))
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, x3, _, hl3, _, ⟨_, hR3⟩, _⟩ := g4
        rcases Equiv.Whole.RunHypG8csF6.cs_twoFrame hR3.2 with ⟨h0, -⟩ |
          ⟨cl3, -, -, -, -, -, -, -, -, h0, -⟩
        · rw [h0, hcy] at hl3; rw [hl] at hl3; simp at hl3
        · rw [h0, hcy, hl] at hl3; simp at hl3
      · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 g5
        exact absurd hb (hnb2 z hz)
      · obtain ⟨z, hz, -, hb⟩ := g6
        exact absurd hb (hnb2 z hz)
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := g7
        obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
        obtain ⟨-, -, hnd, -⟩ := cs_facts
        rw [lower_cs, hnd] at hvd
        simp [Equiv.Corr.keptDecls] at hvd
      · exact absurd g8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib _)
      · obtain ⟨-, msg', s', -, hL⟩ := g9
        exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
    · exact .inr (.inr (.inr ⟨μ1, x1, _, _, hl, hent, .inl ⟨msg', s', hL⟩⟩))
    · exfalso
      exact GlueF6Step.runHypF6_not_bad6 hrun
        (Equiv.Whole.F6Mutations.Reach6.steps hent.2 hz) hb
  · obtain ⟨z, hz, -, hb⟩ := Equiv.Whole.EndsF6.excusedVG_excusedV6 h5
    exact absurd hb (hnb z hz)
  · obtain ⟨z, hz, -, hb⟩ := h6
    exact absurd hb (hnb z hz)
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, -, -, -, d, dc, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := h7
    obtain ⟨vd, hvd, -⟩ := hC.decl_at hd
    obtain ⟨-, -, hnd, -⟩ := cs_facts
    rw [lower_cs, hnd] at hvd
    simp [Equiv.Corr.keptDecls] at hvd
  · exact absurd h8 (Equiv.Whole.GlueF4.libOk_not_excusedL4 hLib cl)
  · obtain ⟨-, msg', s', -, hL⟩ := h9
    exact .inr (.inl ⟨msg', s', hL⟩)

/-- **The resume into @main, reached at `wild := true` on both real runs**
(`g8cs_call_rf6_reached` then `g8cs_resume`). The real `initModule` and @main run reach the call
position `y` (`csMainB0.blk_code.drop 3`), step from it to a position `x1` one frame deep (@put),
and from `x1` to a position `x2` back in @main (`callers = []`) after @put's `ret void`, with
`R_F6R … true` at `x2`. Otherwise one of
the disclosed LLVM2Lean alternatives holds: UB on @main's prefix or at the call, `ok` at the call,
or UB or `ok` of @put's segment at a related callee position. Conditional on `hI`. -/
theorem g8cs_resume_rf6_reached (file : String) (hI : ∀ F x, Reach6 csP F x → G8csFacts x) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat),
      mainIdx csM = some f ∧ csM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule csM : M Unit)).run (oracleOf6 csP csM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ2 : MemMap) (y x1 x2 : VPos) (cv2 : SegV) (cl2 : SegL),
        y.callers = [] ∧ y.top.code = csMainB0.blk_code.drop 3 ∧
        VSteps6 (Equiv.Corr.lower csP) F y x1 ∧ x1.callers.length = 1 ∧
        VSteps6 (Equiv.Corr.lower csP) F x1 x2 ∧ x2.callers = [] ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ2 x2 cv2 cl2 true) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s')) ∨
      (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X,
        (GlueF4.entryL4 csM (oracleOf6 csP csM file) f fn [] s1 n).run X = .ret [] (.ok r, s')) ∨
      (∃ (μ1 : MemMap) (x1 : VPos) (cv1 : SegV) (cl1 : SegL), x1.callers.length = 1 ∧
        R_F6R csP ws csM F genv (oracleOf6 csP csM file) μ1 x1 cv1 cl1 true ∧
        ((∃ (msg' : String) (s' : St), ∀ X, cl1.run X = .ret [] (.error (.ub msg'), s')) ∨
         (∃ (r : (Label × Env) ⊕ LLVM2Lean.IR.Ret) (s' : St), ∀ X, cl1.run X = .ret [] (.ok r, s'))))) := by
  obtain ⟨ws, F, genv, f, fn, s1, n, _cv, hC, hmi, hf, hi, h⟩ := g8cs_call_rf6_reached file hI
  have hrun := runHypF6_g8cs_of hI
  refine ⟨ws, F, genv, f, fn, s1, n, hmi, hf, hi, ?_⟩
  rcases h with ⟨μ, y, hy, hyc, hR⟩ | hub
  · rcases g8cs_resume file hC hrun hy hR with
      ⟨μ2, x1, x2, cv2, cl2, hyx1, hl1, hx12, hx2, hR2⟩ | hub | hok | hcal
    · exact .inl ⟨μ2, y, x1, x2, cv2, cl2, hy, hyc, hyx1, hl1, hx12, hx2, hR2⟩
    · exact .inr (.inl hub)
    · exact .inr (.inr (.inl hok))
    · exact .inr (.inr (.inr hcal))
  · exact .inr (.inl hub)

end Equiv.Whole.CallRetResumeG8csF6

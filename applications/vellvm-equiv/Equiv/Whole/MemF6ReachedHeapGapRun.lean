import Equiv.Whole.ReachDriverF6
import Equiv.Whole.MemF6ReachedHeapGap
import Equiv.Whole.WalkLibF6
import Equiv.Whole.MemPtrsCodeF6W
import Equiv.Whole.RelocTestAA
import Equiv.Whole.ProvMonoRunF6
import Equiv.Whole.GlueF6General
import Equiv.Whole.GlueF6GeneralAssembly
import Equiv.Whole.MemPtrsEntry6Init
import Equiv.Whole.F6OracleAA
import Equiv.Whole.F6FullAA
import Equiv.Whole.F6FullAAExamples
import Equiv.Whole.AAHeapGapRunHyp
import Equiv.Whole.GlueF6OracleParts
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.RelF6EntryProof
import Equiv.Whole.OtherIntrMallocAA
import Equiv.Whole.AASinkExamples

/-!
# LLVM2Lean's real run at the head

`MemF6ReachedHeapGap.heap_gap_reachedAA` pairs Vellvm's reached state after heap_gap.ll's two
`malloc(8)`s with an LLVM2Lean memory **constructed** from `initModule`'s and two `Mem.malloc`s at
`Rq6AA`'s answers ("Vellvm-reached, LLVM2Lean memory constructed"). This file links that memory to
LLVM2Lean's **real** run: from `@main`'s entry pair, with the relocating oracle
`oracleOf6AA heap_gapP heap_gapM file` and LLVM2Lean's real `initModule` run to `s1`, both sides walk
the two `malloc(8)`s in the full-F6 lock at the relocating route (`Rq6AA`,
`AdAA (relocR heap_gapP F) relocK`, `Bad6AA`), with no new walk: the existing F6 Reach6/lockstep
machinery (`ReachDriverF6`'s `walkSteps6_R` at the route's parameters, `WalkLibF6.walkStep6On_of_lib`,
`OtherIntrMallocAA.mallocArm6Bad6AA`, `RelocTestAA.relocTest_relocR`).

* `walkSteps6G`/`walkSteps6G_R`: `ReachDriverF6.walkSteps6`/`walkSteps6_R` at any `Rq`, `Ad`, `Bx`
  (the same proofs; the originals fix the defaults `Rq6`, `AddrAgreeNoArgv`, `Bad6`).
* `r_F6_mapAdAt`: `GlueF6.r_F6_mapAd` with the implication needed at the position's map `μ.ι` only.
* `runHypF6X_AA_not_bad6AA`: `AAStmtProvisional.runHypF6AA_not_bad6AA`'s proof over
  `RunHypF6X (AddrAdmissibleAA p) p` alone (that lemma's proof never reads `NoRelocObs`, which
  heap_gap fails).
* `heap_gap_runlink`: on heap_gap.ll, from `hrun : RunHypF6X (F6FullAA.AddrAdmissibleAA heap_gapP)
  heap_gapP`, either some `μ`, `y` with `y.top.code = hgB0.blk_code.drop 2` (the first `ptrtoint` and
  the rest of the block) satisfy **`R_F6R heap_gapP ws heap_gapM F genv o μ y cv cl true Rq6AA
  (AdAA (relocR heap_gapP F) relocK)`**, where `cl` is `entryL4 heap_gapM o f fn [] s1 n`, the run
  of `@main` on LLVM2Lean's side, or `cl`'s run is UB. `R_F6R`'s `MemF6` conjunct is at `cl`'s
  memory after the two `malloc`s: the memory LLVM2Lean's real run reaches, unless that run is UB
  (the second disjunct stays in the conclusion). Vellvm's excused arm (`Bad6AA`) is refuted by
  `runHypF6X_AA_not_bad6AA`.
  - The entry is `GlueF6General.entryMain0F6_of_partsN`'s proof with `¬ BadPlaceInit` from
    `hrun`'s `AddrAdmissibleAA` (heap_gap is not `AddrAdmissible`:
    `F6Mutations.not_addrAdmissible_heap_gap`), and `MemF6InitF6Ext6.memF6_init_main0_ext6`'s map
    conjunct read as "no allocation mapped" (heap_gap has no global), which lifts the default `Ad` to
    `AdAA R relocK` for every `R` (as `MemF6ReachedHeapGap.memF6AA_entry0`).
* Rule 6. Instance: `heap_gap_runlink` itself (corpus, conditional on `hrun`) and
  `preSteps6_mallocs_hg` (the class covers both heads). Mutations: `mallocClass_stops_hg`
  (the third head, `ptrtoint`, is not in the `malloc` class, so this walk stops at `drop 2`), and
  `MemF6ReachedHeapGap.heap_gap_reached_default_fails` (the default `Ad` fails after relocation).

**Named gap.** `hrun` is a premise. No `RunHypF6X (AddrAdmissibleAA heap_gapP) heap_gapP` instance
exists yet; it is not refuted either (`F6FullAAExamples.not_noRelocObs_heap_gap` refutes
`RunHypF6AA heap_gapP`, whose extra conjunct `NoRelocObs` is not assumed here).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap PtrMap)
open Equiv.Corr (CorrWith CorrP FnWit VDef VBlock lower)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Req6 Entry6 OracleFrom6)
open Equiv.Whole.GlueF6Step (R_F6R ExcusedV6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.WalkStepF6 (WalkStep6On)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Whole.RelF6 (MemF6 AdAA AtBlockF6 MidBlockF6 R_F6 AddrAgreeNoArgv)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.F6OracleAA (Rq6AA oracleOf6AA)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemF6ReachedHeapGapRun

/-! ## The walk at any `Rq`, `Ad`, `Bx` -/

section Driver
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- `ReachDriverF6.PreSteps6` at the route's parameters `Rq`, `Ad`, `Bx`. -/
def PreSteps6G (wild : Bool) (Rq : VPos → List Req6) (Ad : PtrMap → Mem → Prop) (Bx : VPos → Prop)
    (pre : code dtyp) : Prop :=
  ∀ i ∈ pre, Equiv.Whole.RelF4.isUCall i = false ∧
    ∃ P : Equiv.Whole.RunHypF3.VInstrT → Prop,
      WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) ∧ P i

/-- **`ReachDriverF6.walkSteps6` at any `Rq`, `Ad`, `Bx`** (the same induction). -/
theorem walkSteps6G {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx : VPos → Prop} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (lower p) ws m F genv w d cv cl) (hLib : LibTable (lower p) F genv) :
    ∀ (pre c : code dtyp) {μ : MemMap} {x : VPos}, PreSteps6G p ws m F genv o wild Rq Ad Bx pre →
    SegAt F cv x → GlobalsInv μ (lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (lower p) genv cl.s0.mem →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    x.top.code = pre ++ c →
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Reach6 p F x' ∧ Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad)) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r →
        IntrUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (lower p) F x cv Bx := by
  intro pre
  induction pre with
  | nil =>
    intro c μ x _ hS _ _ hR hM hc
    exact .inl ⟨μ, x, MemMap.Le.refl μ, .refl x, rfl, Equiv.Whole.RunHypF3.LogExt.refl _, hc, hS, hR, hM⟩
  | cons i pre ih =>
    intro c μ x hPre hS hG hGL hR hM hc
    obtain ⟨hnc, P, hW, hP⟩ := hPre i (List.mem_cons_self ..)
    rcases hW hH hS hG hGL hLib hR hM i (pre ++ c) hc hnc hP with
      ⟨μ1, x1, hle, hst, hcal, hlog, hc1, hS1, hM1⟩ | hub | hex
    · have hR1 := Equiv.Whole.F6Mutations.Reach6.steps hR hst
      rcases ih c (fun j hj => hPre j (List.mem_cons_of_mem _ hj)) hS1
          (Equiv.Whole.RelF4.globalsInv_mono hle hG) (GlueF4.globalsLogInv_mono hle hGL) hR1 hM1 hc1 with
        ⟨μ2, x2, hle2, hst2, hcal2, hlog2, hc2, hS2, hR2, hM2⟩ | hub | ⟨y, hy, hSy, hBy⟩
      · exact .inl ⟨μ2, x2, hle.trans hle2, Equiv.Whole.F6Mutations.vsteps6_trans hst hst2,
          hcal2.trans hcal, hlog.trans hlog2, hc2, hS2, hR2, hM2⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, Equiv.Whole.F6Mutations.vsteps6_trans hst hy, hSy, hBy⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- **`ReachDriverF6.walkSteps6_R` at any `Rq`, `Ad`, `Bx`**: from an `R_F6R … wild Rq Ad`
position whose code is `pre ++ c`, the walk reaches `R_F6R … wild Rq Ad` at code `c`, or the segment
is UB, or it is excused (at `Bx`) from `x`. -/
theorem walkSteps6G_R {wild : Bool} {Rq : VPos → List Req6} {Ad : PtrMap → Mem → Prop}
    {Bx : VPos → Prop} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : R_F6R p ws m F genv o μ x cv cl wild Rq Ad) (pre c : code dtyp)
    (hPre : PreSteps6G p ws m F genv o wild Rq Ad Bx pre) (hc : x.top.code = pre ++ c) :
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧
      R_F6R p ws m F genv o μ' x' cv cl wild Rq Ad) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r →
        IntrUbLaw r → ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (lower p) F x cv Bx := by
  obtain ⟨⟨hS, d, w, hH, hG, hGL, hLib, hA⟩, hR⟩ := h
  have hM : Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) := by
    rcases hA with hA | hM
    · exact Equiv.Whole.RelF6Lock.atBlock_mid6Os _ ws m F genv o hH hA
    · exact hM
  rcases walkSteps6G p ws m F genv o hH hLib pre c hPre hS hG hGL hR hM hc with
    ⟨μ', x', hle, hst, hcal, hlog, hc', hS', hR', hM'⟩ | hub | hex
  · exact .inl ⟨μ', x', hle, hst, hcal, hlog, hc',
      ⟨⟨hS', d, w, hH, Equiv.Whole.RelF4.globalsInv_mono hle hG, GlueF4.globalsLogInv_mono hle hGL, hLib,
        .inr hM'⟩, hR'⟩⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr hex)

end Driver

/-! ## Changing `Ad` at the position's map only -/

section MapAd
variable {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
  {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
  {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
  {Ad Ad' : PtrMap → Mem → Prop}

/-- `GlueF6.atBlockF6_mapAd` with the implication at `μ.ι` only. -/
theorem atBlockF6_mapAdAt (hA : ∀ mem, Ad μ.ι mem → Ad' μ.ι mem)
    (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad) :
    AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild Ad' := by
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, vs, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with addr := hA _ h10.addr },
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩

/-- `GlueF6.midBlockF6_mapAd` with the implication at `μ.ι` only. -/
theorem midBlockF6_mapAdAt (hA : ∀ mem, Ad μ.ι mem → Ad' μ.ι mem)
    (h : MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv x? wild Ad' := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩ := h
  exact ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    { h12 with addr := hA _ h12.addr }, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩

/-- **`R_F6` along an implication of address agreements at `μ.ι`** (`GlueF6.r_F6_mapAd`'s proof). -/
theorem r_F6_mapAdAt {ws : List FnWit} {x : VPos} {Rq : VPos → List Req6}
    (hA : ∀ mem, Ad μ.ι mem → Ad' μ.ι mem) (h : R_F6 q ws m F genv o μ x cv cl wild Rq Ad) :
    R_F6 q ws m F genv o μ x cv cl wild Rq Ad' := by
  obtain ⟨hS, d, w, hH, hG, hGL, hLib, hA'⟩ := h
  refine ⟨hS, d, w, hH, hG, hGL, hLib, hA'.imp (fun hA0 => ?_) (fun hM0 => ?_)⟩
  · obtain ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, hU, ht⟩, ho⟩ := hA0
    exact ⟨lb, ρ, s, ⟨b, vb, sc0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9, { h10 with addr := hA _ h10.addr },
      h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hU, ht⟩, ho⟩
  · obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, ho⟩ := hM0
    exact ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
      { h12 with addr := hA _ h12.addr }, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hU, ht⟩, ho⟩

end MapAd

/-- **No mapped allocation lifts the default `Ad` to `AdAA R K`** (`RelF6.adAA_of_noArgv`,
`RegionsR.of_empty`; `MemF6ReachedHeapGap.memF6AA_entry0`'s step). -/
theorem adAA_of_empty {R : N → Prop} {K : Int} {ι : PtrMap} (hι : ∀ aid, ι.blockOf aid = none)
    (mem : Mem) (h : AddrAgreeNoArgv ι mem) : AdAA R K ι mem :=
  Equiv.Whole.RelF6.adAA_of_noArgv (fun aid e hb => by rw [hι aid] at hb; cases hb) h
    (Equiv.Whole.RelF6.Reloc.RegionsR.of_empty hι)

/-! ## heap_gap.ll -/

/-- **`RunHypF6X` at `AddrAdmissibleAA` rules out `Bad6AA` along `p`'s run**:
`AAStmtProvisional.runHypF6AA_not_bad6AA`'s proof, which reads only `RunHypF6AA`'s first conjunct,
stated over that conjunct. heap_gap needs this form: it fails `RunHypF6AA`'s `NoRelocObs`
(`F6FullAAExamples.not_noRelocObs_heap_gap`). -/
theorem runHypF6X_AA_not_bad6AA {p : Equiv.Fragment.Prog}
    (h : Equiv.Whole.F6.RunHypF6X (Equiv.Whole.F6FullAA.AddrAdmissibleAA p) p)
    {F : FTab} {x : VPos} (hx : Reach6 p F x) :
    ¬ Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F x := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨-, hP⟩, hS, hW, hU, hD, hM, -⟩ := h
  rintro ((b | b | b | b | b | b) | b | b | b | b | b | b)
  · exact h1 F x hx b
  · exact h2 F x hx b
  · exact h3 F x hx b
  · exact h4 F x hx b
  · exact h5 F x hx b
  · exact h6 F x hx b
  · exact hP F x hx b
  · exact (hS F x hx).1 b
  · exact hW F x hx b
  · exact hU F x hx b
  · exact hD F x hx b
  · exact hM F x hx b

section heapgap
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM lower_heap_gap inF6_heap_gap corrP_heap_gap)
open Equiv.Whole.F6Mutations (hg_facts hgDf hgB0 mallocI8 pId qId)
open Equiv.Whole.AASinkExamples (p2i aId bId hg_code)

/-- `malloc(8)` is a call of Vellvm's `malloc` intrinsic. -/
theorem libIntr_mallocI8 (x : raw_id) (mi : List (metadata dtyp)) :
    GlueF4.libIntr? (mallocI8 x mi) = some (string.ofString "malloc") := by
  simp only [GlueF4.libIntr?]; decide +kernel

/-- `malloc(8)` is not a user call. -/
theorem isUCall_mallocI8 (x : raw_id) (mi : List (metadata dtyp)) :
    Equiv.Whole.RelF4.isUCall (mallocI8 x mi) = false := by
  simp only [Equiv.Whole.RelF4.isUCall]; decide +kernel

/-- **Mutation** (rule 6): `ptrtoint` is not in the `malloc` class, so the class step used here
does not cover heap_gap's third head; the walk of this file stops at `drop 2`. -/
theorem mallocClass_p2i (d y : raw_id) (mi : List (metadata dtyp)) :
    GlueF4.libIntr? (p2i d y mi) ≠ some (string.ofString "malloc") := by
  simp [GlueF4.libIntr?]

/-- **Mutation** (rule 6), at heap_gap's code: the head after the two `malloc`s is a `ptrtoint`,
outside the `malloc` class. -/
theorem mallocClass_stops_hg : ∃ i c, hgB0.blk_code.drop 2 = i :: c ∧
    GlueF4.libIntr? i ≠ some (string.ofString "malloc") := by
  obtain ⟨m1, m2, m3, m4, c, hb, -, -⟩ := hg_code
  exact ⟨p2i aId pId m3, p2i bId qId m4 :: c, by rw [hb]; rfl, mallocClass_p2i _ _ _⟩

section Route
variable (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
  (o : Orc)

/-- **Instance** (rule 6): both `malloc(8)` heads of heap_gap's entry block have the route's class
step (`walkStep6On_of_lib` with `mallocArm6Bad6AA`, `relocTest_relocR`, `provGe2_reach6`). -/
theorem preSteps6_mallocs_hg (hC : CorrWith ws (lower heap_gapP) heap_gapM) {Adm : Prop}
    (hrun : Equiv.Whole.F6.RunHypF6X Adm heap_gapP) :
    PreSteps6G heap_gapP ws heap_gapM F genv o true Rq6AA
      (AdAA (Equiv.Whole.RelocTestAA.relocR heap_gapP F) relocK)
      (Equiv.Whole.AAStmtProvisional.Bad6AA (lower heap_gapP) F) (hgB0.blk_code.take 2) := by
  have hp := inF6_heap_gap
  have hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 heap_gapP F true :=
    Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W hp hrun.2.2.2.1 F
  have hW : WalkStep6On heap_gapP ws heap_gapM F genv o
      (fun i => GlueF4.libIntr? i = some (string.ofString "malloc")) true (Rq := Rq6AA)
      (Ad := AdAA (Equiv.Whole.RelocTestAA.relocR heap_gapP F) relocK)
      (Bx := Equiv.Whole.AAStmtProvisional.Bad6AA (lower heap_gapP) F) :=
    Equiv.Whole.WalkLibF6.walkStep6On_of_lib heap_gapP ws heap_gapM F genv o hC corrP_heap_gap hp hrun
      hMPS (fun _ h => ⟨_, h⟩)
      (Equiv.Whole.OtherIntrMallocAA.mallocArm6Bad6AA heap_gapP ws heap_gapM F genv o hC hp
        (Equiv.Whole.ProvGe2F6.provGe2_reach6 heap_gapP F)
        (Equiv.Whole.RelocTestAA.relocTest_relocR hp))
  obtain ⟨m1, m2, m3, m4, c, hb, -, -⟩ := hg_code
  rw [hb]
  intro i hi
  simp only [List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨isUCall_mallocI8 _ _, _, hW, libIntr_mallocI8 _ _⟩
  · exact ⟨isUCall_mallocI8 _ _, _, hW, libIntr_mallocI8 _ _⟩

end Route

set_option maxRecDepth 100000 in
/-- **heap_gap.ll: LLVM2Lean's real run reaches the relocating `MemF6` after both `malloc(8)`s, or
is UB** (conditional on `hrun`). From `@main`'s entry pair, with the relocating oracle
`oracleOf6AA heap_gapP heap_gapM file` and LLVM2Lean's real `initModule` run to `s1`, either some
`μ`, `y` with `y.top.code = hgB0.blk_code.drop 2` satisfy `R_F6R … true Rq6AA
(AdAA (relocR heap_gapP F) relocK)` against `cl = entryL4 heap_gapM o f fn [] s1 n` (`@main`'s run
on LLVM2Lean's side), or `cl`'s run is UB. -/
theorem heap_gap_runlink (file : String)
    (hrun : Equiv.Whole.F6.RunHypF6X (Equiv.Whole.F6FullAA.AddrAdmissibleAA heap_gapP) heap_gapP) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      Equiv.Whole.mainIdx heap_gapM = some f ∧ heap_gapM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule heap_gapM : M Unit)).run (oracleOf6AA heap_gapP heap_gapM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ : MemMap) (y : VPos), y.top.code = hgB0.blk_code.drop 2 ∧
        R_F6R heap_gapP ws heap_gapM F genv (oracleOf6AA heap_gapP heap_gapM file) μ y cv
          (GlueF4.entryL4 heap_gapM (oracleOf6AA heap_gapP heap_gapM file) f fn [] s1 n) true
          Rq6AA (AdAA (Equiv.Whole.RelocTestAA.relocR heap_gapP F) relocK)) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 heap_gapM (oracleOf6AA heap_gapP heap_gapM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s'))) := by
  letI : Who := Who.main
  have hp := inF6_heap_gap
  have hc := corrP_heap_gap
  obtain ⟨ws, hC⟩ := hc.1
  have hG := Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf
  obtain ⟨hE, df, f, fn, hdf, -, -, -, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6Ptr.entry_of_F6p hG.vEntry heap_gapP heap_gapM hp hc
  obtain ⟨hdfs, hgl, hfind, hargs0, -⟩ := hg_facts
  have hglob : (lower heap_gapP).m_globals = [] := by rw [lower_heap_gap, hgl]
  have hdf' := hdf
  rw [lower_heap_gap, hdfs] at hdf'
  have hdfe : df = hgDf := by
    rcases f with _ | f
    · simpa using hdf'.symm
    · simp at hdf'
  subst hdfe
  have hb0e : b0 = hgB0 := by rw [hfind] at hb0; exact (Option.some.inj hb0).symm
  subst hb0e
  have hty : fn.ty = ⟨[], .int 32, false⟩ := by
    rcases hcase with ⟨-, hty, -⟩ | ⟨hlen, -⟩
    · exact hty
    · rw [hargs0] at hlen; simp at hlen
  -- the relocating oracle from `@main`'s entry
  obtain ⟨⟨F, fv, a, s0, x0⟩, he, hstart, hOF⟩ :=
    Equiv.Whole.F6OracleAA.oracleFrom6_oracleOf6AA hp heap_gapM file hE
  let o := oracleOf6AA heap_gapP heap_gapM file
  -- the entry: `GlueF6General.entryMain0F6_of_partsN`'s proof, `¬ BadPlaceInit` from `hrun`
  have he0 := he
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  have hbad := hrun.2.1.1 F fv a s0 x0 h1 hVE hP4
  have hP4c := hP4
  obtain ⟨hV, hFT, hLT, rfl⟩ := hP4
  have hmain : hgDf ∈ (lower heap_gapP).m_definitions := List.mem_of_getElem? hdf
  have hn := Equiv.Whole.EntryF6.main_name_F6 hp hc hdf hmi
  have hVEc := hVE
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv, hb0', hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = hgDf := Equiv.Whole.RunHypF3.nodup_map_inj
    (Equiv.Whole.EntryF6.defs_nodup_F6 (Equiv.Whole.EntryF6.nodup_of_F6 hp)) hmain' hmain
    (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb0'
  cases hb0'
  have hcomb' : combine_lists_varargs (df_args hgDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs0]; rfl
  rw [hcomb'] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  obtain ⟨hfs0, hls0⟩ := Equiv.Whole.EntryF6Ptr.entry_frames_F6p hG.vEntry hp hc hgDf hmain hn hV
  obtain ⟨σ1', va', hal', σ2', hst', f'', hf''⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans hst')
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨s1, hrunL⟩ := (hG.lRet heap_gapP heap_gapM hp hc).1 o
  obtain ⟨hQ, hAF⟩ := (hG.lQuiet heap_gapP heap_gapM hp hc).1 o s1 hrunL
  have hNS := hG.noStack0 heap_gapP heap_gapM hp hc o s1 hrunL
  have hAS := (hG.allSane heap_gapP heap_gapM hp hc).1 o s1 hrunL
  have hMLG := (hG.memLog heap_gapP heap_gapM hp hc s0 hV).1 o s1 hrunL σ1 σ2 va hal hst hgDf hgB0
  -- (A) at `i32 @main()`, with its map conjunct
  obtain ⟨μ0, hMF, -, -, hPG, hGR, hGL, hpad, hLog, hCG, hinj, hB, hmapG, hargv, hvaV⟩ :=
    Equiv.Whole.MemF6InitF6Ext6.memF6_init_main0_ext6 heap_gapP heap_gapM hp hc
      Equiv.Whole.GlueF6GeneralAssembly.back0_leaf
      (Equiv.Whole.GlueF6GeneralAssembly.null0_leaf heap_gapP heap_gapM hp hc) _ he0 hbad o hstart s1
      hrunL σ1 σ2 va hal hst
  have hι : ∀ aid, μ0.ι.blockOf aid = none := by
    intro aid
    cases h : μ0.ι.blockOf aid with
    | none => rfl
    | some e =>
      obtain ⟨j, hj, -⟩ := hmapG aid e.1 e.2 h
      rw [hglob] at hj; exact absurd hj (Nat.not_lt_zero _)
  -- (C): `UnnamedOk6` and `MemPtrsLive6` (`MemPtrsEntry6Init.memF6InitMain0_of_ext6`'s proof)
  have hva : ∀ va' aid, x0.top.va = some va' → Equiv.Bridge.VPtr.aid? va' = some aid →
      Equiv.Bridge.VOnly μ0.ι μ0.vo aid := by
    intro va' aid hx hid
    have hx0' : x0 = _ := hx0
    rw [hx0'] at hx
    have e0 : va = va' := Option.some.inj hx
    subst e0
    obtain ⟨a2, h2⟩ := Equiv.Whole.EntryF6Init.alloca_aid (by decide +kernel)
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal)
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at h2
    subst h2
    simp only [Equiv.Bridge.VPtr.aid?, Option.some.injEq] at hid
    subst hid
    exact hvaV _ _ rfl rfl
  have hUO := Equiv.Whole.MemPtrsEntry6Init.unnamedOk6_initModule'
    (Equiv.Whole.MemPtrsEntry6Init.hR_of_corr hc.1) hrunL hinj hB hmapG (st := s0)
  have hMP := Equiv.Whole.MemPtrsEntry6F6.memPtrsLive6_entry_va6 hp
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc) F fv _ s0 x0 μ0 s1.mem
    (Equiv.Whole.MemPtrsEntry6Init.globsLive6_of_liveE hc.1 hGL) hVEc hP4c (hargv _ (Or.inl rfl))
    (hargv _ (Or.inr rfl)) hva
  have hx0' : x0 = mainPos0 hgDf hgB0 s0 σ2 va := hx0
  subst hx0'
  -- the oracle invariant at the entry position
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickInit6Stmt heap_gapM f fn hmi hf hty s0 o s1 [] hrunL
  simp only at hOF
  rw [← hT1] at hOF
  have hReach : Reach6 heap_gapP F (mainPos0 hgDf hgB0 s0 σ2 va) :=
    ⟨fv, _, s0, _, h1, hVEc, .refl _, hpin4, hgenv, hap, hP4c⟩
  obtain ⟨n0, hR0⟩ := Equiv.Whole.RelF6EntryProof.R_F6_main_entry0 (Rq := Rq6AA) heap_gapP ws heap_gapM
    hC hp hgDf hgB0 f fn hdf hf hb0 hargs0 hty o F s0 σ2 va f'' s1 μ0 hFT hQ.1 hf'' hMF hAF hNS
    (Equiv.Ops.noHeap_initModule_run heap_gapM hrunL).2 hPG hLT hGR hGL hLog hMLG hCG hUO
    (hAS.blockSane4 μ0) hpad hQ.2.2 hMP hOF
    (Equiv.Whole.RelF4.os_of_run (LLVM2Lean.IR.keepsOs_initModule _) hrunL rfl)
  have hR0' := r_F6_mapAdAt (Ad' := AdAA (Equiv.Whole.RelocTestAA.relocR heap_gapP F) relocK)
    (adAA_of_empty hι) hR0
  -- the walk over the two `malloc(8)`s
  have hcode : (mainPos0 hgDf hgB0 s0 σ2 va).top.code =
      hgB0.blk_code.take 2 ++ hgB0.blk_code.drop 2 :=
    (List.take_append_drop 2 _).symm
  refine ⟨ws, F, s0.2.2, f, fn, s1, n0, entryMainV hgDf hgB0 s0 σ2 va, hmi, hf, hrunL, ?_⟩
  rcases walkSteps6G_R heap_gapP ws heap_gapM F s0.2.2 o ⟨hR0'.toWild true, hReach⟩ _ _
      (preSteps6_mallocs_hg ws F s0.2.2 o hC hrun) hcode with
    ⟨μ', x', -, -, -, -, hc', hR'⟩ | ⟨-, msg', s', -, hub⟩ | ⟨y, hy, -, hBy⟩
  · exact .inl ⟨μ', x', hc', hR'⟩
  · exact .inr ⟨msg', s', hub⟩
  · exact absurd hBy (runHypF6X_AA_not_bad6AA hrun
      (Equiv.Whole.F6Mutations.Reach6.steps hReach hy))


set_option maxRecDepth 100000 in
/-- **`heap_gap_runlink` without `hrun`** (the unconditional corollary):
`hrun` is `AAHeapGapRunHyp.runHypF6X_aa_heap_gap`. On LLVM2Lean's real `initModule` run, `@main`'s
run reaches the relocating `MemF6` after both `malloc(8)`s, or is UB. -/
theorem heap_gap_runlink_uncond (file : String) :
    ∃ (ws : List FnWit) (F : FTab) (genv : rmap dvalue) (f : FnId) (fn : Func) (s1 : St) (n : Nat)
      (cv : SegV),
      Equiv.Whole.mainIdx heap_gapM = some f ∧ heap_gapM.funcs[f]? = some fn ∧
      (letI : Who := Who.main; (initModule heap_gapM : M Unit)).run (oracleOf6AA heap_gapP heap_gapM file)
        { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
      ((∃ (μ : MemMap) (y : VPos), y.top.code = hgB0.blk_code.drop 2 ∧
        R_F6R heap_gapP ws heap_gapM F genv (oracleOf6AA heap_gapP heap_gapM file) μ y cv
          (GlueF4.entryL4 heap_gapM (oracleOf6AA heap_gapP heap_gapM file) f fn [] s1 n) true
          Rq6AA (AdAA (Equiv.Whole.RelocTestAA.relocR heap_gapP F) relocK)) ∨
      (∃ (msg' : String) (s' : St), ∀ X,
        (GlueF4.entryL4 heap_gapM (oracleOf6AA heap_gapP heap_gapM file) f fn [] s1 n).run X =
          .ret [] (.error (.ub msg'), s'))) :=
  heap_gap_runlink file Equiv.Whole.AAHeapGapRunHyp.runHypF6X_aa_heap_gap

end heapgap

end Equiv.Whole.MemF6ReachedHeapGapRun

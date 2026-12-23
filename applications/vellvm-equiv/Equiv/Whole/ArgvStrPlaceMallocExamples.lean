import Equiv.Whole.ArgvStrPlaceMalloc
import Equiv.Whole.ArgvStrPlaceExamples
import Equiv.Whole.ReachRF6G7
import Equiv.Whole.MemF6ReachedHeapGap
import Equiv.Whole.HeapGapEntryKey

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
open Equiv.Corr (CorrWith CorrP FnWit VDef lower)
open Equiv.Whole.GlueF1 (SegV SegL entryV FunTable entryMainV)
open Equiv.Whole.GlueF3 (mainPos0)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (Entry6 initAns6 oracleOf6 Reach6 RunHypF6 VStep6 Rq6 OracleFrom6 BadPlace BadPlaceInit PlaceOk)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM heap_gapV lower_heap_gap inF6_heap_gap corrP_heap_gap)
open Equiv.Whole.F6Mutations (hg_facts hgDf hgB0 modF4_hg pId qId mallocI8 nk8)
open Equiv.Whole.ArgvStrEq (MidBlockF6At PlaceAt OpdVal)

/-!
# Rule-6 examples for `ArgvStrPlaceMalloc` (F4b)

* **Instance** (`hg_strPlace_malloc_entry`): on `heap_gap.ll`, with the oracle
  `oracleOf6 heap_gapP heap_gapM file`, F6's own entry pair at `@main`'s entry
  (`EntryF6Ptr.entry_of_F6p`, `GlueF6General.entryMain0F6_of_partsI` with `addrAdmInit_hg`,
  `F6.oracleFrom6_oracleOf6`, `GlueF6OracleParts.tickInit6Stmt`, `GlueF6Step.R_F6_main_entry0`, as
  in `ArgvStrPlaceAllocaExamples`) is a reached position (`Reach6`) whose LLVM2Lean side is a
  mid-block position (`MidBlockF6At`) and whose Vellvm head is `%p = call ptr @malloc(i64 8)`.
  The head's next key is `48` (`nk8`; `HeapGapEntryKey.heap_gap_entry_nk8`), which is 16-aligned, so the head is not `BadPlace`
  (`notBadPlace_malloc8`). Every premise of `strPlace_malloc_of_mid` then holds there, and its
  conclusion is stated, including the non-vacuity conjunct (the call's first operand has an `i64`
  value). The instance has no remaining premise. It exercises `strPlace_malloc_of_mid` only (`wild = false`). The program-level `RunHypF6`
  corollary `strPlace_malloc_of_mid6` has no closed instance, since no `malloc` program on the
  tree has a closed `RunHypF6`; it is the generic instance plus the corollary.
* **Mutation, same answer moved** (`not_placeAt_argvLow'`, cited from `ArgvStrPlaceExamples`): an
  answer at `argvLow` or above is not `PlaceAt`.
* **Mutation, `¬ BadPlace` needed** (`heap_gap_badPlace`): a reached `malloc` head of `heap_gap.ll`
  is `BadPlace` (`F6Mutations.heap_gap_reach_bad`).
* **Mutation, `RunHypF6` needed** (`not_runHypF6_heap_gap`): `heap_gap.ll` is not `RunHypF6`, so
  `strPlace_malloc_of_mid6`'s premise excludes it.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ArgvStrPlaceMallocExamples

theorem libIntr_malloc8 (y : raw_id) (m : List (metadata dtyp)) :
    Equiv.Whole.GlueF4.libIntr? (mallocI8 y m) = some (string.ofString "malloc") := by
  have h : string.ofString "malloc" = string% "malloc" := by decide +kernel
  rw [h]; rfl

/-- `¬ BadPlace` at a `malloc(8)` head whose Vellvm address is `PlaceOk`. -/
theorem notBadPlace_malloc8 (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp) (hyc : y.top.code = mallocI8 i mi :: ci)
    (hP : PlaceOk y.st.1 8 Equiv.Whole.F6.mallocAlignL (nk8 y.st).toInt) : ¬ BadPlace F y := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hif⟩)
  · rw [hyc] at hc; simp at hc
  · have hm8 : Equiv.Whole.GlueF4.headMalloc y =
        some (DTYPE_Base (DTYPE_I 64), Equiv.Whole.F6Mutations.c8) := by
      simp only [Equiv.Whole.GlueF4.headMalloc, hyc]; rw [if_pos (by decide +kernel)]
    rw [hm8] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hev8 : Equiv.Whole.RunHypF3.EvalTo F (some (DTYPE_Base (DTYPE_I 64))) Equiv.Whole.F6Mutations.c8
        y.st Equiv.Whole.F6Mutations.dv8 :=
      fun r _ k => Equiv.Sim.VInstr.VRun_atom r _ _ k _ _ (Equiv.Whole.F6Mutations.atom_c8 _)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev8
    have hvb' : vb = DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))) := by
      simp only [Equiv.Whole.F6Mutations.dv8, dvalue_to_dvalue_base] at hvb
      cases hvb; rfl
    subst hvb'
    have e : Equiv.Whole.RunHypF3.nextAddr y.st.1 Equiv.Whole.GlueF4.mallocAlign.toNat = (nk8 y.st).toInt := rfl
    rw [e] at hif
    have hn : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax
          (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))).toNat = 8 := by
      with_unfolding_all decide
    rw [hn] at hif
    exact hif hP


set_option maxRecDepth 100000 in
/-- `AddrAdmissible`'s initialisation arm on `heap_gap.ll` (as in `MemF6ReachedHeapGap.heap_gap_entryAA`). -/
theorem addrAdmInit_hg : Equiv.Whole.GlueF6General.AddrAdmInit heap_gapP := by
  intro F0 fv0 a0 s0' x0' _ _ hP
  obtain ⟨hdf, hgl, hfind, hargs, -⟩ := hg_facts
  have hM := modF4_hg
  have hba : mcfg_block_addresses (lower heap_gapP) = [] := by rw [lower_heap_gap]; decide +kernel
  have hni : ∀ d ∈ (lower heap_gapP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_heap_gap]; decide +kernel
  have hdin : ∀ d ∈ (lower heap_gapP).m_declarations,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
    rw [lower_heap_gap]; decide +kernel
  have hglob : (lower heap_gapP).m_globals = [] := by rw [lower_heap_gap, hgl]
  have hdefs : (lower heap_gapP).m_definitions = [hgDf] := by rw [lower_heap_gap, hdf]
  have hmain : hgDf ∈ (lower heap_gapP).m_definitions := by rw [hdefs]; exact List.mem_singleton_self _
  have hn : dc_name (df_prototype hgDf) = Name (string.ofString "main") := by
    rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl
  obtain ⟨F, fv, s0, -, -, -, -, -, hV, -, -, -, hintr, -, -, hA, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [heap_gapP] []) (lower heap_gapP) hgDf
      rfl hba hM.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain rfl := Equiv.Whole.GlueF4.vpre_det hV hP.1
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hV
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv', c, aid, hf, hl, hp, hbad⟩)
  · rw [hglob] at hg; simp at hg
  · rcases hf with hf | hf
    · rw [hdefs] at hf
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hf
      subst hf
      have hi := hni _ hmain
      have hm : (dc_name (df_prototype hgDf), DTYPE_Base DTYPE_Pointer) ∈
          Equiv.Ops.MainEntryF4.declTab ((lower heap_gapP).m_declarations ++
            (lower heap_gapP).m_definitions.map df_prototype) ++
          Equiv.Ops.MainEntryF4.globTab (lower heap_gapP).m_globals := by
        apply List.mem_append_left
        unfold Equiv.Ops.MainEntryF4.declTab
        exact List.mem_map.2 ⟨df_prototype hgDf, List.mem_filter.2
          ⟨List.mem_append_right _ (List.mem_map.2 ⟨hgDf, hmain, rfl⟩), by rw [hi]; rfl⟩, rfl⟩
      obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
      rw [hl'] at hl
      cases hl
      simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨mb, hmb⟩ := how 0 (by decide +kernel)
      have hlt := (hK _ _ hmb).2
      simp only [Z.toInt_ofInt] at hlt
      have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
      rcases hbad with h | h
      · unfold Equiv.Whole.F6.argvLow at h; omega
      · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
      rw [hintr d hd (hdin d hd)] at hl
      cases hl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **Instance** (`heap_gap.ll`): F6's entry pair at `@main` is a reached mid-block position whose
next Vellvm instruction is `%p = call ptr @malloc(i64 8)`. Its Vellvm address is `48`
(`HeapGapEntryKey.heap_gap_entry_nk8`), so the head is not `BadPlace`, every premise of
`strPlace_malloc_of_mid` holds there, and its conclusion is stated, with no remaining premise.
It exercises `strPlace_malloc_of_mid` only (`wild = false`); `strPlace_malloc_of_mid6` has no closed
instance, since no `malloc` program on the tree has a closed `RunHypF6`. -/
theorem hg_strPlace_malloc_entry (file : String) :
    ∃ (F : FTab) (genv : rmap dvalue) (μ : MemMap) (x : VPos) (w : FnWit)
      (d : VDef) (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop) (lb : Label) (isp : List Inst)
      (ρ : Env) (s : St) (m1 : List (metadata dtyp)) (c : code dtyp),
      Reach6 heap_gapP F x ∧ x.top.code = mallocI8 pId m1 :: c ∧
      MidBlockF6At (Equiv.Corr.lower heap_gapP) μ F heap_gapM (oracleOf6 heap_gapP heap_gapM file)
        genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower heap_gapP) d) cv cl
        (OracleFrom6 (VStep6 (Equiv.Corr.lower heap_gapP) F) Rq6
          (oracleOf6 heap_gapP heap_gapM file) x) inv (some x) false lb isp ρ s ∧
      (nk8 x.st).toInt = 48 ∧ ¬ BadPlace F x ∧
        ∃ (b : Block) (cc : LLVM2Lean.IR.Call) (isr : List Inst),
          cl.fn.blocks[lb]? = some b ∧ b.insts = isp ++ .call cc :: isr ∧
          b.insts[isp.length]? = some (.call cc) ∧
          (oracleOf6 heap_gapP heap_gapM file).int (FVM.HasTicks.tick s .int) ≠ 1 ∧
          (∃ (a : Arg) (k : BitVec 64), cc.args.head? = some a ∧
            OpdVal (oracleOf6 heap_gapP heap_gapM file) s ρ a.val (.int 64 (.val k))) ∧
          ∀ (a : Arg) (k : BitVec 64), cc.args.head? = some a →
            OpdVal (oracleOf6 heap_gapP heap_gapM file) s ρ a.val (.int 64 (.val k)) →
              PlaceAt s.mem k.toNat 16
                ((oracleOf6 heap_gapP heap_gapM file).int (FVM.HasTicks.tick s .int + 1)) := by
  letI : Who := Who.main
  have hp := inF6_heap_gap
  have hc := corrP_heap_gap
  obtain ⟨ws, hC⟩ := hc.1
  obtain ⟨hE, df, f, fn, hdf, -, -, -, -, -, -, -, hmi, hf, -, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6Ptr.entry_of_F6p
      (Equiv.Whole.GlueF6GeneralAssembly.partsN
        Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf).vEntry heap_gapP heap_gapM hp hc
  obtain ⟨hdfs, -, hfind, hargs0, m1, m2, cR, hcodeB, -⟩ := hg_facts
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
  have hEnt := Equiv.Whole.GlueF6General.entryMain0F6_of_partsI
    (Equiv.Whole.GlueF6GeneralAssembly.partsN Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf)
    heap_gapP heap_gapM hp hc addrAdmInit_hg
    (Equiv.Whole.GlueF6GeneralAssembly.memF6InitMain0_of_leaves
      ⟨Equiv.Whole.GlueF6GeneralAssembly.lRet6_leaf, Equiv.Whole.GlueF6GeneralAssembly.back0_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.backA_leaf, Equiv.Whole.GlueF6GeneralAssembly.noPad_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.noTail_leaf, Equiv.Whole.GlueF6GeneralAssembly.null0_leaf,
        Equiv.Whole.GlueF6GeneralAssembly.nullA_leaf⟩ heap_gapP heap_gapM hp hc
      (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 hp hc))
  obtain ⟨⟨F, fv, pa, s0, x0⟩, he, hstart, hOF⟩ := F6.oracleFrom6_oracleOf6 hp heap_gapM file hE
  obtain ⟨σ1, σ2, va, f', s1, μ0, hx0, hfv, hchk, hpa', hal, hst, hi, hFT, hfs0, hls0, hh1, ha1, hac1,
    hf', hM, hAF, hNS, hNH, hPG, hLT, hGI, hGL, hLogI, hMLG, hCG, hUO, hBK, hpadF, hMP⟩ :=
    hEnt hgDf hgB0 f fn hdf hf hmi hb0 hargs0 hty _ he (oracleOf6 heap_gapP heap_gapM file) hstart
  have h48 := Equiv.Whole.HeapGapEntryKey.heap_gap_entry_nk8 he
  obtain ⟨h1, hVE, hpin4, hgenv, hap, hP4⟩ := he
  simp only at h48 hx0 hfv hchk hpa' h1 hVE hpin4 hgenv hap hP4 hOF hFT hLT hGI hGL hLogI hMLG hCG hfs0 hls0
  subst hx0 hpa'
  have hT1 := Equiv.Whole.GlueF6OracleParts.tickInit6Stmt heap_gapM f fn hmi hf hty s0
    (oracleOf6 heap_gapP heap_gapM file) s1 [] hi
  rw [← hT1] at hOF
  have hReach : Reach6 heap_gapP F (mainPos0 hgDf hgB0 s0 σ2 va) :=
    ⟨fv, _, s0, _, h1, hVE, .refl _, hpin4, hgenv, hap, hP4⟩
  obtain ⟨n0, hR0⟩ := GlueF6Step.R_F6_main_entry0 heap_gapP ws heap_gapM hC hp hgDf hgB0 f fn
    hdf hf hb0 hargs0 hty (oracleOf6 heap_gapP heap_gapM file) F s0 σ2 va f' s1 μ0 hFT ha1 hf'
    hM hAF hNS hNH hPG hLT hGI hGL hLogI hMLG hCG hUO hBK hpadF hac1 hMP hOF
    (Equiv.Whole.RelF4.os_of_run (LLVM2Lean.IR.keepsOs_initModule _) hi rfl)
  obtain ⟨-, d, w, hH, -, -, -, hAM⟩ := hR0
  have hMid := hAM.elim (fun hA => Equiv.Whole.RelF6Lock.atBlock_mid6 _ ws heap_gapM F _ _ hH hA.toAt) (fun hM => hM.toMid)
  obtain ⟨lb, isp, ρ, s, hMA⟩ := Equiv.Whole.ArgvStrEq.midBlockF6_iff.1 hMid
  have hx : (mainPos0 hgDf hgB0 s0 σ2 va).top.code = mallocI8 pId m1 :: (mallocI8 qId m2 :: cR) := by
    show hgB0.blk_code = _
    exact hcodeB
  -- `PlaceOk` at the entry, from `KeysBelow` (`MemF6ReachedHeapGap.heap_gap_reachedAA`)
  have hM4 := modF4_hg
  have hba : mcfg_block_addresses (lower heap_gapP) = [] := by rw [lower_heap_gap]; decide +kernel
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM4 hba hP4.1
  have hK' := Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hal hst
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  have hnk := (Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK' 8).2
  have hnk' : (nk8 (mainPos0 hgDf hgB0 s0 σ2 va).st).toInt ≤
      (Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) + 13 : Nat) + 8 := hnk
  have hA : Equiv.Whole.F6.argvLow = 2 ^ 46 := rfl
  have hPO : (nk8 (mainPos0 hgDf hgB0 s0 σ2 va).st).toInt % 16 = 0 → PlaceOk _ 8 _ _ := fun h16 =>
    Equiv.Whole.OtherIntrMallocAA.placeOk_nk8 (mainPos0 hgDf hgB0 s0 σ2 va).st h16
      (by rw [hA]; omega)
  have h16 : (nk8 (mainPos0 hgDf hgB0 s0 σ2 va).st).toInt % 16 = 0 := by rw [h48]; decide
  have hNB := notBadPlace_malloc8 F _ pId m1 _ hx (hPO h16)
  exact ⟨F, s0.2.2, μ0, _, w, d, _, _, _, lb, isp, ρ, s, m1, _, hReach, hx, hMA, h48, hNB,
    Equiv.Whole.ArgvStrEq.strPlace_malloc_of_mid hC hp hH hMA hNB hx (libIntr_malloc8 _ _)⟩

/-- **Mutation, the answer moved to `argvLow`** (cited, `ArgvStrPlaceExamples.not_placeAt_argvLow`):
such an answer is never `PlaceAt`, so the instance's conclusion is a fact about `oracleOf6`'s
answer, not about the shape. -/
theorem not_placeAt_argvLow' (mem : LLVM2Lean.IR.Mem) (size align c : Nat)
    (hc : Equiv.Whole.F6.argvLow ≤ c) : ¬ PlaceAt mem size align c :=
  Equiv.Whole.ArgvStrPlaceExamples.not_placeAt_argvLow mem size align c hc

/-- **Mutation, `¬ BadPlace` needed** (`F6Mutations.heap_gap_reach_bad`): a reached `malloc` head of
`heap_gap.ll` is `BadPlace`, the case `strPlace_malloc_of_mid`'s `hB` excludes (one of its two
`malloc(8)` heads is not 16-aligned). -/
theorem heap_gap_badPlace : ∃ F x, Reach6 heap_gapP F x ∧ BadPlace F x :=
  Equiv.Whole.F6Mutations.heap_gap_reach_bad

/-- **Mutation for `strPlace_malloc_of_mid6`**: `heap_gap.ll` is not `RunHypF6` (its reached
`BadPlace` is `Bad6`'s second disjunct, `GlueF6Step.runHypF6_not_bad6`), so the corollary's
`RunHypF6`/`Reach6` premises are not vacuous: they exclude this program. -/
theorem not_runHypF6_heap_gap : ¬ RunHypF6 heap_gapP := fun h => by
  obtain ⟨F, x, hR, hB⟩ := heap_gap_badPlace
  exact GlueF6Step.runHypF6_not_bad6 h hR (.inr (.inl hB))

end Equiv.Whole.ArgvStrPlaceMallocExamples

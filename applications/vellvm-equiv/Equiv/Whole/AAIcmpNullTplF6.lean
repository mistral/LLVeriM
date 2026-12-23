import Equiv.Whole.AAIcmpNullRunHypF6
import Equiv.Whole.RunHypTplF6AA
import Equiv.Whole.GlueF6FullRet1
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.FnF4AggI64RunHypStore
import Equiv.Whole.RunHypF3frExamples
import Equiv.Whole.PrefixLockLegEntry
import Equiv.Whole.F6Examples
import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.RunHypG7wLateF6
import Equiv.Whole.AAWitnessRetTplSteps
import Equiv.Whole.RunHypTplF6OneBlock

/-!
# `icmp_null_wrap` meets the AA run hypotheses

Proves `AAIcmpNullRunHypF6.RunHypF6XIcmpNullStmt`:
`RunHypF6X (AddrAdmissibleAA icmp_null_wrapP) icmp_null_wrapP` (`runHypF6X_icmp_null_wrap`), and with
it `icmp_null_wrap_only_sink` without premise (`icmp_null_wrap_only_sink'`): of the AA run hypothesis
`F6FullAA.RunHypF6AA`, only `NoRelocObs` excludes `icmp_null_wrap.ll`.

The route is `RunHypTplF6AA.runHypF6X_AA_of_tpl` on the program's one block
(`%p`/`%q = malloc(i64 8)`, two flagless `getelementptr i8`, `icmp eq ptr %g2, null`, `zext`, `ret`):

* **Table** `NJ`: at index `k ≤ 1` (the two `malloc`s), Vellvm's keys are below
  `kbI k = lowBound + 13 + 16 k`. The entry gives `lowBound + 13` (`keysBelow_of_vpre`, then
  `F6Mutations.keysBelow_va`); the first `malloc(8)` runs to `malloc8St` (`malloc8_step`, `RunsTo.det`)
  and adds 16 (`keysBelow_malloc8`). The template's reach part is restated with `TplInstr` asked at
  non-calls only (`TplInstrN`, `reach6_tplN`, verbatim from `RunHypG7wLateF6`), since the
  `malloc` is a `TplLib` step.
* **Heads** (`inw_heads`): the `malloc`s by `headOk_malloc` (Vellvm's `nk8` is `8 mod 16`, so
  `BadPlaceAA` asks for `RelocOk`, or `0 mod 16`, so it asks for `PlaceOk` at 16; both hold under the
  key bound); `@malloc` is an unbound intrinsic at every reached position (`inw_unbound`). The two
  `getelementptr`s, the `icmp` and the `zext` by `headOk_op`: no access, no store, no `ptrtoint`, and
  the `getelementptr`s carry no flag, so neither `BadInbounds` nor `BadInboundsWild` applies. The
  empty suffix by `GlueF6FullRet1.headOk_nil`.
* **Initialisation** (`notBadPlaceInit_inw`): no global; `@main` is below `lowBound`, `@malloc` is
  unbound at the entry.

The shared pieces are not copied here; they are re-exported under this namespace, so
`AAIcmpNullTplF6.reach6_tplN` and the others still resolve:
* `TplInstrN`, `tinvN_step`, `tinvN_steps`, `reach6_tplN` from `RunHypG7wLateF6`;
* `malloc8_read_out`, `keysBelow_malloc8` from `AAWitnessRetTplSteps`;
* `KB`, `allocOk_kb`, `placeOk_malloc8`, `relocOk_malloc8`, `hl8`, `headMalloc_malloc8` from
  `AAWitnessRetHeadOk`.

`inw_intrUnbound`/`inw_unbound`, `inw_entry`, `inw_instr`, `inw_lib` and `inw_jump` are instances of
`RunHypTplF6OneBlock`'s one-block pieces (`NJ` is its two-`malloc(8)` table `NJ2`).
`headOk_malloc` stays here: it is `AAWitnessRetHeadOk.headOk_malloc` generalised to any module.
`notBadPlaceInit_inw_pin` is one application of `NotBadPlaceInitGen.notBadPlaceInit_gen`.
No `sorry`, no `native_decide`. Standard axioms only.
-/

namespace Equiv.Whole.AAIcmpNullTplF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.RunHypTplF6
open Equiv.Whole.AAIcmpNullProgF6
open Equiv.Whole.AARelocSinkF6 (ptrT cId)
open Equiv.Whole.RunHypTplF6AA (HeadOkAA)
open Equiv.Whole.F6OracleAA (BadPlaceAA)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The template's reach part, with `TplInstr` asked at non-calls only (`RunHypG7wLateF6`) -/

export Equiv.Whole.RunHypG7wLateF6 (TplInstrN tinvN_step tinvN_steps reach6_tplN)

/-! ## The program's block -/

abbrev rId : raw_id := Name (string% "r")
/-- `%r = zext i1 %c to i32`. -/
abbrev zextI (m : List (metadata dtyp)) : VInstrT :=
  ((IId rId, INSTR_Op (OP_Conversion (CONV_Pure (Zext false)) (DTYPE_Base (DTYPE_I 1))
    (EXP_Ident (ID_Local cId)) (DTYPE_Base (DTYPE_I 32)))), m)

set_option maxRecDepth 100000 in
theorem inw_code : ∃ m1 m2 mA mB mC mZ, icmp_null_wrapB0.blk_code =
    [mallocI8 pId m1, mallocI8 qId m2, gepI g1Id qId nA mA, gepI g2Id g1Id nB mB, icmpG2N mC, zextI mZ] ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem inw_term : ∃ iid t op md, icmp_null_wrapB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩

set_option maxRecDepth 100000 in
theorem inw_nouser : ∀ i ∈ icmp_null_wrapB0.blk_code,
    isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

theorem inw_globals : (lower icmp_null_wrapP).m_globals = [] := by
  rw [lower_icmp_null_wrap]; decide +kernel

theorem inw_hba : mcfg_block_addresses (lower icmp_null_wrapP) = [] := by
  rw [lower_icmp_null_wrap]; decide +kernel

set_option maxRecDepth 100000 in
theorem inw_hni : ∀ d ∈ (lower icmp_null_wrapP).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  rw [lower_icmp_null_wrap]; decide +kernel

set_option maxRecDepth 100000 in
theorem inw_decls : ∀ d ∈ (lower icmp_null_wrapP).m_declarations,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_icmp_null_wrap]; decide +kernel

set_option maxRecDepth 100000 in
theorem inw_decl_names : (lower icmp_null_wrapP).m_declarations.map dc_name = [Name (string% "malloc")] := by
  rw [lower_icmp_null_wrap]; decide +kernel

theorem inw_defs : (lower icmp_null_wrapP).m_definitions = [icmp_null_wrapDf] := by
  rw [lower_icmp_null_wrap]; exact icmp_null_wrap_facts.1

theorem inw_main : dc_name (df_prototype icmp_null_wrapDf) = Name (string.ofString "main") := by
  rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_null_wrapDf icmp_null_wrapV; rfl

set_option maxRecDepth 100000 in
theorem lowBound_inw : Equiv.Ops.MemInvInitF4.lowBound (lower icmp_null_wrapP) < 100 := by
  rw [lower_icmp_null_wrap]; decide +kernel

/-- `icmp_null_wrap.ll`'s layout: its one block. -/
def inwL : Layout icmp_null_wrapP where
  df := icmp_null_wrapDf
  b0 := icmp_null_wrapB0
  bs := [icmp_null_wrapB0]
  defs := inw_defs
  find0 := icmp_null_wrap_facts.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact inw_nouser i hi

/-! ## `@malloc` stays unbound -/

/-- `IntrUnbound` at every `VPre` state of `icmp_null_wrap` (`RunHypTplF6OneBlock.intrUnbound_of_static`,
as `PrefixLockLegEntry.intrUnbound_of_vpre`, from `ModF4` rather than `InF4`). -/
theorem inw_intrUnbound {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower icmp_null_wrapP) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower icmp_null_wrapP) s0.2.2 :=
  RunHypTplF6OneBlock.intrUnbound_of_static modF4_icmp_null_wrap inw_hba inw_hni inw_globals inw_defs inw_main hV

theorem inw_unbound {F : FTab} {x : VPos} (hR : Reach6 icmp_null_wrapP F x) :
    Maps.lookup (Name (string% "malloc")) (globals x.st) = none :=
  RunHypTplF6OneBlock.unbound_of_decl_names (fun _ hV => inw_intrUnbound hV) inw_decls inw_decl_names hR
    (List.mem_singleton_self _)

/-! ## `malloc(8)` keeps the keys bounded (`AAWitnessRetTplSteps`) -/

export Equiv.Whole.AAWitnessRetTplSteps (malloc8_read_out keysBelow_malloc8)

/-! ## The table -/

abbrev LBn : Nat := Equiv.Ops.MemInvInitF4.lowBound (lower icmp_null_wrapP)

/-- **The table**: at the two `malloc`s (`k ≤ 1`), Vellvm's keys are below `lowBound + 13 + 16 k`. -/
def NJ (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ 1 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 13 + 16 * k)

/-- The table's pieces are `RunHypTplF6OneBlock`'s two-`malloc(8)` table (`NJ` is `NJ2` here). -/
theorem inw_entry : TplEntry inwL NJ :=
  RunHypTplF6OneBlock.tplEntry_nj2 inwL modF4_icmp_null_wrap inw_hba icmp_null_wrap_facts.2.2.1

theorem inw_instr : TplInstrN inwL NJ := by
  obtain ⟨m1, m2, mA, mB, mC, mZ, hcode, -, -⟩ := inw_code
  exact RunHypTplF6OneBlock.tplInstrN_malloc8 inwL rfl ⟨_, _, _, hcode⟩

theorem inw_lib : TplLib inwL NJ := by
  obtain ⟨m1, m2, mA, mB, mC, mZ, hcode, hm1, -⟩ := inw_code
  exact RunHypTplF6OneBlock.tplLib_malloc8 inwL rfl ⟨_, _, _, hcode, hm1⟩

theorem inw_jump : TplJump inwL NJ := RunHypTplF6OneBlock.tplJump_of_ret inwL NJ rfl inw_term

/-- **Every reached position of `icmp_null_wrap.ll` satisfies the table.** -/
theorem inw_reach : ∀ F x, Reach6 icmp_null_wrapP F x → TInv inwL NJ x :=
  reach6_tplN inwL NJ inw_entry inw_instr inw_lib inw_jump

/-! ## The heads -/

/-! `KB`, `allocOk_kb`, `placeOk_malloc8`, `relocOk_malloc8`, `hl8` and `headMalloc_malloc8` are
`AAWitnessRetHeadOk`'s; they mention no module. -/
export Equiv.Whole.AAWitnessRetHeadOk (KB allocOk_kb placeOk_malloc8 relocOk_malloc8 hl8 headMalloc_malloc8)

section Heads
variable {F : FTab} {x : VPos}

set_option maxRecDepth 10000 in
/-- **`HeadOkAA` at `%y = malloc(i64 8)`** under keys below `B < 2^20` (as
`AAWitnessRetHeadOk.headOk_malloc`, for any module). -/
theorem headOk_malloc {q : mcfg dtyp} {y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = mallocI8 y m :: c)
    (hU : Maps.lookup (Name (string% "malloc")) (globals x.st) = none) (hK : KB x) :
    HeadOkAA q F x := by
  obtain ⟨B, hB1, hB2, hKB⟩ := hK
  have hM := headMalloc_malloc8 hc
  refine RunHypTplF6AA.HeadOkAA.ofMalloc hc hU ?_ ?_
  · rintro (⟨id, t, anns, md, c', n, tl, al, h, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hbad⟩)
    · rw [hc] at h; cases h
    · rw [hM] at hm
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
      simp only [dvalue_to_dvalue_base] at hvb
      cases hvb
      rw [FnF4AggI64RunHypStore.req8] at hbad
      split at hbad
      · rename_i h8
        exact hbad (relocOk_malloc8 hB1 (by omega) hKB h8 8 (Nat.le_refl _))
      · rename_i h8
        have hd8 : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
        have e : nextAddr x.st.1 GlueF4.mallocAlign.toNat = (nk8 x.st).toInt := rfl
        rw [e] at h8
        exact hbad (placeOk_malloc8 hB1 (by omega) hKB (by omega) 8 (Nat.le_refl _))
  · rintro ⟨t, e, v, vb, hm, hev, hvb, hnot⟩
    rw [hM] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    simp only [FnF4AggI64RunHypStore.req8, FnF4AggI64RunHypStore.mallocAlign8] at hnot
    exact hnot (allocOk_kb hB1 hB2 hKB 8 (Nat.le_refl _))

/-- **`HeadOkAA` at `%y = op`** for an `op` that is neither a flagged `getelementptr` nor a
`ptrtoint`: no access, no store, no `alloca`, no `malloc`, no flagged `getelementptr`. -/
theorem headOk_op {q : mcfg dtyp} {y : raw_id} {op : exp dtyp} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId y, INSTR_Op op), m) :: c)
    (hinb : ∀ fl t du e idxs, op = OP_GetElementPtr fl t (du, e) idxs → gepFlagged fl = false)
    (hpi : ∀ t e sz, op ≠ OP_Conversion (CONV_Impure Ptrtoint) t e (DTYPE_Base (DTYPE_I sz)))
    (hun : ¬ BadUnnamedObs q F x) : HeadOkAA q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = ((IId y, INSTR_Op op), m) :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) = none := by unfold headAccess; rw [hcw]
  have hO : headAccessOps x = [] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  refine HeadOkAA.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ hun ?_ ?_ ?_
  · rintro (h | h | h | h)
    · exact not_badAccess_of_none hA h
    · rcases h with ⟨id, fl, t, du, e, idxs, md, c', v, vs, a, aid, le, steps, hh, hf, -⟩ |
        ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, hh, hf, -⟩
      · rw [hcw] at hh; cases hh
        rw [hinb _ _ _ _ _ rfl] at hf; cases hf
      · rw [hcw] at hh; cases hh
        have := hinb _ _ _ _ _ rfl
        simp [gepFlagged, hf] at this
    · exact not_badAlign_of_none hA h
    · exact not_badBound_of_head hcw (by intro _ _ _ h; cases h) h
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
    exact hpi _ _ _ rfl
  · rintro ⟨o, p, ho, -⟩
    rw [hO] at ho; cases ho
  · rintro ⟨o, v, c', aid, ho, -⟩
    rw [hO] at ho; cases ho
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, hf, -⟩
    rw [hc] at h; cases h
    have := hinb _ _ _ _ _ rfl
    simp [gepFlagged, hf] at this

/-- No global of `icmp_null_wrap`, and not `@main`, is `unnamed_addr`. -/
theorem inw_unnamed : ¬ BadUnnamedObs (lower icmp_null_wrapP) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [inw_globals]; decide)
    (by rw [lower_icmp_null_wrap]; decide +kernel) F x

end Heads

set_option maxRecDepth 100000 in
/-- **`HeadOkAA` at every reached position of `icmp_null_wrap`**, from the table. -/
theorem inw_heads {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 icmp_null_wrapP F x)
    (hk : x.top.code = icmp_null_wrapB0.blk_code.drop k) (hI : NJ icmp_null_wrapB0 k x) :
    HeadOkAA (lower icmp_null_wrapP) F x := by
  obtain ⟨m1, m2, mA, mB, mC, mZ, hcode, -, -⟩ := inw_code
  rw [hcode] at hk
  have hU := inw_unbound hR
  have hun : ¬ BadUnnamedObs (lower icmp_null_wrapP) F x := inw_unnamed
  have hlb : LBn < 100 := lowBound_inw
  match k, hk, hI with
  | 0, hk, hI => exact headOk_malloc hk hU ⟨_, by omega, by omega, hI (by decide)⟩
  | 1, hk, hI => exact headOk_malloc hk hU ⟨_, by omega, by omega, hI (by decide)⟩
  | 2, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h) hun
  | 3, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h) hun
  | 4, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hun
  | 5, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hun
  | k + 6, hk, _ => exact HeadOkAA.ofHeadOk (GlueF6FullRet1.headOk_nil (by rw [hk]; simp))

/-! ## The initialisation arm -/

set_option maxRecDepth 100000 in
/-- **`AddrAdmissible`'s initialisation arm on `icmp_null_wrap.ll`** at a pinned entry state,
by `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_inw_pin (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower icmp_null_wrapP) F s0 a) : ¬ BadPlaceInit (lower icmp_null_wrapP) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_icmp_null_wrap inw_hba inw_hni _ icmp_null_wrapDf rfl
    (by rw [inw_defs]; exact List.mem_singleton_self _) inw_main
    (by have := lowBound_inw; unfold argvLow; omega) (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil inw_globals) F s0 a hP

/-- **`hInit` of `RunHypTplF6AA.runHypF6X_AA_of_tpl` at `icmp_null_wrapP`.** -/
theorem notBadPlaceInit_inw : ∀ (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS)
    (x0 : VPos),
    TauTo (Equiv.Whole.runV icmp_null_wrapP)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
    VMainEntry (lower icmp_null_wrapP) F fv a s0 x0 → GlueF4.PinF4 (lower icmp_null_wrapP) F s0 a →
    ¬ BadPlaceInit (lower icmp_null_wrapP) s0 :=
  fun F _ a s0 _ _ _ hP => notBadPlaceInit_inw_pin F s0 a hP

/-! ## The theorem -/

/-- **`icmp_null_wrap.ll` satisfies every `RunHypF6` clause except `NoRelocObs`**, with
`AddrAdmissibleAA` for `AddrAdmissible`. -/
theorem runHypF6X_icmp_null_wrap : AAIcmpNullRunHypF6.RunHypF6XIcmpNullStmt :=
  RunHypTplF6AA.runHypF6X_AA_of_tpl inwL NJ inw_reach
    (fun F x b k hR hb _ hc hI => by
      have hb : b ∈ [icmp_null_wrapB0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact inw_heads hR hc hI)
    notBadPlaceInit_inw

open Equiv.Whole.F6FullAA (AddrAdmissibleAA RunHypF6AA NoRelocObs) in
open Equiv.Whole.AASinkExamples (mLog) in
/-- **`icmp_null_wrap.ll` is excluded only by `NoRelocObs`**, unconditionally. -/
theorem icmp_null_wrap_only_sink' :
    RunHypF6X (AddrAdmissibleAA icmp_null_wrapP) icmp_null_wrapP ∧ ¬ RunHypF6 icmp_null_wrapP ∧
    ∃ F x aid base, Reach6 icmp_null_wrapP F x ∧ x.log aid = some (mLog base) ∧
      (∀ S : N → Prop, S aid → F6FullAA.BadAddrObsAA S F x) ∧
      (base.toInt % 16 = 8 → ¬ NoRelocObs icmp_null_wrapP ∧ ¬ RunHypF6AA icmp_null_wrapP) :=
  AAIcmpNullRunHypF6.icmp_null_wrap_only_sink runHypF6X_icmp_null_wrap

end Equiv.Whole.AAIcmpNullTplF6

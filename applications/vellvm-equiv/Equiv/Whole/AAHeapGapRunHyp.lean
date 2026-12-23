import Equiv.Whole.AAIcmpNullTplF6
import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.F6FullAAConverse
import Equiv.Whole.AASinkExamples
import Equiv.Whole.HeapGapEntryKey
import Equiv.Whole.F6EntryF0Examples
import Equiv.Whole.RunHypTplF6OneBlock

/-!
# `heap_gap` meets the AA run hypotheses

Proves `runHypF6X_aa_heap_gap : RunHypF6X (AddrAdmissibleAA heap_gapP) heap_gapP`, the premise `hrun`
of `MemF6ReachedHeapGapRun.heap_gap_runlink`. The contrast is
`F6Mutations.not_addrAdmissible_heap_gap`: with F6's `AddrAdmissible` for clause 1, `heap_gap.ll` is
excluded (`not_runHypF6_heap_gap`), since Vellvm places its two `malloc(8)` blocks 8 bytes apart, so
one of them is not 16-aligned. `AddrAdmissibleAA` asks `RelocOk` there instead of `PlaceOk`.

The route is `RunHypTplF6AA.runHypF6X_AA_of_tpl` on the program's one block
(`%p`/`%q = malloc(i64 8)`, `%a`/`%b = ptrtoint`, `%d = sub`, `%r = trunc`, `ret`), with the generic
pieces of `AAIcmpNullTplF6` (`icmp_null_wrap.ll` has the same two-`malloc(8)` head):

* **Table** `NJ`: at index `k ≤ 1` (the two `malloc`s), Vellvm's keys are below
  `lowBound + 13 + 16 k` (`keysBelow_va` at the entry, `keysBelow_malloc8` after the first `malloc`).
  The reach part is `AAIcmpNullTplF6.reach6_tplN`.
* **Heads** (`hg_heads`): the `malloc`s by `AAIcmpNullTplF6.headOk_malloc` (Vellvm's `nk8` is
  `8 mod 16`, so `BadPlaceAA` asks for `RelocOk`, or `0 mod 16`, so it asks for `PlaceOk` at 16; both
  hold under the key bound). The two `ptrtoint ptr → i64` by `F6FullAAConverse.headOk_op` (its
  `ptrtoint` clause is about widths above 64 only), lifted by `HeadOkAA.ofHeadOk`; `AAIcmpNullTplF6`'s
  own `headOk_op` excludes every `ptrtoint`. The `sub` and the `trunc` by `AAIcmpNullTplF6.headOk_op`.
  The empty suffix by `GlueF6FullRet1.headOk_nil`.
* **Initialisation**: the generic `NotBadPlaceInitGen.notBadPlaceInit_tpl` (no global), so there is
  no per-program copy.
* **Shared pieces**: `hg_intrUnbound`/`hg_unbound`, `hg_entry`, `hg_instr`, `hg_lib` and `hg_jump` are
  instances of `RunHypTplF6OneBlock` (`NJ` is its two-`malloc(8)` table `NJ2`).

Rule 6: the theorem itself is the instance. The mutation is `not_runHypF6_heap_gap` (the same
program fails F6's `RunHypF6`, through `not_addrAdmissible_heap_gap`). The address facts
(`hg_addrs`, at every `Entry6`) are a sanity instance: at the first `malloc`, Vellvm's next 8-aligned
key is 48 on `heap_gap.ll`'s entry memory (`HeapGapEntryKey.heap_gap_entry_nk8`). Then `%p` at 48
passes `PlaceOk` and `%q` at 56 (`8 mod 16`) passes `RelocOk`, so both arms of `BadPlaceAA` occur on
the run. `MemF6ReachedHeapGapRun.heap_gap_runlink_uncond` is `heap_gap_runlink` at this theorem.
No `sorry`, no `native_decide`. Standard axioms only.
-/

namespace Equiv.Whole.AAHeapGapRunHyp
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.RunHypTplF6
open Equiv.Whole.F6Corpus (heap_gapP heap_gapV lower_heap_gap)
open Equiv.Whole.AASinkExamples (p2i aId bId)
open Equiv.Whole.AAIcmpNullTplF6 (TplInstrN reach6_tplN keysBelow_malloc8 headOk_malloc headOk_op)
open Equiv.Whole.RunHypTplF6AA (HeadOkAA)
open Equiv.Whole.F6FullAA (AddrAdmissibleAA)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The program's block -/

abbrev dId : raw_id := Name (string% "d")
abbrev rId : raw_id := Name (string% "r")
/-- `%d = sub i64 %b, %a`. -/
abbrev subI (m : List (metadata dtyp)) : VInstrT :=
  ((IId dId, INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 64))
    (EXP_Ident (ID_Local bId)) (EXP_Ident (ID_Local aId)))), m)
/-- `%r = trunc i64 %d to i32`. -/
abbrev truncI (m : List (metadata dtyp)) : VInstrT :=
  ((IId rId, INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) (DTYPE_Base (DTYPE_I 64))
    (EXP_Ident (ID_Local dId)) (DTYPE_Base (DTYPE_I 32)))), m)

set_option maxRecDepth 100000 in
theorem hg_code : ∃ m1 m2 m3 m4 m5 m6, hgB0.blk_code =
    [mallocI8 pId m1, mallocI8 qId m2, p2i aId pId m3, p2i bId qId m4, subI m5, truncI m6] ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem hg_term : ∃ iid t op md, hgB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, by with_unfolding_all rfl⟩

set_option maxRecDepth 100000 in
theorem hg_nouser : ∀ i ∈ hgB0.blk_code,
    isCall i = false ∨ (GlueF4.libIntr? i).isSome = true := by
  decide +kernel

theorem hg_globals : (lower heap_gapP).m_globals = [] := by
  rw [lower_heap_gap]; decide +kernel

set_option maxRecDepth 100000 in
theorem hg_hni : ∀ d ∈ (lower heap_gapP).m_definitions,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  rw [lower_heap_gap]; decide +kernel

set_option maxRecDepth 100000 in
theorem hg_decls : ∀ d ∈ (lower heap_gapP).m_declarations,
    Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true := by
  rw [lower_heap_gap]; decide +kernel

set_option maxRecDepth 100000 in
theorem hg_decl_names : (lower heap_gapP).m_declarations.map dc_name = [Name (string% "malloc")] := by
  rw [lower_heap_gap]; decide +kernel

theorem hg_defs : (lower heap_gapP).m_definitions = [hgDf] := by
  rw [lower_heap_gap]; exact hg_facts.1

theorem hg_main : dc_name (df_prototype hgDf) = Name (string.ofString "main") := by
  rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl

set_option maxRecDepth 100000 in
theorem lowBound_hg : Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP) < 100 := by
  rw [lower_heap_gap]; decide +kernel

/-- `heap_gap.ll`'s layout: its one block. -/
def hgL : Layout heap_gapP where
  df := hgDf
  b0 := hgB0
  bs := [hgB0]
  defs := hg_defs
  find0 := hg_facts.2.2.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; exact hg_nouser i hi

/-! ## `@malloc` stays unbound -/

/-- `IntrUnbound` at every `VPre` state of `heap_gap` (`RunHypTplF6OneBlock.intrUnbound_of_static`). -/
theorem hg_intrUnbound {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower heap_gapP) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower heap_gapP) s0.2.2 :=
  RunHypTplF6OneBlock.intrUnbound_of_static modF4_hg HeapGapEntryKey.hg_ba hg_hni hg_globals hg_defs hg_main hV

theorem hg_unbound {F : FTab} {x : VPos} (hR : Reach6 heap_gapP F x) :
    Maps.lookup (Name (string% "malloc")) (globals x.st) = none :=
  RunHypTplF6OneBlock.unbound_of_decl_names (fun _ hV => hg_intrUnbound hV) hg_decls hg_decl_names hR
    (List.mem_singleton_self _)

/-! ## The table -/

abbrev LBn : Nat := Equiv.Ops.MemInvInitF4.lowBound (lower heap_gapP)

/-- **The table**: at the two `malloc`s (`k ≤ 1`), Vellvm's keys are below `lowBound + 13 + 16 k`. -/
def NJ (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ 1 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 13 + 16 * k)

/-- The table's pieces are `RunHypTplF6OneBlock`'s two-`malloc(8)` table (`NJ` is `NJ2` here). -/
theorem hg_entry : TplEntry hgL NJ :=
  RunHypTplF6OneBlock.tplEntry_nj2 hgL modF4_hg HeapGapEntryKey.hg_ba hg_facts.2.2.2.1

theorem hg_instr : TplInstrN hgL NJ := by
  obtain ⟨m1, m2, m3, m4, m5, m6, hcode, -, -⟩ := hg_code
  exact RunHypTplF6OneBlock.tplInstrN_malloc8 hgL rfl ⟨_, _, _, hcode⟩

theorem hg_lib : TplLib hgL NJ := by
  obtain ⟨m1, m2, m3, m4, m5, m6, hcode, hm1, -⟩ := hg_code
  exact RunHypTplF6OneBlock.tplLib_malloc8 hgL rfl ⟨_, _, _, hcode, hm1⟩

theorem hg_jump : TplJump hgL NJ := RunHypTplF6OneBlock.tplJump_of_ret hgL NJ rfl hg_term

/-- **Every reached position of `heap_gap.ll` satisfies the table.** -/
theorem hg_reach : ∀ F x, Reach6 heap_gapP F x → TInv hgL NJ x :=
  reach6_tplN hgL NJ hg_entry hg_instr hg_lib hg_jump

/-! ## The heads -/

/-- No global of `heap_gap`, and not `@main`, is `unnamed_addr`. -/
theorem hg_unnamed {F : FTab} {x : VPos} : ¬ BadUnnamedObs (lower heap_gapP) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [hg_globals]; decide)
    (by rw [lower_heap_gap]; decide +kernel) F x

/-- **`HeadOkAA` at `%d = ptrtoint ptr %y to i64`**: a 64-bit `ptrtoint` is not
`BadPtrIntRange`, so `F6FullAAConverse.headOk_op` applies. -/
theorem headOk_p2i {F : FTab} {x : VPos} {d y : raw_id} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = p2i d y m :: c) : HeadOkAA (lower heap_gapP) F x :=
  HeadOkAA.ofHeadOk (F6FullAAConverse.headOk_op hc rfl
    (fun _ _ _ h => by cases h; decide) hg_unnamed)

set_option maxRecDepth 100000 in
/-- **`HeadOkAA` at every reached position of `heap_gap`**, from the table. -/
theorem hg_heads {F : FTab} {x : VPos} {k : Nat} (hR : Reach6 heap_gapP F x)
    (hk : x.top.code = hgB0.blk_code.drop k) (hI : NJ hgB0 k x) :
    HeadOkAA (lower heap_gapP) F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, hcode, -, -⟩ := hg_code
  rw [hcode] at hk
  have hU := hg_unbound hR
  have hun : ¬ BadUnnamedObs (lower heap_gapP) F x := hg_unnamed
  have hlb : LBn < 100 := lowBound_hg
  match k, hk, hI with
  | 0, hk, hI => exact headOk_malloc hk hU ⟨_, by omega, by omega, hI (by decide)⟩
  | 1, hk, hI => exact headOk_malloc hk hU ⟨_, by omega, by omega, hI (by decide)⟩
  | 2, hk, _ => exact headOk_p2i hk
  | 3, hk, _ => exact headOk_p2i hk
  | 4, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hun
  | 5, hk, _ => exact headOk_op hk (fun _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) hun
  | k + 6, hk, _ => exact HeadOkAA.ofHeadOk (GlueF6FullRet1.headOk_nil (by rw [hk]; simp))

/-! ## The address facts (rule-6 sanity instance)

At every entry of `heap_gap.ll` (where the first `malloc` runs), Vellvm's next 8-aligned key is
`48` (`HeapGapEntryKey.heap_gap_entry_nk8`, Vellvm's exact entry memory), so `%p` is placed at 48,
which is 16-aligned and passes `PlaceOk`, and `%q` at 56, which is `8 mod 16` and passes `RelocOk`.
So both arms of `BadPlaceAA` occur on this run. -/

theorem hg_k0 {F : FTab} {x : VPos} (hR : Reach6 heap_gapP F x) (hx : x.top.code = hgB0.blk_code) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBn + 13) := by
  obtain ⟨-, -, b, hb, k, -, hcode, hIk⟩ := hg_reach F x hR
  have hb : b ∈ [hgB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨m1, m2, m3, m4, m5, m6, hc, -, -⟩ := hg_code
  rw [hx, hc] at hcode
  have hl := congrArg List.length hcode
  simp only [List.length_drop, List.length_cons, List.length_nil] at hl
  obtain rfl : k = 0 := by omega
  simpa using hIk (Nat.zero_le _)

/-- At an `Entry6` of `heap_gap.ll`, `@main`'s entry position runs the whole block `hgB0`. -/
theorem hg_entry_code {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 heap_gapP (F, fv, a, s0, x0)) : x0.top.code = hgB0.blk_code := by
  obtain ⟨-, hVE, -⟩ := he
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, -, -, -, hx⟩ := hVE
  rw [hg_defs] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hg_facts.2.2.1] at hb; cases hb
  simp only at hx
  rw [hx]; rfl

/-- **`%p` at 48 passes `PlaceOk`, `%q` at 56 passes `RelocOk`** at every entry of `heap_gap.ll`
(the first `malloc` runs at the entry position). The key `48` is
`HeapGapEntryKey.heap_gap_entry_nk8` on Vellvm's exact entry memory; no premise. -/
theorem hg_addrs {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x : VPos}
    (he : Entry6 heap_gapP (F, fv, a, s0, x)) :
    nextAddr x.st.1 GlueF4.mallocAlign.toNat = 48 ∧
    PlaceOk x.st.1 8 mallocAlignL (nextAddr x.st.1 GlueF4.mallocAlign.toNat) ∧
    nextAddr (malloc8St x.st pId).1 GlueF4.mallocAlign.toNat = 56 ∧
    (nextAddr (malloc8St x.st pId).1 GlueF4.mallocAlign.toNat) % 16 = 8 ∧
    Equiv.Whole.RelF6.Reloc.RelocOk (malloc8St x.st pId).1 8
      (nextAddr (malloc8St x.st pId).1 GlueF4.mallocAlign.toNat) := by
  have hR : Reach6 heap_gapP F x := F6EntryF0Examples.reach6_of_entry6 (e := (F, fv, a, s0, x)) he
  have h48 : (nk8 x.st).toInt = 48 := HeapGapEntryKey.heap_gap_entry_nk8 he
  have hK := hg_k0 hR (hg_entry_code he)
  have hlb : LBn < 100 := lowBound_hg
  have e1 : nextAddr x.st.1 GlueF4.mallocAlign.toNat = (nk8 x.st).toInt := rfl
  have e2 : nextAddr (malloc8St x.st pId).1 GlueF4.mallocAlign.toNat = (nk8 (malloc8St x.st pId)).toInt := rfl
  have h56 : (nk8 (malloc8St x.st pId)).toInt = 56 := by rw [nk8_after, h48]; rfl
  refine ⟨by rw [e1, h48], ?_, by rw [e2, h56], by rw [e2, h56]; rfl, ?_⟩
  · exact AAIcmpNullTplF6.placeOk_malloc8 (B := LBn + 13) (by omega) (by omega) hK
      (by rw [h48]; decide) 8 (Nat.le_refl _)
  · exact AAIcmpNullTplF6.relocOk_malloc8 (B := LBn + 13 + 16) (by omega) (by omega)
      (keysBelow_malloc8 (by omega) hK pId) (by rw [e2, h56]; rfl) 8 (Nat.le_refl _)

/-! ## The theorem -/

set_option maxRecDepth 100000 in
/-- **`heap_gap.ll` satisfies every `RunHypF6` clause with `AddrAdmissibleAA` for
`AddrAdmissible`**: the `hrun` premise of `MemF6ReachedHeapGapRun.heap_gap_runlink`. Contrast:
`F6Mutations.not_addrAdmissible_heap_gap` (F6's `AddrAdmissible` fails, `not_runHypF6_heap_gap`). -/
theorem runHypF6X_aa_heap_gap : RunHypF6X (AddrAdmissibleAA heap_gapP) heap_gapP :=
  RunHypTplF6AA.runHypF6X_AA_of_tpl hgL NJ hg_reach
    (fun F x b k hR hb _ hc hI => by
      have hb : b ∈ [hgB0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact hg_heads hR hc hI)
    (NotBadPlaceInitGen.notBadPlaceInit_tpl modF4_hg HeapGapEntryKey.hg_ba hg_hni _ hgDf rfl
      (by rw [hg_defs]; exact List.mem_singleton_self _) hg_main
      (by have := lowBound_hg; unfold argvLow; omega)
      (NotBadPlaceInitGen.globalsSized_nil hg_globals))

/-- **Mutation** (rule 6): with F6's `AddrAdmissible` for clause 1, `heap_gap.ll` is excluded. -/
theorem not_runHypF6_heap_gap : ¬ RunHypF6 heap_gapP :=
  fun h => not_addrAdmissible_heap_gap h.2.1

end Equiv.Whole.AAHeapGapRunHyp

import Equiv.Whole.F6OracleGenv
import Equiv.Whole.F6OracleAADefs
import Equiv.Whole.F6Heads

/-!
# The relocating witness `oracleOf6AA` is `LibOk`

`oracleOf6` (F6.lean) answers every placement read with Vellvm's address for the same block. Its
`LibOk` proof (`libOk_oracleOf6`, F6Oracle.lean) needs `AddrAdmissible`'s `¬ BadPlace` along the
run, which forbids Vellvm's `malloc` addresses that are 8 mod 16 (D-0039: Vellvm places heap
blocks at alignment 8, LLVM2Lean at `mallocAlignL = 16`).

The oracle-independence route drops that premise for `malloc` by **relocating** such a
block on LLVM2Lean's side: it is answered `c + relocK` instead of Vellvm's `c`, where
`relocK ≡ 8 mod 16` lies above `argv`'s reserved region (`argvLow`, `argvLow + 2^33`). The answer is
then 16-aligned (`c ≡ 8 mod 16`), so it is a placement LLVM2Lean accepts, and it is a function of
the position only, so `runAns6`/`ReadsTo6` and their lemmas carry over unchanged.

The statement-side texts (`oracleOf6R`, `mallocAnsAA`, `Rq6AA`, `oracleOf6AA`, `BadPlaceAA`,
`badPlaceAA_imp`, `LibOk6StmtAA`, …) live in `F6OracleAADefs.lean`; this file keeps their proofs.

This file has:
1. **A request-generic layer** (`oracleOf6R Rq`): `oracleOf6` with its request map as a parameter,
   and its `LibOk`/`OracleFrom6` lemmas from a per-position `Req6.Ok` hypothesis. `oracleOf6` is
   `oracleOf6R Rq6` by `rfl` (`oracleOf6R_Rq6`).
2. **`Rq6AA` / `oracleOf6AA`**: the relocating requests (a `malloc` at Vellvm's `c ≡ 8 mod 16` is
   answered `c + relocK`, `mallocAnsAA`), and `rq6AA_ok`: the requests are well formed when
   `BadPlaceAA` does not hold. `BadPlaceAA` differs from `BadPlace` only in the `malloc` arm, which
   asks for `RelocOk` (a per-malloc premise, `PlaceRelocF6.lean`) at a relocated
   address. `badPlaceAA_imp` shows the new premise is weaker than the old one.
   `libOk_oracleOf6AA'` is the `F6OracleGenv` form (`GenvNeOne` discharged on `InF6`), and
   `oracleFrom6_oracleOf6AA` the tick hand-off. `LibOk6StmtAA` (the analogue of
   `GlueF6.LibOk6Stmt`) holds by `libOk6StmtAA`. `rq6AA_eq_rq6` / `rq6AA_eq_rq6_of_noMalloc` carry
   the glue's `Rq6` facts to `Rq6AA` away from a relocated `malloc`.
3. **Rule 6**: reached on `heap_gap.ll`, where `AddrAdmissible` fails (`heap_gap_reloc_reach`): a
   relocated `malloc` that is `BadPlace` but not `BadPlaceAA`, whose requests are well formed, with
   a 16-aligned answer above `argvLow + 2^34`. Mutations, by target:
   - `mut_capacity` (the instance's mutation): without `RelocOk`'s capacity conjunct, a relocated
     answer leaves `Mem.layout` (`¬ Layout.Static`), so `BadPlaceAA` needs it;
   - `mut_offset_aligned` (arithmetic, on `relocK`): an offset `≡ 0 mod 16` leaves the answer
     unaligned, so `relocK ≡ 8 mod 16` is needed;
   - `mut_place_one` (arithmetic, on `Req6.Ok`): the placement `1` is never `Ok`, the `c ≠ 1`
     side of `rq6AA_ok`.

`relocK` and `RelocOk` are the single copies in `RelocK.lean` (`Equiv.Whole.RelF6.Reloc`, shared
with the placement `PlaceRelocF6.malloc_eq_reloc` and the memory relation). The definitions
(`oracleOf6R`, `mallocAnsAA`, `Rq6AA`, `oracleOf6AA`, `BadPlaceAA`, `LibOk6StmtAA`) and
`badPlaceAA_imp`/`not_reloc_of_placeOk` are the statement's, in `F6OracleAADefs.lean`, same
namespace; this file has the proofs.
-/

namespace Equiv.Whole.F6OracleAA

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.InterpretationStack
open Vellvm.Numeric
open Equiv.Whole.F6
open Equiv.Whole.RunHypF3 (FTab VPos AllocaCount EvalTo nextAddr declAlign)
open Equiv.Whole.GlueF4 (headMalloc mallocAlign)
open Equiv.Sim.VInstr (locals)
open Equiv.Whole.RelF6.Reloc (relocK relocK_eq relocK_mod argv_le_relocK relocK_lt RelocOk)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The request-generic witness -/

section Generic

/-- **`oracleOf6R` at its chosen entry** (`oracleOf6_entry` over `Rq`). -/
theorem oracleOf6R_entry (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧ (∀ n, (oracleOf6R Rq p m file).int n =
        if n < (initAns6 m e.2.2.2.1).length then (initAns6 m e.2.2.2.1).getD n 0
        else runAns6 (VStep6 (Equiv.Corr.lower p) e.1) Rq e.2.2.2.2 (n - (initAns6 m e.2.2.2.1).length)) ∧
      ∀ n, (oracleOf6R Rq p m file).env n = 0 := by
  refine ⟨Classical.choose h, Classical.choose_spec h, fun n => ?_, fun n => ?_⟩ <;>
    simp only [oracleOf6R, h, ↓reduceDIte]
  by_cases hn : n < (initAns6 m (Classical.choose h).2.2.2.1).length <;> simp only [hn, ↓reduceIte]

/-- Without an entry, `oracleOf6R` is the zero oracle. -/
theorem oracleOf6R_none (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (m : LLVM2Lean.IR.Module) (file : String) (h : ¬ ∃ e, Entry6 p e) :
    oracleOf6R Rq p m file = FVM.Orc.zero := by
  simp only [oracleOf6R, h, ↓reduceDIte]

/-- A run of `ReadsTo6` over any request map is a run of the machine. -/
theorem ReadsTo6.vsteps6R {Rq : VPos → List Req6} {q : mcfg dtyp} {F : FTab} {x z : VPos}
    {rs : List Req6} (h : ReadsTo6 (VStep6 q F) Rq x rs z) : VSteps6 q F x z := by
  induction h with
  | refl x => exact .refl x
  | step hs _ ih => exact .step hs ih

/-- A position the chosen entry's run reaches is a `Reach6` position, over any request map
(`reach6_of_readsTo6` over `Rq`). -/
theorem reach6_of_readsTo6R {Rq : VPos → List Req6} {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos}
    (he : Entry6 p e) {rs : List Req6} {z : VPos}
    (h : ReadsTo6 (VStep6 (Equiv.Corr.lower p) e.1) Rq e.2.2.2.2 rs z) : Reach6 p e.1 z :=
  let ⟨ht, hv, h1, h2, h3, h4⟩ := he
  ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, ht, hv, ReadsTo6.vsteps6R h, h1, h2, h3, h4⟩

/-- **Every request of the chosen entry's run is well formed** when every `Reach6` position
makes well-formed requests (`readsOk6_entry` over `Rq`). -/
theorem readsOk6R_entry {Rq : VPos → List Req6} {p : Equiv.Fragment.Prog}
    {e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos} (he : Entry6 p e)
    (hok : ∀ x, Reach6 p e.1 x → ∀ r ∈ Rq x, r.Ok) :
    ReadsOk6 (VStep6 (Equiv.Corr.lower p) e.1) Rq e.2.2.2.2 :=
  readsOk6_of fun x ⟨_, hr⟩ => hok x (reach6_of_readsTo6R he hr)

/-- **`oracleOf6R` is a `LibOk` oracle** when every `Reach6` position makes well-formed requests
and the entry environment has no address `1` (`libOk_oracleOf6` over `Rq`). -/
theorem libOk_oracleOf6R (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (m : LLVM2Lean.IR.Module) (file : String)
    (hok : ∀ F x, Reach6 p F x → ∀ r ∈ Rq x, r.Ok)
    (hG : ∀ e, Entry6 p e → GenvNeOne e.2.2.2.1) :
    Equiv.Whole.LibOk m file (oracleOf6R Rq p m file) := by
  by_cases h : ∃ e, Entry6 p e
  · obtain ⟨e, he, hint, henv⟩ := oracleOf6R_entry Rq m file h
    refine ⟨fun n => ?_, henv⟩
    rw [hint]
    split
    · rename_i hn
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
      exact initAns6_ne_one m (hG e he) _ (List.getElem_mem hn)
    · exact runAns6_ne_one (readsOk6R_entry he (hok e.1)) _
  · rw [oracleOf6R_none Rq m file h]
    exact Equiv.Whole.libOk_zero m file

/-- **`oracleOf6R` is a `LibOk` oracle on `InF6`** (`libOk_oracleOf6'` over `Rq`): `GenvNeOne`
discharged at `PinF4`'s `VPre` (`genvNeOne_of_vpre`). -/
theorem libOk_oracleOf6R' (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (hp : Equiv.Fragment.InF6 p) (m : LLVM2Lean.IR.Module) (file : String)
    (hok : ∀ F x, Reach6 p F x → ∀ r ∈ Rq x, r.Ok) :
    Equiv.Whole.LibOk m file (oracleOf6R Rq p m file) :=
  libOk_oracleOf6R Rq m file hok fun _ he =>
    Equiv.Whole.F6OracleGenv.genvNeOne_of_vpre hp he.2.2.2.2.2.1

/-- **`oracleOf6R` answers F6's run from the chosen entry** (`oracleFrom6_oracleOf6` over `Rq`):
on an `InF6` program its internal answers from counter `(initAns6 …).length` answer every
`VStep6` run from the entry's `x0`, and the first ones are `initAns6`. -/
theorem oracleFrom6_oracleOf6R (Rq : VPos → List Req6) {p : Equiv.Fragment.Prog}
    (hp : Equiv.Fragment.InF6 p) (m : LLVM2Lean.IR.Module) (file : String)
    (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6R Rq p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq (oracleOf6R Rq p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length := by
  obtain ⟨e, he, hint, -⟩ := oracleOf6R_entry Rq m file h
  refine ⟨e, he, fun j hj => ?_, oracleFrom6_runAns6 (readsDet6_VStep6 hp _ _) fun j => ?_⟩
  · rw [hint, if_pos hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  · rw [hint, if_neg (by omega), Nat.add_sub_cancel_left]

end Generic

/-! ## 2. The relocating requests `Rq6AA` -/

section AA

/-- `Mem.layout`'s top is `2^47`. -/
theorem layout_top : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := rfl

/-- **A relocated answer is 16-aligned**, so not `1`. -/
theorem mallocAnsAA_reloc_mod {c : Int} (h0 : 0 ≤ c) (h : c % 16 = 8) :
    mallocAnsAA c % 16 = 0 := by
  unfold mallocAnsAA
  rw [if_pos h]
  have := relocK_mod
  omega

/-- **A relocated answer is above `argv`'s region.** -/
theorem mallocAnsAA_reloc_ge {c : Int} (h : c % 16 = 8) : argvLow + 2 ^ 34 ≤ mallocAnsAA c := by
  unfold mallocAnsAA
  rw [if_pos h]
  exact Nat.le_trans argv_le_relocK (Nat.le_add_left _ _)

/-- **A relocated block is a placement LLVM2Lean accepts statically** (`Layout.Static` at
`mallocAlignL`), under `RelocOk` (`reloc_static`). -/
theorem mallocAnsAA_static {σ : Vellvm.Semantics.Interfaces.Memory.state} {n : Nat} {c : Int}
    (h : RelocOk σ n c) :
    LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout n mallocAlignL (mallocAnsAA c) := by
  obtain ⟨h0, h8, -, hcap⟩ := h
  have hm := mallocAnsAA_reloc_mod h0 h8
  unfold mallocAnsAA at *
  rw [if_pos h8] at *
  have := relocK_lt
  refine ⟨by omega, ?_, ?_⟩
  · rw [mallocAlignL_eq]; exact hm
  · rw [layout_top]; omega

/-- A relocated answer is not `1`. -/
theorem mallocAnsAA_reloc_ne_one {c : Int} (h0 : 0 ≤ c) (h : c % 16 = 8) : mallocAnsAA c ≠ 1 := by
  have := mallocAnsAA_reloc_mod h0 h
  omega

/-- **The relocating requests of one position are well formed** (`rq6_ok` for `Rq6AA`) when
`BadPlaceAA` does not hold there and the allocation heads evaluate. A relocated `malloc`'s answer
is 16-aligned, so not `1`. -/
theorem rq6AA_ok {F : FTab} {x : VPos} (hB : ¬ BadPlaceAA F x) (hH : HeadsEval6 F x) :
    ∀ r ∈ Rq6AA x, r.Ok := by
  obtain ⟨hA, hM⟩ := hH
  unfold Rq6AA
  split
  · rename_i id t anns md c hc
    obtain ⟨n, tl, al, hn, ht, hal⟩ := hA id t anns md c hc
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    show _ ≠ 1
    by_cases hP : PlaceOk x.st.1 (n.toNat * tl.allocSize) al (nextAddr x.st.1 (declAlign t anns).toNat)
    · exact placeOk_toNat_ne_one hP
    · exact absurd (.inl ⟨id, t, anns, md, c, n, tl, al, hc, hn, ht, hal, .inr hP⟩) hB
  · exact opReqs_ok _ _ _
  · split
    · rename_i hs
      obtain ⟨⟨t, e⟩, he⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨v, vb, hv, hvb⟩ := hM t e he
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact trivial
      · show _ ≠ 1
        by_cases hR : nextAddr x.st.1 mallocAlign.toNat % 16 = 8
        · by_cases hO : RelocOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat
              (nextAddr x.st.1 mallocAlign.toNat)
          · exact mallocAnsAA_reloc_ne_one hO.1 hR
          · refine absurd (.inr ⟨t, e, v, vb, he, hv, hvb, ?_⟩) hB
            rw [if_pos hR]; exact hO
        · have hE : mallocAnsAA (nextAddr x.st.1 mallocAlign.toNat) =
              (nextAddr x.st.1 mallocAlign.toNat).toNat := by
            unfold mallocAnsAA; rw [if_neg hR]
          rw [hE]
          by_cases hP : PlaceOk x.st.1 (Z.to_N (dvalue_base_int_unsigned vb)).toNat mallocAlignL
              (nextAddr x.st.1 mallocAlign.toNat)
          · exact placeOk_toNat_ne_one hP
          · refine absurd (.inr ⟨t, e, v, vb, he, hv, hvb, ?_⟩) hB
            rw [if_neg hR]; exact hP
    · intro r hr; cases hr

/-- **`Rq6AA` is `Rq6` away from a relocated `malloc`**: they differ only in the placement answer of
a `malloc` head whose Vellvm address is `8 mod 16`. This is the bridge for the glue's per-step
`OracleFrom6 … Rq6` sites. Every non-`malloc` step, and every `malloc` at a 16-aligned address,
carries over unchanged. -/
theorem rq6AA_eq_rq6 {x : VPos} (h : ¬ nextAddr x.st.1 mallocAlign.toNat % 16 = 8) :
    Rq6AA x = Rq6 x := by
  have hE : mallocAnsAA (nextAddr x.st.1 mallocAlign.toNat) =
      (nextAddr x.st.1 mallocAlign.toNat).toNat := by
    unfold mallocAnsAA; rw [if_neg h]
  unfold Rq6AA Rq6
  rw [hE]
  rfl

/-- `Rq6AA` is `Rq6` at a position without a `malloc` head. -/
theorem rq6AA_eq_rq6_of_noMalloc {x : VPos} (h : headMalloc x = none) : Rq6AA x = Rq6 x := by
  unfold Rq6AA Rq6
  rw [h]
  rfl

/-- **`Rq6AA` is standard** (`F6.RqStd Rq6AA`): the shared name for the non-`malloc`
consumers. -/
theorem rqStd_rq6AA : RqStd Rq6AA :=
  fun _ h => rq6AA_eq_rq6_of_noMalloc h

/-- **`oracleOf6AA` is a `LibOk` oracle** under `¬ BadPlaceAA` and `HeadsEval6` along the run, with
`GenvNeOne` at the entry (`libOk_oracleOf6` for the relocating witness). -/
theorem libOk_oracleOf6AA {p : Equiv.Fragment.Prog} (m : LLVM2Lean.IR.Module) (file : String)
    (hB : ∀ F x, Reach6 p F x → ¬ BadPlaceAA F x) (hH : ∀ F x, Reach6 p F x → HeadsEval6 F x)
    (hG : ∀ e, Entry6 p e → GenvNeOne e.2.2.2.1) :
    Equiv.Whole.LibOk m file (oracleOf6AA p m file) :=
  libOk_oracleOf6R Rq6AA m file (fun F x hR => rq6AA_ok (hB F x hR) (hH F x hR)) hG

/-- **`oracleOf6AA` is a `LibOk` oracle on `InF6`** (`libOk_oracleOf6'` for the relocating
witness): `GenvNeOne` discharged. -/
theorem libOk_oracleOf6AA' {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String)
    (hB : ∀ F x, Reach6 p F x → ¬ BadPlaceAA F x) (hH : ∀ F x, Reach6 p F x → HeadsEval6 F x) :
    Equiv.Whole.LibOk m file (oracleOf6AA p m file) :=
  libOk_oracleOf6R' Rq6AA hp m file fun F x hR => rq6AA_ok (hB F x hR) (hH F x hR)

/-- **`oracleOf6AA` answers F6's run** from the chosen entry (`oracleFrom6_oracleOf6`). -/
theorem oracleFrom6_oracleOf6AA {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (h : ∃ e, Entry6 p e) :
    ∃ e, Entry6 p e ∧
      (∀ j (hj : j < (initAns6 m e.2.2.2.1).length),
        (oracleOf6AA p m file).int j = (initAns6 m e.2.2.2.1)[j]) ∧
      OracleFrom6 (VStep6 (Equiv.Corr.lower p) e.1) Rq6AA (oracleOf6AA p m file) e.2.2.2.2
        (initAns6 m e.2.2.2.1).length :=
  oracleFrom6_oracleOf6R Rq6AA hp m file h

/-- `LibOk6StmtAA` holds: `libOk_oracleOf6AA'` with `HeadsEval6` from `F6Heads.headsEval6_of_InF6`
(as `GlueF6OracleParts.libOk6Stmt` for `oracleOf6`). -/
theorem libOk6StmtAA : LibOk6StmtAA :=
  fun _ m file hp hB => libOk_oracleOf6AA' hp m file hB (Equiv.Whole.F6Heads.headsEval6_of_InF6 hp)

end AA

/-! ## 3. Examples (rule 6)

**Instance**, reached on the F6 corpus program `heap_gap.ll` (two `malloc(8)`, which fails
`AddrAdmissible`, `F6Mutations.not_addrAdmissible_heap_gap`): one of its two `malloc` heads is at
a Vellvm address `≡ 8 mod 16`. `Rq6AA` relocates it: the placement answer is 16-aligned, above
`argvLow + 2^34`, and every request there is well formed, while `Rq6`'s answer at the same
position is not 16-aligned. **Mutation**: an offset `≡ 0 mod 16` in place of `relocK` leaves that
answer not 16-aligned, so `relocK ≡ 8 mod 16` is what makes the relocation land. -/

section Examples

open Equiv.Whole.F6Mutations (pId qId mallocI8 nk8 malloc8St malloc8_step logAfter_malloc8 nk8_after
  hg_facts modF4_hg reach6_main0_entry hgDf hgB0 c8 dv8 atom_c8)
open Equiv.Whole.F6Corpus (heap_gapP heap_gapM lower_heap_gap heap_gapV)

/-- The `malloc(8)` head's requests under `Rq6AA`: `allocSucceeds`, then the relocated
placement. -/
theorem rq6AA_malloc8 (x : VPos) (y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = mallocI8 y m :: c) :
    Rq6AA x = [.base .free, .place (mallocAnsAA (nk8 x.st).toInt)] := by
  have hm : (headMalloc x).isSome = true := by
    simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]; rfl
  unfold Rq6AA
  rw [hc]
  simp only [hm, ↓reduceIte]
  rfl

/-- The same head's requests under `Rq6`: Vellvm's own address. -/
theorem rq6_malloc8 (x : VPos) (y : raw_id) (m : List (metadata dtyp)) (c : code dtyp)
    (hc : x.top.code = mallocI8 y m :: c) :
    Rq6 x = [.base .free, .place (nk8 x.st).toInt.toNat] := by
  have hm : (headMalloc x).isSome = true := by
    simp only [GlueF4.headMalloc, hc]; rw [if_pos (by decide +kernel)]; rfl
  unfold Rq6
  rw [hc]
  simp only [hm, ↓reduceIte]
  rfl

/-- **A reached `malloc(8)` at a relocated address is not `BadPlaceAA`** when it fits below
`2^47 − relocK`: its 8 bytes are above every Vellvm key (`lt_next_key`), so no live byte is in
`[c, c+8)`. -/
theorem notBadPlaceAA_malloc8 (F : FTab) (y : VPos) (i : raw_id) (mi : List (metadata dtyp))
    (ci : code dtyp) (hyc : y.top.code = mallocI8 i mi :: ci) (hrel : (nk8 y.st).toInt % 16 = 8)
    (hcap : (nk8 y.st).toInt.toNat + 8 < 2 ^ 47 - relocK) : ¬ BadPlaceAA F y := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, hev, hvb, hif⟩)
  · rw [hyc] at hc; simp at hc
  · have hm8 : headMalloc y = some (DTYPE_Base (DTYPE_I 64), c8) := by
      simp only [GlueF4.headMalloc, hyc]; rw [if_pos (by decide +kernel)]
    rw [hm8] at hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hev8 : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) c8 y.st dv8 :=
      fun r _ k => Equiv.Sim.VInstr.VRun_atom r _ _ k _ _ (atom_c8 _)
    obtain rfl := Equiv.Whole.RunHypF3Reach.EvalTo.det hev hev8
    have hvb' : vb = DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))) := by
      simp only [dv8, dvalue_to_dvalue_base] at hvb
      cases hvb; rfl
    subst hvb'
    have e : nextAddr y.st.1 mallocAlign.toNat = (nk8 y.st).toInt := rfl
    rw [e, if_pos hrel] at hif
    have hn : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
        (Vellvm.Semantics.Attributes.denote_int_syntax
          (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))))))).toNat = 8 := by
      with_unfolding_all decide
    rw [hn] at hif
    have h0 : 0 ≤ (nk8 y.st).toInt := Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _)
    refine hif ⟨h0, hrel, fun j _ hl => ?_, hcap⟩
    have hk : read_byte_raw_mem (Equiv.Ops.memV y.st.1) (Z.ofInt ((nk8 y.st).toInt + j)) ≠ none := by
      intro hn; unfold VLiveAt vmem at hl; rw [hn] at hl; exact absurd hl (by simp)
    have h1 : (Z.ofInt ((nk8 y.st).toInt + j)).toInt < (nk8 y.st).toInt :=
      Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV y.st.1) 8 _ hk
    rw [Z.toInt_ofInt] at h1
    omega

/-- The conclusion of the instance at one reached `malloc(8)` head whose Vellvm address is
`8 mod 16`. -/
def RelocAt (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos) : Prop :=
  Reach6 p F x ∧ (nk8 x.st).toInt % 16 = 8 ∧ BadPlace F x ∧ ¬ BadPlaceAA F x ∧
    (∀ r ∈ Rq6AA x, r.Ok) ∧
    Rq6AA x = [.base .free, .place (mallocAnsAA (nk8 x.st).toInt)] ∧
    mallocAnsAA (nk8 x.st).toInt % 16 = 0 ∧ argvLow + 2 ^ 34 ≤ mallocAnsAA (nk8 x.st).toInt ∧
    Rq6 x = [.base .free, .place (nk8 x.st).toInt.toNat] ∧ (nk8 x.st).toInt.toNat % 16 = 8

theorem relocAt_of {p : Equiv.Fragment.Prog} {F : FTab} {y : VPos} {i : raw_id}
    {mi : List (metadata dtyp)} {ci : code dtyp} (hRy : Reach6 p F y)
    (hyc : y.top.code = mallocI8 i mi :: ci) (hrel : (nk8 y.st).toInt % 16 = 8)
    (hcap : (nk8 y.st).toInt.toNat + 8 < 2 ^ 47 - relocK) :
    RelocAt p F y := by
  have h0 : 0 ≤ (nk8 y.st).toInt := Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _)
  have hmod := mallocAnsAA_reloc_mod h0 hrel
  have hrq := rq6AA_malloc8 y i mi ci hyc
  refine ⟨hRy, hrel,
    Equiv.Whole.F6Mutations.badPlace_malloc8 F y i mi ci hyc (by omega),
    notBadPlaceAA_malloc8 F y i mi ci hyc hrel hcap, ?_, hrq, hmod, mallocAnsAA_reloc_ge hrel, rq6_malloc8 y i mi ci hyc, by omega⟩
  rw [hrq]
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact trivial
  · show _ ≠ 1
    omega

set_option maxRecDepth 100000 in
/-- **Instance (rule 6)**: on `heap_gap.ll`, a reached `malloc` head whose Vellvm address is
relocated (`8 mod 16`): the same position is `BadPlace` (`F6Mutations.badPlace_malloc8`, what
`AddrAdmissible` refuses) and is not `BadPlaceAA`; `¬ BadPlaceAA` holds there (`notBadPlaceAA_malloc8`, the capacity bound
from the entry's `KeysBelow`), every `Rq6AA` request there is well formed, and its placement answer is
16-aligned and above `argvLow + 2^34`. `Rq6`'s answer at the same position is not 16-aligned: it is
the `BadPlace` that `AddrAdmissible` refuses (`not_addrAdmissible_heap_gap`). -/
theorem heap_gap_reloc_reach : ∃ F x, RelocAt heap_gapP F x := by
  obtain ⟨hdf, hgl, hfind, hargs, m1, m2, c, hcode, hm1⟩ := hg_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := reach6_main0_entry heap_gapP heap_gapM hgDf hgB0
    modF4_hg (by rw [lower_heap_gap]; decide +kernel) (by rw [lower_heap_gap]; decide +kernel)
    (by rw [lower_heap_gap, hgl]; decide) (by rw [lower_heap_gap, hgl]; decide)
    (by rw [lower_heap_gap, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold hgDf heap_gapV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  have hd : (8 : Int) ∣ (nk8 x.st).toInt := Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
  have hlb : Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) < 2 ^ 20 := by
    rw [lower_heap_gap]; decide +kernel
  have hnk := (Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 8).2
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hnk' : (nk8 x.st).toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower heap_gapP) + 13 : Nat) + 8 :=
    hnk
  have hk := relocK_eq
  have h0 : 0 ≤ (nk8 x.st).toInt := Int.le_of_lt (Equiv.Sim.VMainF1.next_key_pos _ _)
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · have r1 : Equiv.Whole.RunHypF3.RunsTo F _ x.st () (malloc8St x.st pId) :=
      malloc8_step F pId m1 hm1 x.top.va x.st
    have st1 : VStep6 (Equiv.Corr.lower heap_gapP) F x ⟨{ x.top with code := mallocI8 qId m2 :: c },
        x.callers, malloc8St x.st pId, _⟩ :=
      ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl r1
        (logAfter_malloc8 F pId m1 x.st _ x.log (nk8 x.st) (Equiv.Whole.F6Mutations.np8 x.st)
          (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
        GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
    have ha := nk8_after x.st pId
    refine ⟨F, _, relocAt_of (Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.refl _)))
      (i := qId) (mi := m2) (ci := c) rfl ?_ ?_⟩
    · show (nk8 (malloc8St x.st pId)).toInt % 16 = 8
      rw [ha]; omega
    · show (nk8 (malloc8St x.st pId)).toInt.toNat + 8 < 2 ^ 47 - relocK
      rw [ha]; omega
  · exact ⟨F, x, relocAt_of hR hxc (by omega) (by omega)⟩

/-- **Mutation**: with an offset `≡ 0 mod 16` (here `2^46 + 2^34`) in place of `relocK`, the
relocated answer of an address `≡ 8 mod 16` is not 16-aligned, so it would not be a placement
LLVM2Lean takes (`Layout.Static` at `mallocAlignL`). -/
theorem mut_offset_aligned {c : Int} (h : c % 16 = 8) : (c + (2 ^ 46 + 2 ^ 34 : Nat)) % 16 ≠ 0 := by
  have : ((2 ^ 46 + 2 ^ 34 : Nat) : Int) % 16 = 0 := by decide
  omega

/-- **Mutation**: dropping `RelocOk`'s capacity conjunct breaks `mallocAnsAA_static`. An address
`c ≡ 8 mod 16` at `2^47 − relocK` is relocated to `2^47 + …`, past `Mem.layout`'s top. -/
theorem mut_capacity : ¬ LLVM2Lean.IR.Layout.Static LLVM2Lean.IR.Mem.layout 1 mallocAlignL
    (mallocAnsAA ((2 ^ 47 - relocK : Nat) : Int)) := by
  have hk := relocK_mod
  have hl := relocK_lt
  have h8 : ((2 ^ 47 - relocK : Nat) : Int) % 16 = 8 := by omega
  intro hS
  have hf := hS.fits
  unfold mallocAnsAA at hf
  rw [if_pos h8, layout_top] at hf
  omega

/-- **Mutation**: a placement at `1` is not well formed, so `rq6AA_ok`'s conclusion is not
vacuous. -/
theorem mut_place_one : ¬ (Req6.place 1).Ok := fun h => h rfl

end Examples

end Equiv.Whole.F6OracleAA

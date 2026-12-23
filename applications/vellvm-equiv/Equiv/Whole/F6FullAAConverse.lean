import Equiv.Whole.F6FullAAMExamples
import Equiv.Whole.RunHypTplF6
import Equiv.Whole.F6RunHypInstF4
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.GlueF6FullRet1
import Equiv.Whole.F6FullAAConverseInit

/-!
# The `RunHypF6` half: `alloca8_mis16.ll`

This file is the `RunHypF6`
half. This file proves one direction of the incomparability: `RunHypF6` is not
contained in `RunHypF6AA` (`converse_alloca8_mis16`). The other direction, `¬ RunHypF6 witness_retP ∧`
RunHypF6AA witness_retP`, is `AAWitnessRetTplKB.witness_ret_aa` (not
imported here). `F6FullAAMExamples` already has
the `¬` half on `alloca8_mis16.ll`: `not_noRelocObs_alloca8_mis16`. This file proves the other half,
`RunHypF6 a8P`, through the template (`RunHypTplF6.runHypF6_of_tpl`):

* `a8_code`: the block's six instructions: `%a = alloca [8 x i8], align 16`, `%b = alloca i64,
  align 8`, `store i64 7, ptr %b`, `%i = ptrtoint ptr %b to i64`, then two ops (`and`, `trunc`) that
  are neither a `getelementptr` nor a `ptrtoint`.
* `cI`: the table. At index 0 Vellvm's keys are below `lowBound + 13`, at index 1 below
  `lowBound + 37`, and at index 2 `%b` is a logged 8-byte block (`SlotB`). From index 3 on no head
  reads memory, so the table carries only `k ≤ 6`.
* `cI_entry`, `cI_instr`, `cI_jump`, `reach_cI`: the template obligations (`tplLib_of_callFree`:
  the block is call-free).
* `headOk_cI`: `HeadOk` at every index. The `alloca`s pass `AllocOk` and `PlaceOk` (alignment 16
  and 8), the `store` is an in-bounds access to `%b`'s own block, the `ptrtoint` is to `i64` (not
  wide), and the two ops touch no memory.
* The initialisation arm is `notBadPlaceInit_a8` (`F6FullAAConverseInit`).
* `runHypF6_alloca8_mis16 : RunHypF6 a8P`, and `converse_alloca8_mis16 : RunHypF6 a8P ∧ ¬ RunHypF6AA
  a8P`, the rule-6 instance of the incomparability (the `¬` side's mutation is the existing
  `alloca8_mis16_reach_relocObs`).
* `runHypF6X_AA_alloca8_mis16 : RunHypF6X (AddrAdmissibleAA a8P) a8P` (`addrAdmissibleAA_of`), which
  discharges `alloca8_mis16_wider`'s premise: `alloca8_mis16_wider'` is unconditional.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6FullAAConverse
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.F6FullAAMExamples
open Equiv.Whole.AASinkExamples (ptrT aId bId p2i)
open Equiv.Whole.RunHypF3Reach (al8)
open Equiv.Whole.RunHypF3Flags23 (al16)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE allocSt nkS npS szT read_allocSt_in)
open Equiv.Whole.RunHypF3Ctl (not_badInbounds_of_head not_badBound_of_head not_badAlign_of_none
  not_badAccess_of_none headAccess_none_of_alloca)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The block -/

/-- An operation that is a `getelementptr`. -/
def opGep : exp dtyp → Bool
  | OP_GetElementPtr _ _ _ _ => true
  | _ => false

/-- An operation that is a `ptrtoint`. -/
def opP2I : exp dtyp → Bool
  | OP_Conversion (CONV_Impure Ptrtoint) _ _ _ => true
  | _ => false

set_option maxRecDepth 10000 in
/-- `alloca8_mis16.ll`'s block: two `alloca`s, the `store`, the `ptrtoint`, and two ops that are
neither a `getelementptr` nor a `ptrtoint` (`and`, `trunc`). -/
theorem a8_code : ∃ (m1 m2 m3 m4 : List (metadata dtyp)) (y4 : raw_id) (o4 : exp dtyp)
      (m5 : List (metadata dtyp)) (y5 : raw_id) (o5 : exp dtyp) (m6 : List (metadata dtyp)),
    a8B0.blk_code =
      [((IId aId, INSTR_Alloca arr8 [al16]), m1),
       ((IId bId, INSTR_Alloca i64 [al8]), m2),
       ((IVoid 0, INSTR_Store (i64, c7) (ptrT, locE bId) [al8]), m3),
       p2i iId bId m4,
       ((IId y4, INSTR_Op o4), m5),
       ((IId y5, INSTR_Op o5), m6)] ∧
    opGep o4 = false ∧ opP2I o4 = false ∧ opGep o5 = false ∧ opP2I o5 = false :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem a8_len : a8B0.blk_code.length = 6 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ := a8_code; rw [h]; rfl

theorem lowBound_a8 : Equiv.Ops.MemInvInitF4.lowBound (lower a8P) < 100 := by
  rw [lower_a8]; decide +kernel

notation "LBa8" => Equiv.Ops.MemInvInitF4.lowBound (lower a8P)

/-! ## The table -/

/-- `%b` is bound to the pointer `(ab, some [aidb])` of a logged 8-byte block (`alloca i64,
align 8`): in `(0, lowBound + 53]`, its 8 bytes owned by `aidb`, and `x.log aidb` the entry
`logAfter` wrote. -/
def SlotB (x : VPos) (ab : Z) (aidb : N) : Prop :=
  Maps.lookup bId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))) ∧
  0 < ab.toInt ∧ ab.toInt + 8 ≤ (LBa8 + 53 : Nat) ∧
  (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (ab.toInt + i)) = some (mb, some aidb)) ∧
  x.log aidb = some ⟨ab, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64, declAlign i64 [al8]⟩

/-- **The table**: index `k ≤ 6`; keys below `lowBound + 13` at 0 and `lowBound + 37` at 1; `%b`'s
slot at 2. -/
def cI (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ 6 ∧ (k = 0 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBa8 + 13)) ∧
    (k = 1 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBa8 + 37)) ∧
    (k = 2 → ∃ ab aidb, SlotB x ab aidb)

/-- `alloca8_mis16.ll`'s layout with the table: `a8Layout`. -/
theorem cI_jump : TplJump a8Layout cI := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [a8B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := a8_facts.2.2.2.2.1
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

theorem cI_entry : TplEntry a8Layout cI := by
  intro F fv a s0 x0 he ha hP
  obtain ⟨hdf, -, hfind, hargs, -⟩ := a8_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_a8, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args a8Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_a8 (by rw [lower_a8]; decide +kernel) hP.1
  refine ⟨by omega, fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  exact Equiv.Whole.F6Mutations.keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

theorem szT_arr8 : szT arr8 = 8 := by decide +kernel
theorem szT_i64 : szT i64 = 8 := by decide +kernel

set_option maxRecDepth 10000 in
/-- `%a = alloca [8 x i8], align 16`: keys from `lowBound + 13` to `lowBound + 37`. -/
theorem cI_step0 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBa8 + 13))
    (hr : RunsTo F (denote_instr ((IId aId, INSTR_Alloca arr8 [al16]), md) x.top.va) x.st () y.st) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV y.st.1) (LBa8 + 37) := by
  have hs := F6RunHypInst.alloca_res (al := 16) rfl rfl rfl hr
  rw [hs]
  have := F6RunHypInst.keysBelow_allocSt (s := x.st) (by omega) hK aId arr8 16
  rw [szT_arr8] at this
  exact this

set_option maxRecDepth 10000 in
/-- `%b = alloca i64, align 8`: `%b`'s slot. -/
theorem cI_step1 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBa8 + 37))
    (hr : RunsTo F (denote_instr ((IId bId, INSTR_Alloca i64 [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId bId, INSTR_Alloca i64 [al8]), md) x.st y.st x.log y.log) :
    ∃ ab aidb, SlotB y ab aidb := by
  have hs := F6RunHypInst.alloca_res (al := 8) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al8] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup bId (locals (allocSt x.st bId i64 8)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hlb := lowBound_a8
  have hnk := F6RunHypInst.nk_bound (s := x.st) (by omega) hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  refine ⟨nkS x.st 8, npS x.st, ?_, hnk.1, ?_, ?_, ?_⟩
  · rw [hs]; exact e
  · have := hnk.2; push_cast; omega
  · intro i hi; rw [hs]; exact read_allocSt_in x.st bId i64 8 i (by rw [szT_i64]; exact hi)
  · rw [hlog]; simp

set_option maxRecDepth 10000 in
theorem cI_instr : TplInstr a8Layout cI := by
  intro F b k x i c s' log' hb hcs hc hd hI hr hla _
  have hb : b ∈ [a8B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨hk, h0, h1, -⟩ := hI
  obtain ⟨m1, m2, m3, m4, y4, o4, m5, y5, o5, m6, hblk, -⟩ := a8_code
  have hk' : k + 1 ≤ 6 := by
    have : (a8B0.blk_code.drop k).length ≠ 0 := by rw [hd]; simp
    rw [List.length_drop, a8_len] at this
    omega
  refine ⟨hk', fun h => absurd h (by omega), fun h1' => ?_, fun h2 => ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [hblk] at hd
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact cI_step0 (x := x) (y := ⟨{ x.top with code := c }, [], s', log'⟩) (h0 rfl) hr
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [hblk] at hd
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact cI_step1 (x := x) (y := ⟨{ x.top with code := c }, [], s', log'⟩) (h1 rfl) hr hla

/-- **Every reached position of `alloca8_mis16.ll` satisfies the table.** -/
theorem reach_cI : ∀ F x, Reach6 a8P F x → TInv a8Layout cI x :=
  reach6_tpl a8Layout cI cI_entry cI_instr
    (tplLib_of_callFree a8Layout (fun b hb i hi => by
      have hb : b ∈ [a8B0] := hb
      rw [List.mem_singleton] at hb; subst hb; exact a8_facts.2.2.2.2.2.1 i hi) cI) cI_jump

/-! ## Heads -/

section Heads
variable {q : mcfg dtyp} {F : FTab} {x : VPos}

/-- **`HeadOk` at `%y = op`** for an `op` that is not a `getelementptr` and not a wide `ptrtoint`:
no access, no store, no `alloca`, no load, no call. -/
theorem headOk_op {y : raw_id} {op : exp dtyp} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId y, INSTR_Op op), m) :: c) (hg : opGep op = false)
    (hpi : ∀ t e sz, op = OP_Conversion (CONV_Impure Ptrtoint) t e (DTYPE_Base (DTYPE_I sz)) →
      ¬ 64 < sz.toNat)
    (hun : ¬ BadUnnamedObs q F x) : HeadOk q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = ((IId y, INSTR_Op op), m) :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) = none := by unfold headAccess; rw [hcw]
  have hO : headAccessOps x = [] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  refine HeadOk.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ hun ?_ ?_ ?_
  · exact F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcw (by intro id fl t du e idxs h; cases h; simp [opGep] at hg))
      (not_badAlign_of_none hA) (not_badBound_of_head hcw (by intro _ _ _ h; cases h))
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a, h, h64, -⟩
    rw [hc] at h; cases h
    exact hpi _ _ _ rfl h64
  · rintro ⟨o, p, ho, -⟩
    rw [hO] at ho; cases ho
  · rintro ⟨o, v, c', aid, ho, -⟩
    rw [hO] at ho; cases ho
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h
    simp [opGep] at hg

/-- **`HeadOk` at `%y = alloca`** from its two `alloca` clauses (`BadBound`, `BadPlace`). -/
theorem headOk_alloca {y : raw_id} {t : dtyp} {anns : List (annotation dtyp)} {m : List (metadata dtyp)}
    {c : code dtyp} (hc : x.top.code = ((IId y, INSTR_Alloca t anns), m) :: c)
    (hB : ¬ BadBound F x) (hP : ¬ BadPlace F x) (hun : ¬ BadUnnamedObs q F x) : HeadOk q F x := by
  have hcw : (GlueF4.withLogG q x).top.code = ((IId y, INSTR_Alloca t anns), m) :: c := hc
  have hA : headAccess (GlueF4.withLogG q x) = none := headAccess_none_of_alloca hcw
  have hO : headAccessOps x = [] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  refine HeadOk.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ hP ?_ ?_ ?_ hun ?_ ?_ ?_
  · exact F6RunHypInstF4.not_bad_of (not_badAccess_of_none hA)
      (not_badInbounds_of_head hcw (by intro _ _ _ _ _ _ h; cases h))
      (not_badAlign_of_none hA) hB
  · rintro ⟨t, du, e, v', gv, addr, gaddr, aid, g, h, -⟩
    unfold GlueF4.headStore at h; rw [hc] at h; cases h
  · rintro ⟨id, t, ev, pa, anns, md, c', w, a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨o, p, ho, -⟩
    rw [hO] at ho; cases ho
  · rintro ⟨o, v, c', aid, ho, -⟩
    rw [hO] at ho; cases ho
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h

end Heads

/-! ## The per-index heads -/

/-- `alloca8_mis16.ll` has no global, so the global overlay of the log adds nothing. -/
theorem logG_a8 (x : VPos) (aid : N) : GlueF4.logG (lower a8P) x aid = x.log aid := by
  unfold GlueF4.logG GlueF4.globalLogE
  rw [lower_a8, a8_facts.2.1]
  simp

set_option maxRecDepth 100000 in
/-- No global and no `unnamed_addr` function: no `unnamed_addr` observation. -/
theorem unnamed_a8 (F : FTab) (x : VPos) : ¬ BadUnnamedObs (lower a8P) F x :=
  F6Examples.not_badUnnamedObs_of_none _ (by rw [lower_a8, a8_facts.2.1]; simp)
    (by rw [lower_a8]; decide +kernel) F x

/-- **An `alloca` of at most 8 bytes at alignment 8 or 16, under keys below `B ≤ 200`, is within
the budget** (`F6RunHypInstF4.allocOk_so` with alignment 16 allowed). -/
theorem allocOk_a8 {σ : state} {B : Nat} (hB : 1 ≤ B) (hB' : B ≤ 200)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (al req : Nat) (hal : al = 8 ∨ al = 16)
    (hreq : req ≤ 8) : AllocOk (vlive σ) req al (nextAddr σ al) := by
  have hv : vlive σ < B := Equiv.Ops.MemInvInitF4.vlive_lt hB hK
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  unfold AllocOk BV Equiv.Ops.PlaceOk.B
  rcases hal with rfl | rfl <;> omega

/-- **Vellvm's next address at alignment 8 or 16**, under keys below a small bound, is a place
LLVM2Lean accepts for a block of at most 8 bytes (`F6RunHypInstClauses.placeOk_next` with
alignment 16 allowed). -/
theorem placeOk_a8 {σ : state} {B : Nat} (al : Nat) (hal : al = 8 ∨ al = 16) (hB : 1 ≤ B)
    (hBl : B < 2 ^ 40) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B) (size : Nat)
    (hs : size ≤ 8) : PlaceOk σ size al (nextAddr σ al) := by
  have hdvd : (al : Int) ∣ nextAddr σ al := by
    rcases hal with rfl | rfl
    · exact Equiv.Whole.RunHypF3frExamples.nk_dvd8 _
    · exact Equiv.Whole.RunHypF3Flags23.nk_dvd16 _
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK (N.ofNat al)
  have hal' : (N.ofNat al).toNat = al := by rcases hal with rfl | rfl <;> rfl
  rw [hal'] at hn
  change 0 < nextAddr σ al ∧ nextAddr σ al ≤ B + al at hn
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  obtain ⟨hpos, hle⟩ := hn
  refine ⟨by omega, ⟨by omega, ?_, by rw [htop]; omega⟩, ?_, by unfold argvLow; omega, ?_⟩
  · rcases hal with rfl | rfl <;> omega
  · intro j _ hl
    have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV σ) (N.ofNat al) j
    unfold VLiveAt vmem read_byte_raw_mem at hl
    unfold nextAddr at hl
    rw [hf] at hl
    exact absurd hl (by simp)
  · intro h; rw [h] at hdvd; rcases hal with rfl | rfl <;> omega

/-- `SlotB`'s allocation is live: its first byte is in Vellvm's map. -/
theorem slotB_live {x : VPos} {ab : Z} {aidb : N} (h : SlotB x ab aidb) : VLiveAid x.st.1 aidb := by
  obtain ⟨mb, hb⟩ := h.2.2.2.1 0 (by decide)
  exact ⟨_, mb, hb⟩

set_option maxRecDepth 10000 in
/-- **`HeadOk` at `store i64 7, ptr %b, align 8`**: an access at offset 0 of `%b`'s own 8-byte block,
of an integer (no pointer leaf), through `%b`'s pointer (not wild, live). -/
theorem headOk_store {F : FTab} {x : VPos} {m : List (metadata dtyp)} {c : code dtyp} {ab : Z} {aidb : N}
    (hc : x.top.code = ((IVoid 0, INSTR_Store (i64, c7) (ptrT, locE bId) [al8]), m) :: c)
    (hS : SlotB x ab aidb) : HeadOk (lower a8P) F x := by
  have hlb := lowBound_a8
  obtain ⟨hl, h0, hhi, hown, hlog⟩ := hS
  have hcw : (GlueF4.withLogG (lower a8P) x).top.code =
      ((IVoid 0, INSTR_Store (i64, c7) (ptrT, locE bId) [al8]), m) :: c := hc
  have hO : headAccessOps x = [(ptrT, locE bId)] := by
    unfold headAccessOps headAccess GlueF4.headMemIntr; rw [hc]; rfl
  have hev : EvalTo F (some ptrT) (locE bId) x.st (DVALUE_Base (DVALUE_Pointer (ab, some [aidb]))) :=
    F6RunHypInstClauses.evalTo_local hl
  have hss8 : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i64).toNat : Int) = 8 := by
    decide +kernel
  refine HeadOk.ofNoCall (fun i c' h => by rw [hc] at h; injection h with h; subst h; rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ (unnamed_a8 F x) ?_ ?_ ?_
  · have hA : headAccess (GlueF4.withLogG (lower a8P) x) =
        some (i64, accAlign i64 [al8], ptrT, locE bId) := by
      unfold headAccess; rw [hcw]
    obtain ⟨hA', hL⟩ := F6RunHypInstF4.access_ok_so (F := F) (al := al8) hA hev
      (by show GlueF4.logG (lower a8P) x aidb = _; rw [logG_a8]; exact hlog) (by omega)
      (by rw [hss8]; push_cast at hhi; omega) (by decide +kernel)
    exact F6RunHypInstF4.not_bad_of hA' (not_badInbounds_of_head hcw (by intro _ _ _ _ _ _ h; cases h)) hL
      (not_badBound_of_head hcw (by intro _ _ _ h; cases h))
  · rintro ⟨t, du, e, v, gv, addr, gaddr, aid, g, -, -, -, hg, -⟩
    rw [lower_a8, a8_facts.2.1] at hg
    simp at hg
  · rintro (⟨id, t, anns, md, c', n', tl, al, h, -⟩ | ⟨t, e, v', vb, hm, -⟩)
    · rw [hc] at h; cases h
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm
  · rintro ⟨id, t, ev, pa, anns, md, c', v, a, h, hev7, hav, -⟩
    rw [hc] at h
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at h
    obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := h
    obtain ⟨dv, hdv, hpl⟩ : ∃ dv, atomVal (locals x.st) (some i64) c7 = some dv ∧ ptrLeaves dv = [] :=
      ⟨_, by with_unfolding_all rfl, rfl⟩
    have hev' : EvalTo F (some i64) c7 x.st dv := fun r _ k => VRun_atom r _ _ k _ dv hdv
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev7 hev', hpl] at hav
    cases hav
  · rintro ⟨id, t, e, sz, md, c', a, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨o, a, ho, hev', hw⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    have := Equiv.Whole.RunHypF3Reach.EvalTo.det hev' hev
    simp only [dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at this
    subst this; cases hw
  · rintro ⟨o, v, c', aid, ho, hev', hp, hnl⟩
    rw [hO, List.mem_singleton] at ho; subst ho
    rw [Equiv.Whole.RunHypF3Reach.EvalTo.det hev' hev] at hp
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    exact hnl (slotB_live ⟨hl, h0, hhi, hown, hlog⟩)
  · apply F6Examples.not_badPtrMix_of_onePtrBytes
    rintro bs ⟨id, t, du, e, anns, md, cc, b, o, h, -⟩
    rw [hc] at h; cases h
  · rintro ⟨id, fl, t, du, e, idxs, md, c', a, vs, steps, h, -⟩
    rw [hc] at h; cases h

set_option maxRecDepth 10000 in
/-- **`HeadOk` at an `alloca` of `t`** (one element) of at most 8 bytes at alignment 8 or 16, both
semantics agreeing on its size and alignment, under keys below `B ≤ 200`, at any program `q` whose `unnamed_addr` clause holds at `x`. -/
theorem headOk_alloca_kbq {q : mcfg dtyp} {F : FTab} {x : VPos} {y : raw_id} {t : dtyp} {anns : List (annotation dtyp)}
    {m : List (metadata dtyp)} {c : code dtyp} {tl : LLVM2Lean.IR.Ty} {al sz B : Nat}
    (hc : x.top.code = ((IId y, INSTR_Alloca t anns), m) :: c)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (e1 : allocaAlignL t anns = some al) (e2 : Equiv.Bridge.toTy? t = some tl)
    (e3 : (declAlign t anns).toNat = al)
    (e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = sz)
    (e5 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = sz)
    (e6 : tl.allocSize = sz) (hal : al = 8 ∨ al = 16) (hsz : sz ≤ 8)
    (hB : 1 ≤ B) (hB' : B ≤ 200) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B)
    (hun : ¬ BadUnnamedObs q F x) : HeadOk q F x := by
  refine headOk_alloca hc ?_ ?_ hun
  · rintro ⟨id, t', anns', md, c', n, h', hn, hno⟩
    rw [hc] at h'
    simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
    obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
    have hn1 : n = 1 := by unfold AllocaCount at hn; rw [hne] at hn; exact hn
    subst hn1
    rw [e3, e4] at hno
    exact hno (allocOk_a8 hB hB' hK al sz hal hsz)
  · rintro (⟨id, t', anns', md, c', n, tl', al', h', hn, htl, hal', hbad⟩ | ⟨t', e, v, vb, hm, -⟩)
    · rw [hc] at h'
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at h'
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := h'
      have hn1 : n = 1 := by unfold AllocaCount at hn; rw [hne] at hn; exact hn
      subst hn1
      rw [e1] at hal'; cases hal'
      rw [e2] at htl; cases htl
      rw [e3, e5, e6] at hbad
      rcases hbad with h | h
      · exact h rfl
      · exact h (by
          have := placeOk_a8 (σ := x.st.1) _ hal hB (by omega) hK sz hsz
          simpa using this)
    · unfold GlueF4.headMalloc at hm; rw [hc] at hm; cases hm

/-- **`HeadOk` at an `alloca` of `t`** in `alloca8_mis16.ll`: `headOk_alloca_kbq` at `a8P`. -/
theorem headOk_alloca_kb {F : FTab} {x : VPos} {y : raw_id} {t : dtyp} {anns : List (annotation dtyp)}
    {m : List (metadata dtyp)} {c : code dtyp} {tl : LLVM2Lean.IR.Ty} {al sz B : Nat}
    (hc : x.top.code = ((IId y, INSTR_Alloca t anns), m) :: c)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (e1 : allocaAlignL t anns = some al) (e2 : Equiv.Bridge.toTy? t = some tl)
    (e3 : (declAlign t anns).toNat = al)
    (e4 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = sz)
    (e5 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = sz)
    (e6 : tl.allocSize = sz) (hal : al = 8 ∨ al = 16) (hsz : sz ≤ 8)
    (hB : 1 ≤ B) (hB' : B ≤ 200) (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) :
    HeadOk (lower a8P) F x :=
  headOk_alloca_kbq hc hne e1 e2 e3 e4 e5 e6 hal hsz hB hB' hK (unnamed_a8 F x)

set_option maxRecDepth 10000 in
/-- **`HeadOk` at `%i = ptrtoint ptr %b to i64`**: not wide (`64 < 64` fails). -/
theorem headOk_p2i {F : FTab} {x : VPos} {m : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = p2i iId bId m :: c) : HeadOk (lower a8P) F x :=
  headOk_op hc rfl (fun t e sz h => by
    simp only [exp.OP_Conversion.injEq, dtyp.DTYPE_Base.injEq, dtyp_base.DTYPE_I.injEq] at h
    obtain ⟨-, -, -, rfl⟩ := h
    decide) (unnamed_a8 F x)

set_option maxRecDepth 100000 in
/-- **`HeadOk` at every index of the table**: the two `alloca`s (alignment 16 and 8, 8 bytes each),
the `store` to `%b`'s slot, the `ptrtoint` to `i64`, the two ops, and the empty tail. -/
theorem headOk_cI : ∀ F x (b : block dtyp) (k : Nat), Reach6 a8P F x → b ∈ a8Layout.bs →
    x.callers = [] → x.top.code = b.blk_code.drop k → cI b k x → HeadOk (lower a8P) F x := by
  intro F x b k _ hb _ hcode hI
  have hb : b ∈ [a8B0] := hb
  rw [List.mem_singleton] at hb; subst hb
  have hlb := lowBound_a8
  obtain ⟨m1, m2, m3, m4, y4, o4, m5, y5, o5, m6, hblk, hg4, hp4, hg5, hp5⟩ := a8_code
  rw [hblk] at hcode
  obtain ⟨hk, h0, h1, h2⟩ := hI
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · exact headOk_alloca_kb (t := arr8) (anns := [al16]) (tl := .arr 8 (.int 8)) (al := 16) (sz := 8)
      hcode rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (Or.inr rfl) (Nat.le_refl 8) (by omega) (by omega) (h0 rfl)
  · exact headOk_alloca_kb (t := i64) (anns := [al8]) (tl := .int 64) (al := 8) (sz := 8)
      hcode rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (Or.inl rfl) (Nat.le_refl 8) (by omega) (by omega) (h1 rfl)
  · obtain ⟨ab, aidb, hS⟩ := h2 rfl
    exact headOk_store hcode hS
  · exact headOk_p2i hcode
  · exact headOk_op hcode hg4 (fun t e sz h => by subst h; simp [opP2I] at hp4) (unnamed_a8 F x)
  · exact headOk_op hcode hg5 (fun t e sz h => by subst h; simp [opP2I] at hp5) (unnamed_a8 F x)
  · exact GlueF6FullRet1.headOk_nil hcode
  · omega

/-! ## The converse witness -/

/-- **`RunHypF6` holds on `alloca8_mis16.ll`** (`runHypF6_of_tpl`: the table `cI`, its heads, and
the initialisation arm `notBadPlaceInit_a8`). -/
theorem runHypF6_alloca8_mis16 : RunHypF6 a8P :=
  runHypF6_of_tpl a8Layout cI reach_cI headOk_cI
    (fun F _ a s0 _ _ _ hP => notBadPlaceInit_a8 F s0 a hP)

/-- **`RunHypF6` and `RunHypF6AA` are incomparable, this direction**: `RunHypF6` admits
`alloca8_mis16.ll`, `RunHypF6AA` rejects it (`not_noRelocObs_alloca8_mis16`). -/
theorem converse_alloca8_mis16 : RunHypF6 a8P ∧ ¬ F6FullAA.RunHypF6AA a8P :=
  ⟨runHypF6_alloca8_mis16, fun h => not_noRelocObs_alloca8_mis16 h.2⟩

/-- **`RunHypF6X` at `AddrAdmissibleAA` on `alloca8_mis16.ll`**: `RunHypF6`'s clause 1 weakened by
`addrAdmissibleAA_of`. -/
theorem runHypF6X_AA_alloca8_mis16 : RunHypF6X (F6FullAA.AddrAdmissibleAA a8P) a8P :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := runHypF6_alloca8_mis16
  ⟨h1, F6FullAA.addrAdmissibleAA_of h2, h3, h4, h5, h6, h7, h8⟩

/-- **`alloca8_mis16_wider`, unconditional**: `RunHypF6AAM` admits `alloca8_mis16.ll` and
`RunHypF6AA` rejects it. -/
theorem alloca8_mis16_wider' : F6FullAAM.RunHypF6AAM a8P ∧ ¬ F6FullAA.RunHypF6AA a8P :=
  alloca8_mis16_wider runHypF6X_AA_alloca8_mis16

end Equiv.Whole.F6FullAAConverse

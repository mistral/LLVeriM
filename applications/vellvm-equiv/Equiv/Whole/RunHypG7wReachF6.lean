import Equiv.Whole.RunHypG7wFactsF6
import Equiv.Whole.RunHypTplF6G7w
import Equiv.Whole.F6RunHypInst
import Equiv.Whole.EntryF6VEntryPin
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.EntryF6PtrLeaves
import Equiv.Whole.EntryF6PtrLow
import Equiv.Whole.BaFX
import Equiv.Whole.F6TypingProof

/-!
# `G7wFacts` along the run of `g7w_memcpy.ll`, up to the first `memcpy`

`RunHypG7wFactsF6.runHypF6_g7w_facts` needs
`G7wFacts x` at every `Reach6 g7wP` position. This file proves the clauses of `G7wFacts` for the
entry block's first five instructions (`k ≤ 5`) by the run-invariant template
(`RunHypTplF6.reach6_tpl`), and takes the clauses at `k ≥ 5` that read the state after the first
`llvm.memcpy`, the `malloc` or `@gd`'s entry slot as one named premise, `G7wLate`:

* `g7wJ`: the table. At index `k ≤ 5` of `g7wB0` it is `InvW k` (as `RunHypG7rtInvF6.InvG`, the
  same five instructions as `g7_roundtrip.ll`): Vellvm's key bound (`lowBound + 13`, `+ 21`, `+ 37`),
  `%a`'s pointer, `%s`'s 8-byte slot (`SlotW`: owned bytes, its log entry, `8 ∣` its address, below
  `lowBound + 37`), `%x = i`, `%p = (A, none)` with `A` the unsigned `i`, and `%s`'s bytes `%p`'s.
  At `k ≥ 6` and in `yes`/`no` the table only says that `k` is within the block.
* `g7w_entryJ` (`EntryF6VEntryPin.entryPin4_F6`'s key bound, then the varargs block,
  `F6Mutations.keysBelow_va`), `g7w_instrJ` (`wstep0` … `wstep4`), `g7w_libJ` (the library calls
  are at `k = 5, 6, 7`, past the table) and `g7w_jumpJ` (the `br` targets are `yes`/`no`, not the
  entry block: `F6Typing.jump_succ`).
* `G7wLate x`: at `x.top.code = g7wB0.blk_code.drop k`, the clauses of `G7wFacts` for `k ≥ 5`
  other than `%s`'s `Slot8` at `k = 5` (which `InvW 5` gives): `@gd`'s `Slot8` at `k = 5, 7`, the key
  bound at `k = 6` (after the first `memcpy`), `%h`'s `Slot8` at `k = 7, 8` and its pointer bytes at
  `k = 8`. `@gd`'s slot is entry memory (`RunHypG7wEntryTopF6`), and the `memcpy`/`malloc` steps need
  the intrinsic's memory effect on the table.
* `g7wFacts_of_reach_late : (∀ F x, Reach6 g7wP F x → G7wLate x) → ∀ F x, Reach6 g7wP F x →
  G7wFacts x`, and `runHypF6_g7w_of_late`, `RunHypF6 g7wP` from `G7wLate` and `AddrAdmissible`.
* `g7w_reached_k5`: rule-6 instance. `MemIntrReachedF6.g7w_memcpy_reached`'s position (the first
  `memcpy`, `k = 5`) satisfies the table with `InvW 5`, so the table's last proved index is reached.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wReachF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic Equiv.Whole.RunHypG7wFactsF6
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.RunHypTplF6G7w (g7wLayout le_of_drop_cons)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId)
open Equiv.Whole.LdstReachedF6 (aId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The table -/

notation "LBw" => Equiv.Ops.MemInvInitF4.lowBound (lower g7wP)

/-- `g7w_memcpy.ll`'s `lowBound` is small. -/
theorem lowBound_g7w_lt : LBw < 200 := by
  rw [lower_g7w]; decide +kernel

/-- The key bound at index `k`: the entry's `13` (`keysBelow_va`), then `%a`'s `alloca` (`i32` at
align 4: `+ 8`) and `%s`'s (`ptr` at align 8: `+ 16`). -/
def keyW : Nat → Nat
  | 0 => 13
  | 1 => 21
  | _ => 37

theorem keyW_bd (k : Nat) : 13 ≤ keyW k ∧ keyW k ≤ 37 := by
  rcases k with _ | _ | k <;> simp [keyW]

/-- `%s`'s slot: the pointer `(as, some [aid])`, 8-aligned, in `(0, lowBound + 37)`, its 8 bytes owned
by `aid`, and the `alloca`'s log entry. -/
def SlotW (x : VPos) (as : Z) (aid : N) : Prop :=
  Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
  (8 : Int) ∣ as.toInt ∧ 0 < as.toInt ∧ as.toInt + 8 ≤ (LBw + 37 : Nat) ∧
  (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + i)) = some (mb, some aid)) ∧
  x.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩

/-- **The table at index `k` of the entry block** (module docstring). -/
def InvW (k : Nat) (x : VPos) : Prop :=
  Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBw + keyW k) ∧
  (1 ≤ k → ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
  (2 ≤ k → ∃ as aid, SlotW x as aid ∧
    (3 ≤ k → ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
      (4 ≤ k → Maps.lookup pId (locals x.st) =
        some (DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none)))) ∧
      (5 ≤ k → ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none) (N.ofNat j), some aid))))

/-- **`g7w_memcpy.ll`'s table**: `k` within the block, and `InvW k` at index `k ≤ 5` of the entry
block. -/
def g7wJ (b : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ b.blk_code.length ∧ (b = g7wB0 → k ≤ 5 → InvW k x)

/-! ## The steps -/

section steps
open Equiv.Whole.RunHypF3Reach (RunsTo.det)
open Equiv.Whole.RunHypF3frExamples (nk_dvd8)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS szT read_allocSt_in read_setRange_in baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.F6Mutations (baseBytes ss_ptr hal8 ptrtoint_local_step inttoptr_step)
open Equiv.Whole.F6RunHypInst (alloca_res store_res load_res keysBelow_allocSt keysBelow_setRange nk_bound szT_i32 szT_ptr)

theorem lk {s : FusedS} {id id' : raw_id} {v : dvalue} (h : id ≠ id') :
    Maps.lookup id' (locals (withLocals s (Maps.add id v (locals s)))) = Maps.lookup id' (locals s) :=
  Equiv.Sim.RMLaw.lookup_add_ne _ _ h

set_option maxRecDepth 10000 in
theorem wstep0 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvW 0 x)
    (hr : RunsTo F (denote_instr ((IId aId, INSTR_Alloca i32 [al4]), md) x.top.va) x.st () y.st) :
    InvW 1 y := by
  obtain ⟨hK, -⟩ := hm
  have hs := alloca_res (al := 4) rfl rfl rfl hr
  have hlb := lowBound_g7w_lt
  simp only [keyW] at hK
  refine ⟨?_, fun _ => ⟨(nkS x.st 4, some [npS x.st]), ?_⟩, fun h => absurd h (by omega)⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) (by omega) hK aId i32 4
    rw [show (4 : N).toNat = 4 from rfl, szT_i32] at this
    exact this
  · rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem wstep1 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvW 1 x)
    (hr : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId sId, INSTR_Alloca ptrT [al8]), md) x.st y.st x.log y.log) : InvW 2 y := by
  obtain ⟨hK, ha, -⟩ := hm
  obtain ⟨a, ha⟩ := ha (Nat.le_refl _)
  have hs := alloca_res (al := 8) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al8] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup sId (locals (allocSt x.st sId ptrT 8)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hlb := lowBound_g7w_lt
  simp only [keyW] at hK
  have hnk := nk_bound (s := x.st) (by omega) hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  refine ⟨?_, fun _ => ⟨a, ?_⟩, fun _ => ⟨nkS x.st 8, npS x.st, ⟨?_, nk_dvd8 _, hnk.1, ?_, ?_, ?_⟩,
    fun h => absurd h (by omega)⟩⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) (by omega) hK sId ptrT 8
    rw [h8, szT_ptr] at this
    exact this
  · rw [hs]; exact (lk (by decide)).trans ha
  · rw [hs]; exact e
  · have := hnk.2; omega
  · intro i hi; rw [hs]; exact read_allocSt_in x.st sId ptrT 8 i (by rw [szT_ptr]; exact hi)
  · rw [hlog]; simp

theorem slotW_bind {x y : VPos} {as : Z} {aid : N} {lid : raw_id} {v : dvalue} (h : SlotW x as aid)
    (hne : lid ≠ sId) (hs : y.st = withLocals x.st (Maps.add lid v (locals x.st))) (hl : y.log = x.log) :
    SlotW y as aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, h2, h3, h4, ?_, ?_⟩
  · rw [hs, lk hne]; exact h1
  · intro i hi; rw [hs]; exact h5 i hi
  · rw [hl]; exact h6

set_option maxRecDepth 10000 in
theorem wstep2 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvW 2 x)
    (hr : RunsTo F (denote_instr ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), md)
      x.st y.st x.log y.log) : InvW 3 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, -⟩ := hS (Nat.le_refl _)
  obtain ⟨i, r⟩ := ptrtoint_local_step F xId aId md x.top.va x.st a ha
  have hs := (RunsTo.det hr r).2
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotW_bind hsl (by decide) hs hl, fun _ => ⟨i, ?_, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩⟩⟩
  rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem wstep3 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvW 3 x)
    (hr : RunsTo F (denote_instr ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), md)
      x.st y.st x.log y.log) : InvW 4 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
  obtain ⟨i, hx, -⟩ := hx (Nat.le_refl _)
  have hs := (RunsTo.det hr (inttoptr_step F pId (locE xId) md x.top.va x.st i hx)).2
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotW_bind hsl (by decide) hs hl, fun _ => ⟨i, by rw [hs, lk (by decide)]; exact hx,
      fun _ => ?_, fun h => absurd h (by omega)⟩⟩⟩
  rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem wstep4 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvW 4 x)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), md) x.top.va)
      x.st () y.st)
    (hl : logAfter F ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), md) x.st y.st x.log y.log) :
    InvW 5 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, ⟨hls, hd, hp, hb, hown, hlg⟩, hx⟩ := hS (by omega)
  obtain ⟨i, hx, hpl, -⟩ := hx (by omega)
  have hpl := hpl (Nat.le_refl _)
  have hs := store_res (dtb := DTYPE_Pointer) (ve := locE pId) hpl hls (hal8 as aid hd)
    (fun j hj => hown j (by rw [ss_ptr] at hj; exact hj)) hr
  have hlen := baseBytes_ptr_len (dvalue_base_int_unsigned (DVALUE_I 64 i), none)
  refine ⟨?_, fun _ => ⟨a, by rw [hs]; exact ha⟩,
    fun _ => ⟨as, aid, ⟨by rw [hs]; exact hls, hd, hp, hb, ?_, by rw [hl]; exact hlg⟩,
      fun _ => ⟨i, by rw [hs]; exact hx, fun _ => by rw [hs]; exact hpl, fun _ => ?_⟩⟩⟩
  · rw [hs]
    exact keysBelow_setRange hK (fun j hj => by obtain ⟨mb, h⟩ := hown j (by omega); exact ⟨_, h⟩)
  · intro j hj; rw [hs]
    exact ⟨_, read_setRange_in x.st.1 aid as _ j (by omega)⟩
  · intro j hj
    rw [hs]
    show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem x.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x.st.1) aid
      as.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none)))))) _ = _
    rw [read_setRange_in x.st.1 aid as _ j (by omega), baseBytes_ptr_get]

end steps

/-! ## The template's obligations -/

set_option maxRecDepth 10000 in
/-- `yes` and `no` end in `ret`; the entry block's terminator is an F5 terminator whose successors
are not the entry block. -/
theorem g7w_terms : (∃ iid t e md, g7wB1.blk_term = ((iid, TERM_Ret (t, e)), md)) ∧
    (∃ iid t e md, g7wB2.blk_term = ((iid, TERM_Ret (t, e)), md)) ∧
    Equiv.Corr.termOkD5 [] g7wB0.blk_term.1.2 = true ∧
    ∀ t ∈ Equiv.Corr.termSuccs g7wB0.blk_term.1.2, t ≠ g7wB0.blk_id :=
  ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, by decide +kernel, by decide +kernel⟩

theorem g7w_entryJ : TplEntry g7wLayout g7wJ := by
  intro F fv a s0 x0 he ha hP
  obtain ⟨hdf, hfind, hargs, -⟩ := g7w_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_g7w, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args g7wDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 g7wP inF6_g7w
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 inF6_g7w
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 inF6_g7w
  have hv : ∀ g ∈ (lower g7wP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 g7wP inF6_g7w g hg).2
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_g7w corrP_g7w
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hP.1).bounds.1
  refine ⟨Nat.zero_le _, fun _ _ => ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
  exact Equiv.Whole.F6Mutations.keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

set_option maxRecDepth 10000 in
theorem g7w_instrJ : TplInstr g7wLayout g7wJ := by
  intro F b k x i c s' log' hb hcs hc hd hI hr hla _
  refine ⟨le_of_drop_cons hd, fun hb0 hk5 => ?_⟩
  subst hb0
  obtain ⟨-, hm⟩ := hI
  have hm := hm rfl (by omega)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  obtain ⟨fr, cs, s, log⟩ := x
  simp only at hcs hc hm hr hla
  subst hcs
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact wstep0 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact wstep1 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact wstep2 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact wstep3 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact wstep4 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · omega

set_option maxRecDepth 10000 in
/-- The library calls are at `k = 5, 6, 7`: past the table's `InvW` part, which ends at `k = 5`. -/
theorem g7w_libJ : TplLib g7wLayout g7wJ := by
  intro F b k x i c n s' log' hb hcs hc hd hI hn hr hla _
  refine ⟨le_of_drop_cons hd, fun hb0 hk5 => ?_⟩
  subst hb0
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hd
  exfalso
  rcases k with _ | _ | _ | _ | _ | k
  all_goals first
    | omega
    | (simp only [List.drop, List.cons.injEq] at hd
       obtain ⟨rfl, -⟩ := hd
       simp [GlueF4.libIntr?] at hn)

set_option maxRecDepth 10000 in
theorem g7w_jumpJ : TplJump g7wLayout g7wJ := by
  intro F b k x tgt b' s' s'' hb _ _ hd hterm _ hI ht hfind _ _
  have hm' : b' ∈ [g7wB0, g7wB1, g7wB2] := by
    rw [← g7w_blks.1]; exact Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
  refine ⟨hm', Nat.zero_le _, fun hb' => ?_⟩
  exfalso
  have hid : b'.blk_id = tgt := by
    rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at hfind
    have := List.find?_some hfind
    simpa using this
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨⟨i1, t1, e1, md1, hr1⟩, ⟨i2, t2, e2, md2, hr2⟩, hok, hsucc⟩ := g7w_terms
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · have hs := F6Typing.jump_succ (gl := []) hok ht
    subst hb'
    exact hsucc _ hs hid.symm
  · rw [hr1] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
  · rw [hr2] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht

/-- **Every reached position of `g7w_memcpy.ll` satisfies the table.** -/
theorem reach_g7w_J : ∀ F x, Reach6 g7wP F x → TInv g7wLayout g7wJ x :=
  reach6_tpl g7wLayout g7wJ g7w_entryJ g7w_instrJ g7w_libJ g7w_jumpJ

/-! ## The open clauses and the assembly -/

/-- **The clauses of `G7wFacts` this file does not prove** (its open steps): at the entry
block's suffix `drop k`,
* `k = 6` (the `malloc`, after the first `memcpy`): Vellvm's keys are below some `B` with
  `1 ≤ B < 2^20`;
* `k = 5, 7` (the two `memcpy`s): `@gd` is a `Slot8` allocation pointer (its entry slot);
* `k = 7, 8`: `%h` is a `Slot8` allocation pointer (the `malloc`'s block);
* `k = 8`: `%h`'s 8 bytes are one pointer's bytes in order (the second `memcpy`'s copy). -/
def G7wLate (x : VPos) : Prop :=
  ∀ k, x.top.code = g7wB0.blk_code.drop k →
    (k = 6 → ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧ Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B) ∧
    (k = 5 ∨ k = 7 → ∃ a aid, Maps.lookup gdId (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 7 ∨ k = 8 → ∃ a aid, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧ Slot8 x a aid) ∧
    (k = 8 → ∃ a aid pp ow, Maps.lookup hId (locals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) =
        some (BYTE_Pointer pp (N.ofNat j), ow))

set_option maxRecDepth 10000 in
theorem ss_ptr8 : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT).toNat = 8 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem declAlign_ptr8 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel

/-- `%s`'s slot is a `Slot8`. -/
theorem slot8_of_slotW {x : VPos} {as : Z} {aid : N} (h : SlotW x as aid) : Slot8 x as aid := by
  obtain ⟨-, -, hp, hb, hown, hlg⟩ := h
  have hlb := lowBound_g7w_lt
  obtain ⟨mb, h0⟩ := hown 0 (by omega)
  refine ⟨by omega, by omega, ⟨_, _, h0⟩, ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT,
    declAlign ptrT [al8]⟩, ?_, rfl, by rw [ss_ptr8]; exact Nat.le_refl _, by rw [declAlign_ptr8]; exact Nat.dvd_refl _⟩
  show (x.log aid).or _ = _
  rw [hlg]; rfl

set_option maxRecDepth 10000 in
/-- **`G7wFacts` from the table and the open clauses.** -/
theorem g7wFacts_of_tinv {x : VPos} (hx : TInv g7wLayout g7wJ x) (hL : G7wLate x) : G7wFacts x := by
  obtain ⟨-, -, b, hb, k, -, hcode, hk, hI⟩ := hx
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7w_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  rotate_left
  · exact .inl (by rw [hcode, hc1]; simp)
  · exact .inl (by rw [hcode, hc2]; simp)
  have hlb := lowBound_g7w_lt
  obtain ⟨hK6, hG, hH, hB⟩ := hL k hcode
  refine .inr ⟨k, hcode, fun hk => ?_, fun h4 => ?_, fun h45 => ?_, hG, hH, hB⟩
  · rcases hk with hk | hk
    · obtain ⟨hK, -⟩ := hI rfl (by omega)
      have := keyW_bd k
      exact ⟨LBw + keyW k, by omega, by omega, hK⟩
    · exact hK6 hk
  · subst h4
    obtain ⟨-, -, hS⟩ := hI rfl (by omega)
    obtain ⟨as, aid, -, hx⟩ := hS (by omega)
    obtain ⟨i, -, hp, -⟩ := hx (by omega)
    have hA : Equiv.Bridge.InRange64 (dvalue_base_int_unsigned (DVALUE_I 64 i), none) :=
      Equiv.Bridge.Int.unsigned_range 64 i
    exact ⟨_, none, hp (by omega), hA.1, hA.2⟩
  · obtain ⟨-, -, hS⟩ := hI rfl (by omega)
    obtain ⟨as, aid, hsl, -⟩ := hS (by omega)
    exact ⟨as, aid, hsl.1, slot8_of_slotW hsl⟩

/-- **`G7wFacts` at every reached position of `g7w_memcpy.ll`, given the open clauses.** -/
theorem g7wFacts_of_reach_late (hL : ∀ F x, Reach6 g7wP F x → G7wLate x) :
    ∀ F x, Reach6 g7wP F x → G7wFacts x :=
  fun F x hR => g7wFacts_of_tinv (reach_g7w_J F x hR) (hL F x hR)

/-- **`RunHypF6 g7wP` from the open clauses and `AddrAdmissible`.** -/
theorem runHypF6_g7w_of_late (hL : ∀ F x, Reach6 g7wP F x → G7wLate x) (hA : AddrAdmissible g7wP) :
    RunHypF6 g7wP :=
  runHypF6_g7w_facts (g7wFacts_of_reach_late hL) hA

/-- **Rule-6 instance**: `MemIntrReachedF6.g7w_memcpy_reached`'s position, at the first `memcpy`,
satisfies the table at index 5 of the entry block with `InvW 5`, so the last index the table proves
is reached. -/
theorem g7w_reached_k5 : ∃ (F : FTab) (x : VPos), Reach6 g7wP F x ∧
    x.top.code = g7wB0.blk_code.drop 5 ∧ InvW 5 x := by
  obtain ⟨F, x, -, -, -, hR, ⟨md, c, hc⟩, -⟩ := Equiv.Whole.MemIntrReachedF6.g7w_memcpy_reached
  obtain ⟨-, -, b, hb, k, -, hcode, -, hI⟩ := reach_g7w_J F x hR
  have hb : b ∈ [g7wB0, g7wB1, g7wB2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7w_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  rotate_left
  · rw [hcode, hc1] at hc; simp at hc
  · rw [hcode, hc2] at hc; simp at hc
  have hk : k = 5 := by
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
    rw [hcode, hblk] at hc
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [List.drop] at hc <;> first | rfl | (obtain ⟨⟨h1, -⟩, -⟩ := hc; cases h1)
  subst hk
  exact ⟨F, x, hR, hcode, hI rfl (Nat.le_refl _)⟩

end Equiv.Whole.RunHypG7wReachF6

import Equiv.Whole.RunHypG7rtF6
import Equiv.Whole.RunHypTplF6
import Equiv.Whole.RunHypF3NoMem
import Equiv.Whole.F6RunHypInst
import Equiv.Sim.LoadWildPairF6WDec

/-!
# `G7Facts` at every reached position of `g7_roundtrip.ll`

`RunHypG7rtF6.runHypF6_g7_of` proves `RunHypF6 g7P` from
`G7Facts` at every `Reach6` position. This file proves that premise through the run-invariant
template (`RunHypTplF6.reach6_tpl`), so `RunHypF6 g7P` holds outright:

* `g7Layout`: `@main` is `g7Df`, its blocks `[g7B0, g7B1, g7B2]` (the entry, then `yes`/`no`, whose
  code is empty and whose terminator is a `ret`). No instruction is a call.
* `g7I`: the table. At index `k ≤ 8` of `g7B0` it is `InvG k`; the `ret` blocks carry nothing.
  `InvG k` records, after the `k`-th instruction, Vellvm's key bound (`lowBound + 13`, `+ 21`, `+ 37`),
  `%a`'s pointer, `%s`'s 8-byte slot (owned bytes, its log entry, `8 ∣` its address, below
  `lowBound + 37`), `%x = i`, `%p = (A, none)` with `A` the unsigned `i`, `%s`'s bytes as `%p`'s,
  `%q = (A, none)`, `%y` an `i64`, and `%c` bound.
* `g7_entry`, `g7_instr` (one step lemma per instruction, `gstep0` … `gstep7`) and `g7_jump` (the
  `br` on `%c` jumps to `yes` or `no`, never back to the entry block; a `ret` block does not jump).
* `reach_g7_tpl`, `g7Facts_of_tinv`, then `reach_g7_inv : ∀ F x, Reach6 g7P F x → G7Facts x` and
  `runHypF6_g7 : RunHypF6 g7P`.
* `g7_tpl_at_store`: rule-6 instance at `LdstReachedF6.g7_store_reached`'s position (`%q`'s `load`,
  with `%p` the wildcard pointer): the template invariant holds there at index 5 of `g7B0`, with
  `%s`'s bytes `%p`'s wildcard bytes.

The `load` at index 5 reads a wildcard pointer back. Its decoding uses
`LoadWildPairF6W.ptr_run_decodeW`, which needs no `PtrRel` partner.
-/

namespace Equiv.Whole.RunHypG7rtInvF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.LdstReachedF6
open Equiv.Whole.RunHypG7rtF6 Equiv.Whole.RunHypTplF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId qId sId)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The blocks -/

/-- `@main`'s second block (`yes`). -/
def g7B1 : block dtyp := (blks (df_instrs g7Df))[1]!
/-- `@main`'s third block (`no`). -/
def g7B2 : block dtyp := (blks (df_instrs g7Df))[2]!

set_option maxRecDepth 10000 in
/-- `@main` has three blocks; `yes` and `no` have no instruction. -/
theorem g7_blks : blks (df_instrs g7Df) = [g7B0, g7B1, g7B2] ∧ g7B1.blk_code = [] ∧ g7B2.blk_code = [] :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
/-- `yes` and `no` end in `ret`; the entry block ends in `br %c`, to two blocks other than itself. -/
theorem g7_terms : (∃ iid t e md, g7B1.blk_term = ((iid, TERM_Ret (t, e)), md)) ∧
    (∃ iid t e md, g7B2.blk_term = ((iid, TERM_Ret (t, e)), md)) ∧
    ∃ iid md dt b1 b2, g7B0.blk_term = ((iid, TERM_Br (dt, locE cId) b1 b2), md) ∧
      b1 ≠ g7B0.blk_id ∧ b2 ≠ g7B0.blk_id :=
  ⟨⟨_, _, _, _, rfl⟩, ⟨_, _, _, _, rfl⟩, _, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- The entry block's eight instructions (`RunHypG7rtF6.g7_code`), and the `load`'s metadata is
`loadMdNone`. -/
theorem g7_code' : ∃ m1 m2 m3 m4 m5 m6 m7 m8, g7B0.blk_code =
    [((IId aId, INSTR_Alloca i32 [al4]), m1),
    ((IId sId, INSTR_Alloca ptrT [al8]), m2),
    ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), m3),
    ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), m4),
    ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), m5),
    ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), m6),
    ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), m7),
    ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), m8)] ∧
    Equiv.Corr.loadMdNone m6 = true :=
  ⟨_, _, _, _, _, _, _, _, rfl, by decide +kernel⟩

set_option maxRecDepth 10000 in
/-- No instruction of `g7_roundtrip.ll`'s three blocks is a call. -/
theorem g7_noCall : ∀ b ∈ [g7B0, g7B1, g7B2], ∀ i ∈ b.blk_code, isCall i = false := fun b hb i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain ⟨-, hc1, hc2⟩ := g7_blks
    rcases hb with rfl | rfl | rfl
    · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk, -⟩ := g7_code'
      rw [hblk] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [hc1] at hi; cases hi
    · rw [hc2] at hi; cases hi

set_option maxRecDepth 10000 in
/-- **`g7_roundtrip.ll`'s layout**: `@main` and its three blocks, none of whose instructions is a
call. -/
def g7Layout : Layout g7P where
  df := g7Df
  b0 := g7B0
  bs := [g7B0, g7B1, g7B2]
  defs := by rw [lower_g7]; exact g7_facts.1
  find0 := g7_facts.2.2.1
  mem0 := List.mem_cons_self
  nouser := fun b hb i hi => .inl (g7_noCall b hb i hi)

/-! ## The table -/

notation "LBg7" => Equiv.Ops.MemInvInitF4.lowBound (lower g7P)

/-- The key bound at index `k`: the entry's `13` (`keysBelow_va`), then `%a`'s `alloca` (`i32` at
align 4: `+ 8`) and `%s`'s (`ptr` at align 8: `+ 16`). -/
def keyG : Nat → Nat
  | 0 => 13
  | 1 => 21
  | _ => 37

theorem keyG_bd (k : Nat) : 13 ≤ keyG k ∧ keyG k ≤ 37 := by
  rcases k with _ | _ | k <;> simp [keyG]

/-- `%s`'s slot: the pointer `(as, some [aid])`, 8-aligned, in `(0, lowBound + 37)`, its 8 bytes owned
by `aid`, and the `alloca`'s log entry. -/
def SlotG (x : VPos) (as : Z) (aid : N) : Prop :=
  Maps.lookup sId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (as, some [aid]))) ∧
  (8 : Int) ∣ as.toInt ∧ 0 < as.toInt ∧ as.toInt + 8 ≤ (LBg7 + 37 : Nat) ∧
  (∀ i : Nat, i < 8 → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + i)) = some (mb, some aid)) ∧
  x.log aid = some ⟨as, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT, declAlign ptrT [al8]⟩

/-- **The table at index `k` of the entry block** (module docstring). -/
def InvG (k : Nat) (x : VPos) : Prop :=
  Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBg7 + keyG k) ∧
  (1 ≤ k → ∃ a, Maps.lookup aId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer a))) ∧
  (2 ≤ k → ∃ as aid, SlotG x as aid ∧
    (3 ≤ k → ∃ i, Maps.lookup xId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i)) ∧
      (4 ≤ k → Maps.lookup pId (locals x.st) =
        some (DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none)))) ∧
      (5 ≤ k → ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (as.toInt + j)) =
        some (BYTE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none) (N.ofNat j), some aid)) ∧
      (6 ≤ k → Maps.lookup qId (locals x.st) =
        some (DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none)))) ∧
      (7 ≤ k → ∃ i', Maps.lookup yId (locals x.st) = some (DVALUE_Base (DVALUE_I 64 i'))) ∧
      (8 ≤ k → ∃ v, Maps.lookup cId (locals x.st) = some v)))

/-- **`g7_roundtrip.ll`'s table**: `InvG k` at index `k ≤ 8` of the entry block; nothing in `yes`/`no`. -/
def g7I (b : block dtyp) (k : Nat) (x : VPos) : Prop := k ≤ 8 ∧ (b = g7B0 → InvG k x)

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

/-- Loading `ptr` from one pointer's eight bytes gives that pointer, wildcard or not
(`F6RunHypInst.load_ptrAt` through `ptr_run_decodeW`). -/
theorem load_ptrAtW {σ σ' : state} {as : Z} {aids : N} {p : Vellvm.Semantics.Interfaces.Pointer.ptr} {v : dvalue}
    (hp : ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (as.toInt + j)) =
      some (BYTE_Pointer p (N.ofNat j), some aids))
    (h : Equiv.Ops.runMemE (handle_memoryM (Load ptrT (DVALUE_Base (DVALUE_Pointer (as, some [aids]))))) σ =
      .raise_ret (σ', v)) : v = DVALUE_Base (DVALUE_Pointer p) := by
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ as aids
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT)
    (fun k hk => ⟨_, hp k (by rw [ss_ptr] at hk; exact hk)⟩)
  have hl8 : vbs.length = 8 := by rw [hl, ss_ptr]
  have hrun : ∀ k (hk : k < vbs.length), vbs[k] = BYTE_Pointer p (N.ofNat k) := by
    intro k hk
    have h1 := hv k (by rw [← hl]; exact hk)
    rw [hp k (by omega)] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact h1.1.symm
  have hd := Equiv.Sim.LoadWildPairF6W.ptr_run_decodeW vbs hl8 hrun
  have e := Equiv.Ops.load_run ptrT as aids σ
  erw [e, hr] at h
  change (fun v => (σ, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue vbs ptrT = _ at h
  rw [hd] at h
  change Vellvm.Semantics.EOU.raise_ret (σ, _) = _ at h
  injection h with h
  injection h with _ h
  exact h.symm

set_option maxRecDepth 10000 in
theorem gstep0 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 0 x)
    (hr : RunsTo F (denote_instr ((IId aId, INSTR_Alloca i32 [al4]), md) x.top.va) x.st () y.st) :
    InvG 1 y := by
  obtain ⟨hK, -⟩ := hm
  have hs := alloca_res (al := 4) rfl rfl rfl hr
  have hlb := lowBound_g7
  simp only [keyG] at hK
  refine ⟨?_, fun _ => ⟨(nkS x.st 4, some [npS x.st]), ?_⟩, fun h => absurd h (by omega)⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) (by omega) hK aId i32 4
    rw [show (4 : N).toNat = 4 from rfl, szT_i32] at this
    exact this
  · rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem gstep1 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 1 x)
    (hr : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId sId, INSTR_Alloca ptrT [al8]), md) x.st y.st x.log y.log) : InvG 2 y := by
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
  have hlb := lowBound_g7
  simp only [keyG] at hK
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

theorem slotG_bind {x y : VPos} {as : Z} {aid : N} {lid : raw_id} {v : dvalue} (h : SlotG x as aid)
    (hne : lid ≠ sId) (hs : y.st = withLocals x.st (Maps.add lid v (locals x.st))) (hl : y.log = x.log) :
    SlotG y as aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, h2, h3, h4, ?_, ?_⟩
  · rw [hs, lk hne]; exact h1
  · intro i hi; rw [hs]; exact h5 i hi
  · rw [hl]; exact h6

set_option maxRecDepth 10000 in
theorem gstep2 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 2 x)
    (hr : RunsTo F (denote_instr ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId xId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE aId) i64)), md)
      x.st y.st x.log y.log) : InvG 3 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, -⟩ := hS (Nat.le_refl _)
  obtain ⟨i, r⟩ := ptrtoint_local_step F xId aId md x.top.va x.st a ha
  have hs := (RunsTo.det hr r).2
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotG_bind hsl (by decide) hs hl, fun _ => ⟨i, ?_, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩⟩⟩
  rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem gstep3 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 3 x)
    (hr : RunsTo F (denote_instr ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64 (locE xId) ptrT)), md)
      x.st y.st x.log y.log) : InvG 4 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
  obtain ⟨i, hx, -⟩ := hx (Nat.le_refl _)
  have hs := (RunsTo.det hr (inttoptr_step F pId (locE xId) md x.top.va x.st i hx)).2
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotG_bind hsl (by decide) hs hl, fun _ => ⟨i, by rw [hs, lk (by decide)]; exact hx,
      fun _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩⟩⟩
  rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 10000 in
theorem gstep4 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 4 x)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), md) x.top.va)
      x.st () y.st)
    (hl : logAfter F ((IVoid 0, INSTR_Store (ptrT, locE pId) (ptrT, locE sId) [al8]), md) x.st y.st x.log y.log) :
    InvG 5 y := by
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
      fun _ => ⟨i, by rw [hs]; exact hx, fun _ => by rw [hs]; exact hpl, fun _ => ?_,
        fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩⟩
  · rw [hs]
    exact keysBelow_setRange hK (fun j hj => by obtain ⟨mb, h⟩ := hown j (by omega); exact ⟨_, h⟩)
  · intro j hj; rw [hs]
    exact ⟨_, read_setRange_in x.st.1 aid as _ j (by omega)⟩
  · intro j hj
    rw [hs]
    show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem x.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x.st.1) aid
      as.toInt (baseBytes DTYPE_Pointer (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 i), none)))))) _ = _
    rw [read_setRange_in x.st.1 aid as _ j (by omega), baseBytes_ptr_get]

set_option maxRecDepth 10000 in
theorem gstep5 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hmd : Equiv.Corr.loadMdNone md = true)
    (hm : InvG 5 x)
    (hr : RunsTo F (denote_instr ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), md) x.st y.st x.log y.log) :
    InvG 6 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
  obtain ⟨i, hx, hpl, hby, -⟩ := hx (by omega)
  obtain ⟨v, hR, hs⟩ := load_res hmd hsl.1 hr
  have hv := load_ptrAtW (hby (Nat.le_refl _)) hR
  subst hv
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotG_bind hsl (by decide) hs hl, fun _ => ⟨i, by rw [hs, lk (by decide)]; exact hx,
      fun _ => by rw [hs, lk (by decide)]; exact hpl (by omega), fun _ j hj => by rw [hs]; exact hby (by omega) j hj,
      fun _ => by rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩⟩

set_option maxRecDepth 10000 in
theorem gstep6 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 6 x)
    (hr : RunsTo F (denote_instr ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId yId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (locE qId) i64)), md)
      x.st y.st x.log y.log) : InvG 7 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
  obtain ⟨i, hx, hpl, hby, hq, -⟩ := hx (by omega)
  obtain ⟨i', r⟩ := ptrtoint_local_step F yId qId md x.top.va x.st _ (hq (Nat.le_refl _))
  have hs := (RunsTo.det hr r).2
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotG_bind hsl (by decide) hs hl, fun _ => ⟨i, by rw [hs, lk (by decide)]; exact hx,
      fun _ => by rw [hs, lk (by decide)]; exact hpl (by omega), fun _ j hj => by rw [hs]; exact hby (by omega) j hj,
      fun _ => by rw [hs, lk (by decide)]; exact hq (by omega),
      fun _ => ⟨i', by rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩, fun h => absurd h (by omega)⟩⟩⟩

set_option maxRecDepth 10000 in
theorem gstep7 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hm : InvG 7 x)
    (hr : RunsTo F (denote_instr ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IId cId, INSTR_Op (OP_ICmp false .Eq i64 (locE yId) (locE xId))), md)
      x.st y.st x.log y.log) : InvG 8 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, ha, hS⟩ := hm
  obtain ⟨a, ha⟩ := ha (by omega)
  obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
  obtain ⟨i, hx, hpl, hby, hq, hy, -⟩ := hx (by omega)
  obtain ⟨i', hy⟩ := hy (Nat.le_refl _)
  obtain ⟨r, hop⟩ := Equiv.Whole.RunHypF3Loop.icmp_some (c := .Eq) (dt := i64) (a := locE yId) (b := locE xId) hy hx
  obtain ⟨v, hs⟩ := Equiv.Whole.RunHypF3Loop.op_any hop hr
  refine ⟨by rw [hs]; exact hK, fun _ => ⟨a, by rw [hs, lk (by decide)]; exact ha⟩,
    fun _ => ⟨as, aid, slotG_bind hsl (by decide) hs hl, fun _ => ⟨i, by rw [hs, lk (by decide)]; exact hx,
      fun _ => by rw [hs, lk (by decide)]; exact hpl (by omega), fun _ j hj => by rw [hs]; exact hby (by omega) j hj,
      fun _ => by rw [hs, lk (by decide)]; exact hq (by omega),
      fun _ => ⟨i', by rw [hs, lk (by decide)]; exact hy⟩, fun _ => ⟨v, ?_⟩⟩⟩⟩
  rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

end steps

/-! ## The template's obligations -/

theorem g7_entry : TplEntry g7Layout g7I := by
  intro F fv a s0 x0 he ha hP
  obtain ⟨hdf, -, hfind, hargs, -⟩ := g7_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_g7, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args g7Df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_g7 (by rw [lower_g7]; decide +kernel) hP.1
  refine ⟨by omega, fun _ => ⟨?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
  exact Equiv.Whole.F6Mutations.keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

set_option maxRecDepth 10000 in
theorem g7_instr : TplInstr g7Layout g7I := by
  intro F b k x i c s' log' hb hcs hc hd hI hr hla _
  have hb : b ∈ [g7B0, g7B1, g7B2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  rotate_left
  · rw [hc1] at hd; simp at hd
  · rw [hc2] at hd; simp at hd
  obtain ⟨hk, hm⟩ := hI
  have hm := hm rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk, hL⟩ := g7_code'
  have hk' : k + 1 ≤ 8 := by
    have hlen : g7B0.blk_code.length = 8 := by rw [hblk]; rfl
    have : (g7B0.blk_code.drop k).length ≠ 0 := by rw [hd]; simp
    rw [List.length_drop, hlen] at this
    omega
  refine ⟨hk', fun _ => ?_⟩
  obtain ⟨fr, cs, s, log⟩ := x
  simp only at hcs hc hm hr hla
  subst hcs
  rw [hblk] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep0 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep1 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep2 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep3 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep4 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep5 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hL hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep6 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    exact gstep7 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
  · omega

set_option maxRecDepth 10000 in
theorem g7_jump : TplJump g7Layout g7I := by
  intro F b k x tgt b' s' s'' hb _ _ hd _ _ hI ht hfind _ _
  have hm' : b' ∈ [g7B0, g7B1, g7B2] := by
    rw [← g7_blks.1]; exact Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hfind
  refine ⟨hm', Nat.zero_le _, fun hb' => ?_⟩
  exfalso
  have hid : b'.blk_id = tgt := by
    rw [Equiv.Whole.CallGlue.findBlock_ocfg_map] at hfind
    have := List.find?_some hfind
    simpa using this
  have hb : b ∈ [g7B0, g7B1, g7B2] := hb
  obtain ⟨⟨i1, t1, e1, md1, hr1⟩, ⟨i2, t2, e2, md2, hr2⟩, iid, md, dt, b1, b2, hbr, hn1, hn2⟩ := g7_terms
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · obtain ⟨hk, hm⟩ := hI
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hblk, -⟩ := g7_code'
    have h8 : k = 8 := by
      have hlen : g7B0.blk_code.length = 8 := by rw [hblk]; rfl
      have := congrArg List.length hd
      rw [List.length_drop, hlen] at this
      simp at this
      omega
    subst h8
    obtain ⟨-, -, hS⟩ := hm rfl
    obtain ⟨as, aid, hsl, hx⟩ := hS (by omega)
    obtain ⟨i, hx1, hx2, hx3, hx4, hx5, hcv⟩ := hx (by omega)
    obtain ⟨v, hv⟩ := hcv (Nat.le_refl _)
    rw [hbr] at ht
    obtain ⟨-, ht⟩ := Equiv.Whole.RunHypF3Loop.br_any (v := v) (op := locE cId) (dt := dt) hv ht
    subst hb'
    rcases ht with rfl | rfl
    · exact hn1 hid.symm
    · exact hn2 hid.symm
  · rw [hr1] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht
  · rw [hr2] at ht; exact Equiv.Whole.RunHypF3Reach.ret_term_not_jump _ _ _ _ _ _ _ ht

/-- **Every reached position of `g7_roundtrip.ll` satisfies the template invariant.** -/
theorem reach_g7_tpl : ∀ F x, Reach6 g7P F x → TInv g7Layout g7I x :=
  reach6_tpl g7Layout g7I g7_entry g7_instr (tplLib_of_callFree g7Layout g7_noCall g7I) g7_jump

set_option maxRecDepth 10000 in
/-- The template invariant gives `G7Facts`. -/
theorem g7Facts_of_tinv {x : VPos} (hx : TInv g7Layout g7I x) : G7Facts x := by
  obtain ⟨-, -, b, hb, k, -, hcode, hk, hI⟩ := hx
  have hb : b ∈ [g7B0, g7B1, g7B2] := hb
  obtain ⟨-, hc1, hc2⟩ := g7_blks
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  rotate_left
  · exact .inl (by rw [hcode, hc1]; simp)
  · exact .inl (by rw [hcode, hc2]; simp)
  have hm := hI rfl
  have hlb := lowBound_g7
  obtain ⟨hK, -, hS⟩ := hm
  refine .inr ⟨k, hcode, fun _ => ⟨LBg7 + keyG k, by have := keyG_bd k; omega,
    by have := keyG_bd k; omega, hK⟩, fun h4 => ?_, fun h4 => ?_, fun h5 => ?_⟩
  · obtain ⟨as, aid, -, hx⟩ := hS (by omega)
    obtain ⟨i, -, hp, -⟩ := hx (by omega)
    have hA : Equiv.Bridge.InRange64 (dvalue_base_int_unsigned (DVALUE_I 64 i), none) :=
      Equiv.Bridge.Int.unsigned_range 64 i
    exact ⟨_, none, hp (by omega), hA.1, hA.2⟩
  · obtain ⟨as, aid, ⟨hls, -, hp, hb, hown, hlg⟩, -⟩ := hS (by omega)
    obtain ⟨mb, h0⟩ := hown 0 (by omega)
    exact ⟨as, aid, hls, ⟨_, _, h0⟩, hlg, by omega, by omega⟩
  · obtain ⟨as, aid, ⟨hls, -⟩, hx⟩ := hS (by omega)
    obtain ⟨i, -, -, hby, -⟩ := hx (by omega)
    exact ⟨as, aid, _, _, hls, hby (by omega)⟩

/-- **`G7Facts` at every reached position of `g7_roundtrip.ll`**: the premise of
`RunHypG7rtF6.runHypF6_g7_of`. -/
theorem reach_g7_inv : ∀ F x, Reach6 g7P F x → G7Facts x :=
  fun F x hR => g7Facts_of_tinv (reach_g7_tpl F x hR)

/-- **`RunHypF6` for `g7_roundtrip.ll`**, with no premise left. -/
theorem runHypF6_g7 : RunHypF6 g7P := runHypF6_g7_of reach_g7_inv

/-- **Rule-6 instance**: at `LdstReachedF6.g7_store_reached`'s reached position (`%q`'s `load`, `%p`
the wildcard pointer `(A, none)` and `%s`'s bytes its bytes), the template invariant holds, so
`reach_g7_inv` is not vacuous at the wildcard `load`. -/
theorem g7_tpl_at_store : ∃ (F : FTab) (x : VPos) (A : Z), Reach6 g7P F x ∧ TInv g7Layout g7I x ∧
    G7Facts x ∧ (∃ md c, x.top.code = ((IId qId, INSTR_Load ptrT (ptrT, locE sId) [al8]), md) :: c) ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) := by
  obtain ⟨F, x, A, -, -, hR, hc, hp, -⟩ := g7_store_reached
  exact ⟨F, x, A, hR, reach_g7_tpl F x hR, reach_g7_inv F x hR, hc, hp⟩

end Equiv.Whole.RunHypG7rtInvF6

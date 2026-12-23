import Equiv.Whole.F6PtrIntRun

/-!
# RunHypF6, the whole-hypothesis instance: `sir_store_ok.ll`

`sir_store_ok.ll` is one block:
`%x = alloca i32, align 4`, `store i32 42, ptr %x`, `%s = alloca ptr, align 8`,
`store ptr %x, ptr %s`, `%q = load ptr, ptr %s`, `%v = load i32, ptr %q`, `ret i32 %v`.
It keeps a pointer in memory and loads through it. This file proves `RunHypF6 sir_store_okP`: all
of F6's run hypotheses (F4's six clauses over `Reach6`, and the seven F6 clauses) at **every**
`Reach6` position.

The proof is a run invariant (`Inv`) over F6's machine (the method of `F6PtrIntRun`):
* the call stack is empty, the terminator is the block's `ret`, and the code is the block's code
  from some index `k ≤ 6` on;
* Vellvm's memory keys are below `lowBound + keyB k`;
* from `k = 1`, `%x` is a logged 4-byte block of allocation `aidx` (`SlotX`); from `k = 3`, `%s` is a
  logged 8-byte block of `aids ≠ aidx` above it (`SlotS`); from `k = 4`, `%s`'s 8 bytes are `%x`'s
  pointer bytes in order (`PtrAt`); from `k = 5`, `%q` is `%x`'s pointer.

`reach_inv` proves every reached position satisfies `Inv`; the clauses are then read off `Inv`
position by position. Standard axioms only.
-/

namespace Equiv.Whole.F6RunHypInst
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 c42)
open Equiv.Whole.F6Mutations (soDf soB0 sId qId so_facts modF4_so lowBound_so keysBelow_va)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev vId : raw_id := Name (string% "v")

/-! ## The block -/

set_option maxRecDepth 10000 in
/-- `sir_store_ok.ll`'s block: the six instructions and the `ret`. -/
theorem so_code : ∃ (mdA mdS mdA2 mdS2 mdL mdL2 : List (metadata dtyp)), soB0.blk_code =
      [((IId xId, INSTR_Alloca i32 [al4]), mdA),
       ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS),
       ((IId sId, INSTR_Alloca ptrT [al8]), mdA2),
       ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local xId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdS2),
       ((IId qId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), mdL),
       ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), mdL2)] ∧
    Equiv.Corr.loadMdNone mdL = true ∧ Equiv.Corr.loadMdNone mdL2 = true ∧
    ∃ iid t op md, soB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨_, _, _, _, _, _, rfl, by decide +kernel, by decide +kernel, _, _, _, _, rfl⟩

/-! ## The run invariant -/

/-- The key bound at index `k`: the entry's `13` (`keysBelow_va`), then each `alloca`'s alignment
and size (`i32` at 4: `+ 8`; `ptr` at 8: `+ 16`). -/
def keyB : Nat → Nat
  | 0 => 13
  | 1 => 21
  | 2 => 21
  | _ => 37

theorem keyB_le (k : Nat) : keyB k ≤ 37 := by
  rcases k with _ | _ | _ | k <;> simp [keyB]

/-- `id` is bound to the pointer `(a, some [aid])` of a logged block of `n` bytes of type `t`
(`alloca t, align al`): `n`-aligned, in `(0, lowBound + 37)`, its `n` bytes owned by `aid` in
Vellvm's memory, and `x.log aid` the entry `logAfter` wrote. -/
def Slot (x : VPos) (id : raw_id) (t : dtyp) (al : annotation dtyp) (n : Nat) (a : Z) (aid : N) : Prop :=
  Maps.lookup id (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
  (n : Int) ∣ a.toInt ∧ 0 < a.toInt ∧
  a.toInt + n ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_okP) + 37 : Nat) ∧
  (∀ i : Nat, i < n → ∃ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid)) ∧
  x.log aid = some ⟨a, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t, declAlign t [al]⟩

/-- `%x`'s block (`alloca i32, align 4`). -/
abbrev SlotX (x : VPos) (a : Z) (aid : N) : Prop := Slot x xId i32 al4 4 a aid

/-- `%s`'s block (`alloca ptr, align 8`). -/
abbrev SlotS (x : VPos) (a : Z) (aid : N) : Prop := Slot x sId ptrT al8 8 a aid

/-- The 8 bytes at `a` are `p`'s pointer bytes in order, owned by `aid`. -/
def PtrAt (x : VPos) (a : Z) (aid : N) (p : Vellvm.Semantics.Interfaces.Pointer.ptr) : Prop :=
  ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + j)) =
    some (BYTE_Pointer p (N.ofNat j), some aid)

notation "LBso" => Equiv.Ops.MemInvInitF4.lowBound (lower sir_store_okP)

/-- The memory and log part of the invariant at index `k`. -/
abbrev InvM (k : Nat) (x : VPos) : Prop :=
  Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (LBso + keyB k) ∧
    (k = 0 → ∀ aid, x.log aid = none) ∧
    (1 ≤ k → ∃ ax aidx, SlotX x ax aidx ∧ (k ≤ 2 → x.st.1.state_provenance = aidx) ∧
      (∀ aid, aid ≠ aidx → k ≤ 2 → x.log aid = none) ∧
      (3 ≤ k → ∃ as aids, SlotS x as aids ∧ aids ≠ aidx ∧ ax.toInt + 4 ≤ as.toInt ∧
        (∀ aid, aid ≠ aidx → aid ≠ aids → x.log aid = none) ∧
        (4 ≤ k → PtrAt x as aids (ax, some [aidx])) ∧
        (5 ≤ k → Maps.lookup qId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (ax, some [aidx]))))))

/-- **The run invariant** (module docstring). -/
def Inv (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = soB0.blk_term ∧ ∃ k, k ≤ 6 ∧ x.top.code = soB0.blk_code.drop k ∧ InvM k x

/-! ## Step facts -/

section steps
open Equiv.Whole.RunHypF3Reach (alloca_al alloca_step store_step hal4 nk_dvd4 RunsTo.det)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS szT read_allocSt_in read_allocSt_out read_setRange_in read_setRange_out
  baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.F6Mutations (store_base_eq baseBytes ss_ptr hal8)

theorem szT_i32 : szT i32 = 4 := by decide +kernel
theorem szT_ptr : szT ptrT = 8 := by decide +kernel
theorem ss_i32N4 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by decide +kernel

/-- No instruction of the block is a call, an intrinsic or a library call. -/
theorem so_noCall : ∀ i ∈ soB0.blk_code, isCall i = false ∧ GlueF4.libIntr? i = none ∧
    GlueF4.libIO? (lower sir_store_okP) i = false := by
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- An `alloca` runs to `allocSt`. -/
theorem alloca_res {F : FTab} {id : raw_id} {t : dtyp} {anns : List (annotation dtyp)} {al : N}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS}
    (hv : dtyp_eqb t (DTYPE_Base DTYPE_Void) = false)
    (hne : Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hea : Vellvm.Semantics.Attributes.explicit_alignment anns = some al)
    (hr : RunsTo F (denote_instr ((IId id, INSTR_Alloca t anns), md) va) s () s') : s' = allocSt s id t al := by
  have hAl := alloca_al t al s.1 hv
  rw [← hea] at hAl
  exact (RunsTo.det hr (alloca_step F id t anns md va hne s _ _ hAl)).2

/-- A `store` of a base value through a local pointer to owned bytes runs to `setRange`. -/
theorem store_res {F : FTab} {n : int_ast} {dtb : dtyp_base} {ve : exp dtyp} {pe : raw_id}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr}
    {s s' : FusedS} {dv : dvalue_base} {a : Z} {aid : N}
    (hv : atomVal (locals s) (some (DTYPE_Base dtb)) ve = some (DVALUE_Base dv))
    (hpe : Maps.lookup pe (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hal : ∀ msg, Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) anns msg =
      Vellvm.Semantics.EOU.raise_ret ())
    (hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base dtb)).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid))
    (hr : RunsTo F (denote_instr ((IVoid n, INSTR_Store (DTYPE_Base dtb, ve) (ptrT, EXP_Ident (ID_Local pe)) anns), md) va)
      s () s') :
    s' = (Equiv.Ops.VState.setMem s.1 (Equiv.Ops.setRange (Equiv.Ops.memV s.1) aid a.toInt (baseBytes dtb dv)), s.2) :=
  (RunsTo.det hr (store_step F n _ ptrT ve (EXP_Ident (ID_Local pe)) anns md va s _ (a, some [aid]) _ hv hpe hal
    (store_base_eq dtb dv s.1 a aid hown))).2

/-- A `load` through a local pointer keeps the state and binds the local. -/
theorem load_res {F : FTab} {id : raw_id} {t : dtyp} {pe : raw_id} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {va : Option Vellvm.Semantics.Interfaces.Pointer.ptr} {s s' : FusedS} {a : dvalue}
    (hmd : Equiv.Corr.loadMdNone md = true) (hpe : Maps.lookup pe (locals s) = some a)
    (hr : RunsTo F (denote_instr ((IId id, INSTR_Load t (ptrT, EXP_Ident (ID_Local pe)) anns), md) va) s () s') :
    ∃ v, Equiv.Ops.runMemE (handle_memoryM (Load t a)) s.1 = .raise_ret (s.1, v) ∧
      s' = withLocals s (Maps.add id v (locals s)) := by
  obtain ⟨σ', v, hR, rfl⟩ := Equiv.Whole.RelF4.load_run_inv F id t ptrT (EXP_Ident (ID_Local pe)) anns md va s s' a hmd hpe hr
  obtain ⟨rfl, -⟩ := Equiv.Whole.RelF4.load_keeps t a s.1 σ' v hR
  exact ⟨v, hR, rfl⟩

/-- Loading `ptr` from one pointer's eight bytes gives that pointer. -/
theorem load_ptrAt {σ σ' : state} {as ax : Z} {aids aidx : N} {v : dvalue}
    (hp : ∀ j : Nat, j < 8 → read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (as.toInt + j)) =
      some (BYTE_Pointer (ax, some [aidx]) (N.ofNat j), some aids))
    (h : Equiv.Ops.runMemE (handle_memoryM (Load ptrT (DVALUE_Base (DVALUE_Pointer (as, some [aids]))))) σ =
      .raise_ret (σ', v)) : v = DVALUE_Base (DVALUE_Pointer (ax, some [aidx])) := by
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ as aids
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp ptrT)
    (fun k hk => ⟨_, hp k (by rw [ss_ptr] at hk; exact hk)⟩)
  have hl8 : vbs.length = 8 := by rw [hl, ss_ptr]
  have hrun : ∀ k (hk : k < vbs.length), vbs[k] = BYTE_Pointer (ax, some [aidx]) (N.ofNat k) := by
    intro k hk
    have h1 := hv k (by rw [← hl]; exact hk)
    rw [hp k (by omega)] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    exact h1.1.symm
  have hss : Equiv.Ops.StoreSizeAgree ptrT (.ptr 0) := by
    unfold Equiv.Ops.StoreSizeAgree; rw [ss_ptr]; rfl
  have hd := Equiv.Ops.ptr_run_decode (ι := ⟨fun _ => some (1, 0)⟩)
    (Equiv.Bridge.PtrRel.alloc ax aidx 1 0 rfl) vbs hl8 hrun hss
  have e := Equiv.Ops.load_run ptrT as aids σ
  erw [e, hr] at h
  change (fun v => (σ, v)) <$> Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue vbs ptrT = _ at h
  rw [hd] at h
  change Vellvm.Semantics.EOU.raise_ret (σ, _) = _ at h
  injection h with h
  injection h with _ h
  exact h.symm

theorem keysBelow_allocSt {s : FusedS} {B : Nat} (hB : 1 ≤ B)
    (h : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) B) (id : raw_id) (t : dtyp) (al : N) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV (allocSt s id t al).1) (B + al.toNat + szT t) := by
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB h al
  intro z b hz
  by_cases hlt : z.toInt < (nkS s al).toInt
  · rw [read_allocSt_out s id t al z hlt] at hz
    have := h z b hz; omega
  · change read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack _ _ _ _)) z = _ at hz
    rw [Equiv.Ops.MainEntryF4.read_alloc] at hz
    split at hz
    · rename_i hh
      rw [Equiv.Ops.MainEntryF4.alloc_bytes_len] at hh
      have h2 := hh.2
      have h1 := hn.1
      have h3 := hn.2
      simp only [Equiv.Ops.memV, nkS, szT] at h1 h2 h3 hlt ⊢
      omega
    · have := h z b hz; omega

theorem keysBelow_setRange {σ : state} {aid : N} {a : Z} {bs : List Vellvm.Semantics.MemoryBytes.memory_byte} {B : Nat}
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ) B)
    (hex : ∀ i : Nat, i < bs.length → ∃ b, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + i)) = some b) :
    Equiv.Ops.MemInvInitF4.KeysBelow
      (Equiv.Ops.memV (Equiv.Ops.VState.setMem σ (Equiv.Ops.setRange (Equiv.Ops.memV σ) aid a.toInt bs))) B := by
  intro z b hz
  change read_byte_raw_mem (Equiv.Ops.setRange _ _ _ _) z = _ at hz
  rw [Equiv.Ops.find_setRange] at hz
  split at hz
  · rename_i hh
    obtain ⟨b', hb'⟩ := hex (z.toInt - a.toInt).toNat (by omega)
    have e : Z.ofInt (a.toInt + ((z.toInt - a.toInt).toNat : Nat)) = z := by
      rw [show a.toInt + ((z.toInt - a.toInt).toNat : Nat) = z.toInt by omega, Equiv.Bridge.Num.Z_ofInt_toInt]
    rw [e] at hb'
    exact hK z b' hb'
  · exact hK z b hz

/-- A slot carries over when its local, its bytes' owner and its log entry do. -/
theorem Slot.mono {x y : VPos} {id : raw_id} {t : dtyp} {al : annotation dtyp} {n : Nat} {a : Z} {aid : N}
    (h : Slot x id t al n a aid)
    (hl : Maps.lookup id (locals y.st) = Maps.lookup id (locals x.st))
    (hm : ∀ i : Nat, i < n → ∀ mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (a.toInt + i)) = some (mb, some aid) →
      ∃ mb', read_byte_raw_mem (Equiv.Ops.memV y.st.1) (Z.ofInt (a.toInt + i)) = some (mb', some aid))
    (hlog : y.log aid = x.log aid) : Slot y id t al n a aid := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hl.trans h1, h2, h3, h4, fun i hi => ?_, hlog.trans h6⟩
  obtain ⟨mb, hmb⟩ := h5 i hi
  exact hm i hi mb hmb

end steps


/-! ## The six steps -/

section six
open Equiv.Whole.RunHypF3Reach (nk_dvd4 hal4)
open Equiv.Whole.RunHypF3frExamples (nk_dvd8)
open Equiv.Whole.F6PtrMixRun (allocSt nkS npS szT read_allocSt_in read_allocSt_out read_setRange_in read_setRange_out
  baseBytes_ptr_get baseBytes_ptr_len)
open Equiv.Whole.F6Mutations (baseBytes ss_ptr hal8)

theorem ne_xs : sId ≠ xId := by decide
theorem ne_xq : qId ≠ xId := by decide
theorem ne_sq : qId ≠ sId := by decide
theorem ne_vx : vId ≠ xId := by decide
theorem ne_vs : vId ≠ sId := by decide
theorem ne_vq : vId ≠ qId := by decide

theorem nk_bound {s : FusedS} {B : Nat} (hB : 1 ≤ B)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV s.1) B) (al : N) :
    0 < (nkS s al).toInt ∧ (nkS s al).toInt ≤ B + al.toNat :=
  Equiv.Ops.MemInvInitF4.nextKey_le hB hK al

set_option maxRecDepth 10000 in
theorem step0 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hm : InvM 0 x)
    (hr : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId xId, INSTR_Alloca i32 [al4]), md) x.st y.st x.log y.log) : InvM 1 y := by
  obtain ⟨hK, h0, -⟩ := hm
  have hs := alloca_res (al := 4) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al4] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup xId (locals (allocSt x.st xId i32 4)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hlb := lowBound_so
  simp only [keyB] at hK
  have hnk := nk_bound (s := x.st) (by omega) hK 4
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨nkS x.st 4, npS x.st, ⟨?_, nk_dvd4 _, hnk.1, ?_, ?_, ?_⟩,
    fun _ => by rw [hs]; rfl, fun a ha _ => ?_, fun h => absurd h (by omega)⟩⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) (by omega) hK xId i32 4
    rw [h4, szT_i32] at this
    exact this
  · rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · have := hnk.2; omega
  · intro i hi; rw [hs]; exact read_allocSt_in x.st xId i32 4 i (by rw [szT_i32]; exact hi)
  · rw [hlog]; simp
  · rw [hlog]; simp [ha, h0 rfl a]

theorem bb_i32_len (dv : dvalue_base) : (baseBytes (DTYPE_I 32) dv).length = 4 := by
  simp only [baseBytes, List.length_map, List.length_range]; decide +kernel

set_option maxRecDepth 10000 in
theorem step1 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hm : InvM 1 x)
    (hr : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), md) x.top.va)
      x.st () y.st)
    (hl : logAfter F ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), md) x.st y.st x.log y.log) :
    InvM 2 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, -, h1⟩ := hm
  obtain ⟨ax, aidx, ⟨hlx, hd, hp, hb, hown, hlg⟩, hprov, hnone, -⟩ := h1 (Nat.le_refl _)
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals x.st) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hs := store_res (dtb := DTYPE_I 32) hv42 hlx (hal4 ax aidx hd)
    (fun i hi => hown i (by rw [ss_i32N4] at hi; exact hi)) hr
  have hlen := bb_i32_len dv42
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨ax, aidx, ⟨?_, hd, hp, hb, ?_, ?_⟩, fun _ => ?_,
    fun a ha _ => ?_, fun h => absurd h (by omega)⟩⟩
  · rw [hs]
    exact keysBelow_setRange hK (fun i hi => by obtain ⟨mb, h⟩ := hown i (by omega); exact ⟨_, h⟩)
  · rw [hs]; exact hlx
  · intro i hi; rw [hs]
    exact ⟨_, read_setRange_in x.st.1 aidx ax _ i (by omega)⟩
  · rw [hl]; exact hlg
  · rw [hs]; exact hprov (by omega)
  · rw [hl]; exact hnone a ha (by omega)

/-- An owned byte lies below the next key. -/
theorem lt_nk {s : FusedS} {z : Z} {b : _} (h : read_byte_raw_mem (Equiv.Ops.memV s.1) z = some b) (al : N) :
    z.toInt < (nkS s al).toInt :=
  Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV s.1) al z (by simp only [read_byte_raw_mem] at h; rw [h]; simp)

set_option maxRecDepth 10000 in
theorem step2 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hm : InvM 2 x)
    (hr : RunsTo F (denote_instr ((IId sId, INSTR_Alloca ptrT [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId sId, INSTR_Alloca ptrT [al8]), md) x.st y.st x.log y.log) : InvM 3 y := by
  obtain ⟨hK, -, h1⟩ := hm
  obtain ⟨ax, aidx, ⟨hlx, hd, hp, hb, hown, hlg⟩, hprov, hnone, -⟩ := h1 (by omega)
  have hs := alloca_res (al := 8) rfl rfl rfl hr
  obtain ⟨n, v, base, aid, hn, hlv, hpo, hlog⟩ := hl
  have hne : Vellvm.Utils.ListUtil.find_option ann_num_elements [al8] = none := rfl
  unfold AllocaCount at hn; rw [hne] at hn; subst hn
  have e : Maps.lookup sId (locals (allocSt x.st sId ptrT 8)) = some _ := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  rw [hs, e] at hlv
  cases hlv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpo
  obtain ⟨rfl, rfl⟩ := hpo
  have hlb := lowBound_so
  simp only [keyB] at hK
  have hnk := nk_bound (s := x.st) (by omega) hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hnk
  have hax : ax.toInt + 4 ≤ (nkS x.st 8).toInt := by
    obtain ⟨mb, h⟩ := hown 3 (by omega)
    have := lt_nk h 8
    rw [Z.toInt_ofInt] at this
    push_cast at this; omega
  have hpne : npS x.st ≠ aidx := by
    intro h
    have := Equiv.Ops.next_provenance_toNat_gt x.st.1.state_provenance
    have h' : Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance = aidx := h
    rw [h', hprov (by omega)] at this; omega
  have hlx' : Maps.lookup xId (locals y.st) = Maps.lookup xId (locals x.st) := by
    rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_xs
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨ax, aidx, ⟨hlx'.trans hlx, hd, hp, hb, ?_, ?_⟩,
    fun h => absurd h (by omega), fun _ _ h => absurd h (by omega),
    fun _ => ⟨nkS x.st 8, npS x.st, ⟨?_, nk_dvd8 _, hnk.1, ?_, ?_, ?_⟩, hpne, hax, fun a ha hb' => ?_,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩⟩
  · rw [hs]
    have := keysBelow_allocSt (s := x.st) (by omega) hK sId ptrT 8
    rw [h8, szT_ptr] at this
    exact this
  · intro i hi
    obtain ⟨mb, h⟩ := hown i hi
    rw [hs, read_allocSt_out x.st sId ptrT 8 _ (by rw [Z.toInt_ofInt]; omega)]
    exact ⟨_, h⟩
  · rw [hlog]; simp only [Ne.symm hpne, ite_false]; exact hlg
  · rw [hs]; exact e
  · have := hnk.2; omega
  · intro i hi; rw [hs]; exact read_allocSt_in x.st sId ptrT 8 i (by rw [szT_ptr]; exact hi)
  · rw [hlog]; simp
  · rw [hlog]; simp only [hb', ite_false]; exact hnone a ha (by omega)

set_option maxRecDepth 10000 in
theorem step3 {F : FTab} {md : List (metadata dtyp)} {x y : VPos}
    (hm : InvM 3 x)
    (hr : RunsTo F (denote_instr ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local xId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), md)
      x.top.va) x.st () y.st)
    (hl : logAfter F ((IVoid 1, INSTR_Store (ptrT, EXP_Ident (ID_Local xId)) (ptrT, EXP_Ident (ID_Local sId)) [al8]), md)
      x.st y.st x.log y.log) :
    InvM 4 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, -, h1⟩ := hm
  obtain ⟨ax, aidx, ⟨hlx, hd, hp, hb, hown, hlg⟩, -, -, h3⟩ := h1 (by omega)
  obtain ⟨as, aids, ⟨hls, hds, hps, hbs, howns, hlgs⟩, hne, hlt, hnone, -, -⟩ := h3 (Nat.le_refl _)
  have hs := store_res (dtb := DTYPE_Pointer) (ve := EXP_Ident (ID_Local xId)) hlx hls (hal8 as aids hds)
    (fun i hi => howns i (by rw [ss_ptr] at hi; exact hi)) hr
  have hlen := baseBytes_ptr_len (ax, some [aidx])
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨ax, aidx, ⟨?_, hd, hp, hb, ?_, ?_⟩,
    fun h => absurd h (by omega), fun _ _ h => absurd h (by omega),
    fun _ => ⟨as, aids, ⟨?_, hds, hps, hbs, ?_, ?_⟩, hne, hlt, fun a h1 h2 => ?_, fun _ => ?_,
      fun h => absurd h (by omega)⟩⟩⟩
  · rw [hs]
    exact keysBelow_setRange hK (fun i hi => by obtain ⟨mb, h⟩ := howns i (by omega); exact ⟨_, h⟩)
  · rw [hs]; exact hlx
  · intro i hi
    obtain ⟨mb, h⟩ := hown i hi
    rw [hs]
    exact ⟨mb, (read_setRange_out _ _ _ _ _ (by rw [Z.toInt_ofInt]; omega)).trans h⟩
  · rw [hl]; exact hlg
  · rw [hs]; exact hls
  · intro i hi; rw [hs]
    exact ⟨_, read_setRange_in x.st.1 aids as _ i (by omega)⟩
  · rw [hl]; exact hlgs
  · rw [hl]; exact hnone a h1 h2
  · intro j hj
    rw [hs]
    show read_byte_raw_mem (Equiv.Ops.memV (Equiv.Ops.VState.setMem x.st.1 (Equiv.Ops.setRange (Equiv.Ops.memV x.st.1) aids as.toInt
      (baseBytes DTYPE_Pointer (DVALUE_Pointer (ax, some [aidx])))))) _ = _
    rw [read_setRange_in x.st.1 aids as _ j (by omega), baseBytes_ptr_get]

/-- `Inv`'s memory part carries over a step that only binds a fresh local. -/
theorem slot_bind {x y : VPos} {id lid : raw_id} {t : dtyp} {al : annotation dtyp} {n : Nat} {a : Z} {aid : N}
    (h : Slot x id t al n a aid) (hne : lid ≠ id) {v : dvalue}
    (hs : y.st = withLocals x.st (Maps.add lid v (locals x.st))) (hl : y.log = x.log) : Slot y id t al n a aid :=
  Slot.mono h (by rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_ne _ _ hne)
    (fun i _ mb h => ⟨mb, by rw [hs]; exact h⟩) (by rw [hl])

set_option maxRecDepth 10000 in
theorem step4 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hmd : Equiv.Corr.loadMdNone md = true)
    (hm : InvM 4 x)
    (hr : RunsTo F (denote_instr ((IId qId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId qId, INSTR_Load ptrT (ptrT, EXP_Ident (ID_Local sId)) [al8]), md) x.st y.st x.log y.log) :
    InvM 5 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, -, h1⟩ := hm
  obtain ⟨ax, aidx, hx, -, -, h3⟩ := h1 (by omega)
  obtain ⟨as, aids, hsl, hne, hlt, hnone, hpt, -⟩ := h3 (by omega)
  obtain ⟨v, hR, hs⟩ := load_res hmd hsl.1 hr
  have hv := load_ptrAt (hpt (Nat.le_refl _)) hR
  subst hv
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨ax, aidx, slot_bind hx ne_xq hs hl,
    fun h => absurd h (by omega), fun _ _ h => absurd h (by omega),
    fun _ => ⟨as, aids, slot_bind hsl ne_sq hs hl, hne, hlt, fun a h1 h2 => by rw [hl]; exact hnone a h1 h2,
      fun _ j hj => by rw [hs]; exact hpt (Nat.le_refl _) j hj,
      fun _ => by rw [hs]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _⟩⟩⟩
  rw [hs]; exact hK

set_option maxRecDepth 10000 in
theorem step5 {F : FTab} {md : List (metadata dtyp)} {x y : VPos} (hmd : Equiv.Corr.loadMdNone md = true)
    (hm : InvM 5 x)
    (hr : RunsTo F (denote_instr ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), md) x.top.va) x.st () y.st)
    (hl : logAfter F ((IId vId, INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), md) x.st y.st x.log y.log) :
    InvM 6 y := by
  have hl : y.log = x.log := hl
  obtain ⟨hK, -, h1⟩ := hm
  obtain ⟨ax, aidx, hx, -, -, h3⟩ := h1 (by omega)
  obtain ⟨as, aids, hsl, hne, hlt, hnone, hpt, hq⟩ := h3 (by omega)
  obtain ⟨v, -, hs⟩ := load_res hmd (hq (Nat.le_refl _)) hr
  refine ⟨?_, fun h => absurd h (by omega), fun _ => ⟨ax, aidx, slot_bind hx ne_vx hs hl,
    fun h => absurd h (by omega), fun _ _ h => absurd h (by omega),
    fun _ => ⟨as, aids, slot_bind hsl ne_vs hs hl, hne, hlt, fun a h1 h2 => by rw [hl]; exact hnone a h1 h2,
      fun _ j hj => by rw [hs]; exact hpt (by omega) j hj,
      fun _ => by rw [hs, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ ne_vq]; exact hq (Nat.le_refl _)⟩⟩⟩
  rw [hs]; exact hK

end six

set_option maxRecDepth 10000 in
/-- **`Inv` is kept by F6's steps.** -/
theorem inv_step {F : FTab} {x y : VPos} (hx : Inv x) (h : VStep6 (lower sir_store_okP) F x y) : Inv y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hcs, hterm, k, hk, hcode, hm⟩ := hx
  simp only at hcs hterm hcode hm
  subst hcs
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, hL1, hL2, iid, tr, opr, mdr, hret⟩ := so_code
  cases hc : fr.code with
  | nil =>
    exfalso
    rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, -⟩, -⟩
    · exact Equiv.Whole.RunHypF3Ctl.vstep_ret_nil hc iid tr opr mdr (hterm.trans hret) hs
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | cons i c =>
    have hi : i ∈ soB0.blk_code := List.mem_of_mem_drop (by rw [← hcode, hc]; exact List.mem_cons_self)
    obtain ⟨hnc, hni, hnio⟩ := so_noCall i hi
    rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, hok⟩, -⟩
    · obtain ⟨s', log', rfl, hr, hla⟩ := Equiv.Whole.RunHypF3Ctl.vstep_instr_inv hc hnc hs
      have hc' : c = soB0.blk_code.drop (k + 1) := by
        rw [← List.tail_drop, ← hcode, hc]; rfl
      have hk' : k + 1 ≤ 6 := by
        have hlen : soB0.blk_code.length = 6 := by rw [hblk]; rfl
        have : (soB0.blk_code.drop k).length ≠ 0 := by rw [← hcode, hc]; simp
        rw [List.length_drop, hlen] at this
        omega
      refine ⟨rfl, hterm, k + 1, hk', hc', ?_⟩
      rw [hblk] at hcode
      rcases k with _ | _ | _ | _ | _ | _ | k
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step0 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step1 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step2 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step3 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hm hr hla
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step4 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hL1 hm hr hla
      · simp only [List.drop, hc, List.cons.injEq] at hcode
        obtain ⟨rfl, -⟩ := hcode
        exact step5 (x := ⟨fr, [], s, log⟩) (y := ⟨{ fr with code := c }, [], s', log'⟩) hL2 hm hr hla
      · omega
    · exfalso
      cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' hn =>
        rw [hc] at hc'; cases hc'; rw [hni] at hn; cases hn
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
        rw [hc] at hc'; cases hc'
        have := hok _ _ hc hni
        rw [hnio] at this; cases this

theorem inv_steps {F : FTab} {x y : VPos} (hx : Inv x) (h : VSteps6 (lower sir_store_okP) F x y) : Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (inv_step hx h1)

set_option maxRecDepth 10000 in
/-- **Every reached position of `sir_store_ok.ll` satisfies `Inv`.** -/
theorem reach_inv {F : FTab} {x : VPos} (h : Reach6 sir_store_okP F x) : Inv x := by
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, hV, -, -, ha⟩ := h
  refine inv_steps ?_ hs
  obtain ⟨hdf, -, hfind, hargs, -⟩ := so_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_sir_store_ok, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  subst ha
  have e : combine_lists_varargs (df_args soDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_so (by rw [lower_sir_store_ok]; decide +kernel) hV
  refine ⟨rfl, rfl, 0, by omega, rfl, ?_, fun _ _ => rfl, fun h => absurd h (by omega)⟩
  exact keysBelow_va (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

end Equiv.Whole.F6RunHypInst

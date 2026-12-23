import Equiv.Whole.MemF6InitF6Ptr
import Equiv.Ops.SerFragFacing
import Equiv.Ops.MemInitStore

/-!
# `NullBytesFrag` along the F6 entry set-up

`MemF6InitF6Ptr.ptrBytesFrag_of_PN` takes `NullBytesFrag μ s m` (a Vellvm `null` pointer byte owned
by a mapped allocation whose LLVM2Lean block is alive faces a `.frag`) as the named premise `hnull`.
This file discharges it along the entry set-up, step by step, at every initialiser (scalar `ptr null`
and aggregates with `null` leaves alike):

* `NullBytesFrag.write_core`: a write of `vbs` (Vellvm, `setRange`) facing `lbs1 ++ lbs2`
  (LLVM2Lean, `writeBytes`) keeps it when Vellvm's pointer bytes of `vbs` face fragments of `lbs1`
  (`FragFacing`) and the allocation ends within `vbs` (`hsz`), so `lbs2` (LLVM2Lean's zero tail)
  faces no Vellvm byte of `aid`.
* `fragFacing_encodeInit`: `initGlobal`'s bytes `encodeInit t w size` split as such an
  `lbs1 ++ lbs2` for Vellvm's serialisation `vbs` of a related value: at a non-pad offset
  `encodeInit` is `encode`, whose fragments face Vellvm's pointer bytes (`SerFragFacing.serF_ok`,
  aggregates included); at a pad offset, and everywhere for an all-poison value, `encode` is poison,
  which no Vellvm pointer byte relates to (`not_byteRel_ptr_poison`).
* `nullBytesFrag_init_store`: one initialiser, Vellvm's `Store` and LLVM2Lean's `initGlobal`
  (`MemInitStore.init_store_agree`'s premises, with `valNoprov w = false`).
* `NChain` / `nullBytesFrag_chain`: the initialiser loop, carrying `MemInv` (`MemInv.init_store`).
* `nullBytesFrag_noNull` / `nullBytesFrag_allocs`: before the stores Vellvm's memory holds only
  `argv`'s string pointer `(16, some [2])`, so `NullBytesFrag` is vacuous there.
* `nullBytesFrag_main_varargs`: `i32 @main()`'s varargs `alloca`/`store` on the pushed frame writes
  bytes owned by a Vellvm-only allocation (unmapped), and `Mem.pushFrame` keeps blocks and bytes.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.MemF6InitF6Null

open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte dvalue_to_memory_bytes)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.LLVMEvents (Store Alloca)
open Equiv.Bridge Equiv.Ops
open Equiv.Whole.PtrBytesInitF6 Equiv.Whole.MemF6InitF6Ptr
open Equiv.Whole.RelF3 (valNoprov)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open LLVM2Lean.IR (Mem Byte Ty Val encode)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Writes -/

/-- **A write keeps `NullBytesFrag`**, in `setRange` form: Vellvm's `vbs` over `aid`'s addresses
from `addr`, LLVM2Lean's `lbs1 ++ lbs2` at the same offset of `aid`'s block, with `vbs`'s pointer
bytes facing fragments of `lbs1` and `aid`'s allocation ending within `vbs` (`hsz`). -/
theorem NullBytesFrag.write_core {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (h : NullBytesFrag μ s m)
    (addr : Z) (aid : N) (db : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (db, base)) (h0 : base.toInt ≤ addr.toInt)
    (vbs : List memory_byte) (lbs1 lbs2 : List Byte) (hlen : vbs.length = lbs1.length)
    (hsz : μ.size aid ≤ (addr.toInt - base.toInt).toNat + vbs.length)
    (hfr : FragFacing vbs lbs1) :
    NullBytesFrag μ (VState.setMem s (setRange (memV s) aid addr.toInt vbs))
      (m.writeBytes db (addr.toInt - base.toInt).toNat (lbs1 ++ lbs2)) := by
  intro x i aid' b base' k hr hb hk hal
  change read_byte_raw_mem (setRange (memV s) aid addr.toInt vbs) x = _ at hr
  rw [find_setRange] at hr
  rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
  rw [LLVM2Lean.IR.Mem.byteAt_writeBytes]
  split at hr
  · rename_i hin
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨hv, he⟩ := hr
    cases he
    rw [hι] at hb; cases hb
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, by omega, by simp; omega⟩)]
    obtain ⟨q, j', as, hq⟩ := hfr _ _ (by omega) _ i hv
    refine ⟨q, j', as, ?_⟩
    rw [List.getElem_append_left (by omega)]
    rw [← hq]
    congr 1
    omega
  · rename_i hno
    split
    · rename_i hin'
      obtain ⟨hbe, h1, h2⟩ := hin'
      obtain ⟨aid0, b0, base0, k0, e1, e2, -, e4, e5, -⟩ :=
        hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
      cases e1
      rw [hb] at e2; cases e2
      have hb' : μ.ι.blockOf aid = some (b, base) := by rw [hι, hbe]
      have := hmem.inj.2 _ _ _ _ _ hb hb'
      subst this
      rw [hι] at hb; cases hb
      exact absurd ⟨by omega, by omega⟩ hno
    · exact h x i aid' b base' k hr hb hk hal

/-- **A write by an unmapped allocation keeps `NullBytesFrag`** (LLVM2Lean unchanged). -/
theorem NullBytesFrag.write_unmapped {μ : MemMap} {s : VState} {m : Mem} (h : NullBytesFrag μ s m)
    (aid : N) (hι : μ.ι.blockOf aid = none) (a : Int) (vbs : List memory_byte) :
    NullBytesFrag μ (VState.setMem s (setRange (memV s) aid a vbs)) m := by
  intro x i aid' b base k hr hb hk hal
  change read_byte_raw_mem (setRange (memV s) aid a vbs) x = _ at hr
  rw [find_setRange] at hr
  split at hr
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, he⟩ := hr
    cases he
    rw [hι] at hb; cases hb
  · exact h x i aid' b base k hr hb hk hal

/-- Vellvm's pointer bytes do not relate to LLVM2Lean's poison. -/
theorem not_byteRel_ptr_poison {ι : PtrMap} {p : VPtr} {i : N} :
    ¬ ByteRel ι (.BYTE_Pointer p i) Byte.poison := by
  intro h
  generalize hy : Byte.poison = y at h
  cases h <;> simp_all [Byte.poison]

/-- **`initGlobal`'s bytes face Vellvm's serialisation**: `encodeInit t w size` is `lbs1 ++ lbs2`
with `lbs1` as long as `vbs` and facing its pointer bytes with fragments. -/
theorem fragFacing_encodeInit {ι : PtrMap} {t : Ty} {w : Val} {vbs : List memory_byte}
    (hbr : BytesRel ι vbs (encode t w)) (hfr : FragFacing vbs (encode t w)) (size : Nat)
    (hsz : t.storeSize ≤ size) :
    ∃ lbs1 lbs2, LLVM2Lean.IR.encodeInit t w size = lbs1 ++ lbs2 ∧ vbs.length = lbs1.length ∧
      FragFacing vbs lbs1 := by
  have hl : vbs.length = t.storeSize := by rw [hbr.length, LLVM2Lean.IR.length_encode]
  -- a Vellvm pointer byte of `vbs` does not face a poison byte of `encode t w`
  have hnp : ∀ i (h1 : i < vbs.length) (h2 : i < (encode t w).length) p j,
      vbs[i] = .BYTE_Pointer p j → (encode t w)[i] ≠ Byte.poison := by
    intro i h1 h2 p j hv he
    have hr := hbr.get i h1 h2
    rw [hv, he] at hr
    exact not_byteRel_ptr_poison hr
  unfold LLVM2Lean.IR.encodeInit
  split
  · rename_i hall
    refine ⟨Byte.poisons vbs.length, Byte.poisons (size - vbs.length), ?_, by simp, ?_⟩
    · simp only [Byte.poisons, List.replicate_append_replicate]
      congr 1; omega
    · intro i h1 h2 p j hv
      have h2' : i < (encode t w).length := by rw [← hbr.length]; exact h1
      have := List.all_eq_true.1 hall _ (List.getElem_mem h2')
      exact absurd (beq_iff_eq.1 this) (hnp i h1 h2' p j hv)
  · refine ⟨_, _, rfl, by simp [hbr.length], ?_⟩
    intro i h1 h2 p j hv
    have h2' : i < (encode t w).length := by rw [← hbr.length]; exact h1
    rw [List.getElem_mapIdx]
    split
    · rename_i hpad
      have hp := encode_isPad t w i hpad
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2', Option.getD_some] at hp
      exact absurd hp (hnp i h1 h2' p j hv)
    · exact hfr i h1 h2' p j hv

/-! ## One initialiser -/

/-- **One initialiser keeps `NullBytesFrag`**: Vellvm's `Store dt (base, [aid]) v` and LLVM2Lean's
`initGlobal b t w` at related values (`init_store_agree`'s premises, `w` without a `noprov`
pointer). Aggregates are covered (`SerFragFacing.serF_ok`). -/
theorem nullBytesFrag_init_store (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (h : NullBytesFrag μ s m)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t)
    (hst : t.storable = true)
    (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w) (hnp : valNoprov w = false)
    (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hsz : μ.size aid ≤ t.storeSize)
    {s' : VState} {u : Unit}
    (hr : runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s = .raise_ret (s', u))
    {m' : Mem} (hL : m.initGlobal b t w = .ok m') :
    NullBytesFrag μ s' m' := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have hdv : dvalue_to_memory_bytes dt v none = .raise_ret vbs := by
    simp only [dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have e1 : runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s =
      runMemE (write_bytes (base, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift]
    rw [hdv]
    rfl
  rw [e1] at hr
  have hfr := Equiv.Ops.SerFragFacing.serFragFacing μ.ι dt v t w hv hlay hbv hst hnp vbs hdv
  -- LLVM2Lean: `initGlobal` writes `encodeInit t w k.size` at offset 0
  unfold Mem.initGlobal at hL
  simp only [hst, not_true_eq_false, ite_false] at hL
  split at hL
  · rename_i k hk
    split at hL
    · rename_i hfit
      cases hL
      have hl : vbs.length = t.storeSize := by rw [hbr.length, LLVM2Lean.IR.length_encode]
      obtain ⟨lbs1, lbs2, he, hlen, hfr1⟩ := fragFacing_encodeInit hbr hfr k.size hfit.2
      by_cases hall : ∀ i < vbs.length, OwnedAt (memV s) aid (Z.ofInt (base.toInt + i))
      · rw [runMemE_write_bytes s base aid vbs hall] at hr
        cases hr
        have := NullBytesFrag.write_core hmem h base aid b base hι (Int.le_refl _) vbs lbs1 lbs2 hlen
          (by simp; omega) hfr1
        rw [he]
        simpa using this
      · obtain ⟨i, hi, hno⟩ : ∃ i < vbs.length, ¬ OwnedAt (memV s) aid (Z.ofInt (base.toInt + i)) := by
          simpa using hall
        obtain ⟨e, he'⟩ := runMemE_write_bytes_ub s base aid vbs
          (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩
        rw [he'] at hr; cases hr
    · cases hL
  · cases hL

/-! ## The initialiser loop -/

/-- One initialiser of the loop, both sides, with `MemInv.init_store`'s premises and `w` without a
`noprov` pointer; `m0` is the memory before the loop (the blocks' records, kept by `initGlobal`). -/
def NStep (μ : MemMap) (m0 : Mem) (s : VState) (m : Mem) (s' : VState) (m' : Mem) : Prop :=
  ∃ (dt : Vellvm.Syntax.DynamicTypes.dtyp) (t : Ty) (v : dvalue) (w : Val) (aid : N)
    (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
    LayoutAgree dt t ∧ ByteVecs t ∧ t.storable = true ∧ ValRel μ.ι dt v w ∧ t.admits w = true ∧
    valNoprov w = false ∧ μ.ι.blockOf aid = some (b, base) ∧ m0.meta? b = some k ∧
    k.live = .alive ∧ (k.kind = .global ∨ k.kind = .const) ∧ μ.size aid = t.storeSize ∧
    t.storeSize ≤ k.size ∧ (∀ i < t.storeSize, t.isPad i = true → μ.pad b i = true) ∧
    runMemE (handle_memoryM (Store dt (vptr (base, some [aid])) v)) s = .raise_ret (s', ()) ∧
    m.initGlobal b t w = .ok m'

/-- The initialiser loop: a chain of `NStep`s. -/
inductive NChain (μ : MemMap) (m0 : Mem) : VState → Mem → VState → Mem → Prop
  | nil (s : VState) (m : Mem) : NChain μ m0 s m s m
  | cons {s m s1 m1 s' m'} (h : NStep μ m0 s m s1 m1) (tl : NChain μ m0 s1 m1 s' m') :
      NChain μ m0 s m s' m'

/-- **The initialiser loop keeps `NullBytesFrag`** (and `MemInv`, `MemInv.init_store`). -/
theorem nullBytesFrag_chain {μ : MemMap} {m0 : Mem} {s s' : VState} {m m' : Mem}
    (hc : NChain μ m0 s m s' m') (hinv : MemInv μ s m) (hb : m.blocks = m0.blocks)
    (h : NullBytesFrag μ s m) :
    MemInv μ s' m' ∧ NullBytesFrag μ s' m' := by
  induction hc with
  | nil s m => exact ⟨hinv, h⟩
  | cons hs _ ih =>
    obtain ⟨dt, t, v, w, aid, b, base, k, hlay, hbv, hst, hvr, hadm, hnp, hι, hk, hal, hkind, hsz,
      hksz, hpad, hr, hL⟩ := hs
    obtain ⟨s1', m1', hr', hL', h1⟩ := MemInv.init_store μ _ _ hinv dt t hlay hbv hst v w hvr hadm
      aid b base hι (by simp only [Mem.meta?, hb]; exact hk) hal hkind hsz hksz hpad
    have e1 := hr.symm.trans hr'
    injection e1 with e1; injection e1 with e1
    subst e1
    rw [hL] at hL'; cases hL'
    exact ih h1 ((Equiv.Ops.MemInvInitF4.initGlobal_blocks hL).trans hb)
      (nullBytesFrag_init_store μ _ _ hinv.rel h dt t hlay hbv hst v w hvr hnp aid b base hι
        (by omega) hr hL)

/-! ## Before the stores, and `@main`'s varargs block -/

/-- **No `null` byte, no premise**: `NullBytesFrag` holds when Vellvm's memory has no `null`
pointer byte. -/
theorem nullBytesFrag_noNull {μ : MemMap} {s : VState} {m : Mem}
    (h : PtrBytesP (fun p => p ≠ (Z.ofInt 0, some [])) (memV s)) : NullBytesFrag μ s m := by
  intro x i aid b base k hr
  exact absurd rfl (h x _ i _ hr)

/-- **Before the initialisers**: after `argv`'s set-up (`a4`) and the declarations' and globals'
allocations, Vellvm's only pointer bytes are `argv`'s string pointer, so `NullBytesFrag` holds. -/
theorem nullBytesFrag_allocs {μ : MemMap} {m : Mem} {sD sA : VState} {ysD ysG : List AllocE}
    (hD : VAllocs MemInvVOnlyExamples.a4 ysD sD) (hG : VAllocs sD ysG sA) :
    NullBytesFrag μ sA m := by
  refine nullBytesFrag_noNull (ptrBytesP_vallocs hG (ptrBytesP_vallocs hD (ptrBytesP_a4 ?_)))
  intro he
  have := congrArg Prod.snd he
  simp at this

/-- **`i32 @main()`'s varargs `alloca`/`store` keep `NullBytesFrag`** on the pushed frame
(`MemInvInitMain.main_varargs_F3_vo`'s steps), at any `μ'` with the same block map. -/
theorem nullBytesFrag_main_varargs {μ μ' : MemMap} {s : VState} {m : Mem} (hinv : MemInv μ s m)
    (h : NullBytesFrag μ s m) (hι : μ'.ι = μ.ι)
    (dt : Vellvm.Syntax.DynamicTypes.dtyp) (n : N) (align : Option N)
    (hv : Vellvm.Syntax.DynamicTypes.dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false)
    {s1 : VState} {va}
    (hr1 : runMemE (handle_memoryM (Alloca dt n align)) s.push = .raise_ret (s1, va))
    (v : dvalue) {s2 : VState} {u : Unit}
    (hr2 : runMemE (handle_memoryM (Store dt va v)) s1 = .raise_ret (s2, u)) :
    NullBytesFrag μ' s2 m.pushFrame := by
  obtain ⟨hback, -⟩ := MemInvInitMain.alloca_bytes_back dt n align hv hr1
  obtain ⟨addr, aid, rfl, -, hi, hvo⟩ := hinv.push_vonly dt n align hv hr1
  -- after the `alloca`: Vellvm's pointer bytes are the old ones, `pushFrame` keeps LLVM2Lean's
  have h1 : NullBytesFrag μ' s1 m.pushFrame := by
    intro x i aid' b base k hr hb hk hal
    rw [hι] at hb
    exact h x i aid' b base k (hback _ _ _ _ hr) hb hk hal
  have hnone : μ'.ι.blockOf aid = none := by rw [hι]; exact hvo.2
  obtain ⟨bs, hw⟩ := runMemE_store_write s1 dt addr aid v hr2
  by_cases hall : ∀ i < bs.length, OwnedAt (memV s1) aid (Z.ofInt (addr.toInt + i))
  · rw [runMemE_write_bytes s1 addr aid bs hall] at hw
    cases hw
    exact NullBytesFrag.write_unmapped h1 aid hnone _ bs
  · obtain ⟨i, hi', hno⟩ : ∃ i < bs.length, ¬ OwnedAt (memV s1) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    obtain ⟨e, he⟩ := runMemE_write_bytes_ub s1 addr aid bs
      (fun i _ => hi.rel.owned_or_not aid _) ⟨i, hi', (hi.rel.owned_or_not aid _).resolve_left hno⟩
    rw [he] at hw; cases hw

end Equiv.Whole.MemF6InitF6Null

import Equiv.Sim.InstrF6Load
import Equiv.Whole.F6
import Equiv.Sim.IotaMono

/-!
# Aggregate loads over windows with pointer fragments

The pieces of `InstrF6Mem.load_core6`'s aggregate arms (struct, array, vector) that do not depend
on F6's types.

* `leaf_ok_of_refusal_none`: when LLVM2Lean does not refuse a load (`Fixed.loadRefusal … = none`),
  no leaf of the type hides address bits or reads an unspecified byte (the converse of
  `Fixed.loadRefusal_of_leaves`).
-/

open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
set_option autoImplicit false

namespace Equiv.Sim.InstrF6LoadAgg
open LLVM2Lean.IR
open Equiv.Bridge Equiv.Ops

/-- **A pointer leaf that hides no address bits is a pointer load that hides none**
(llvm2lean `IR/Memory/Mem.lean:1224-1227` against `:1236-1246`): a leaf with a poison
bit, one pointer's fragments in order, or no fragment at all, is not `ptrHidesAddr`. The converse
fails: a mixed null run (`MemLoad.MixedNullRun`) hides no address as a load but its
leaf does. -/
theorem ptrHides_of_leaf {fx : BlockId → Option Fixed} {as : AddrSpace} {bs : List Byte}
    (h : Fixed.leafHidesAddr fx (.ptr as) bs = false) : Fixed.ptrHidesAddr fx as bs = false := by
  unfold Fixed.leafHidesAddr at h
  unfold Fixed.ptrHidesAddr
  dsimp only at h ⊢
  split at h
  · rename_i hp
    exact Bool.and_eq_false_iff.mpr (.inl (Bool.and_eq_false_iff.mpr (.inr (by rw [hp]; rfl))))
  · refine Bool.and_eq_false_iff.mpr ?_
    cases bs with
    | nil => exact .inr rfl
    | cons b rest =>
      cases b with
      | frag p i a =>
        simp only [Bool.not_eq_false', decide_eq_true_eq] at h
        exact .inl (Bool.and_eq_false_iff.mpr (.inl (by simp [Bytes.ptrInOrder, h])))
      | bits v pm =>
        refine .inr ?_
        rw [List.any_eq_false]; intro x hx
        cases x with
        | frag => have := (List.any_eq_false.mp h) _ hx; simp at this
        | _ => simp
      | unspec =>
        refine .inr ?_
        rw [List.any_eq_false]; intro x hx
        cases x with
        | frag => have := (List.any_eq_false.mp h) _ hx; simp at this
        | _ => simp

/-- **No leaf needs a refusal, so the load needs none**, at every type: upstream's
`Fixed.loadRefusal_of_leaves` (`IR/Memory/Laws.lean:1866`) off `ptr`, and at `ptr as` its
one leaf `(0, ptr as)` by `ptrHides_of_leaf`. -/
theorem loadRefusal_of_leaves' {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte}
    (hlen : bs.length = t.storeSize) (h : ∀ ol ∈ Ty.leaves t 0,
      Bytes.leafUnspec ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false ∧
        Fixed.leafHidesAddr fx ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false) :
    Fixed.loadRefusal fx t bs = none := by
  by_cases ht : ∃ as, t = .ptr as
  · obtain ⟨as, rfl⟩ := ht
    have h0 := h (0, .ptr as) (by simp [Ty.leaves])
    simp only [List.drop_zero, List.take_of_length_le (Nat.le_of_eq hlen)] at h0
    have h1 : Bytes.unspecHit (.ptr as) bs = false := by
      unfold Bytes.unspecHit; rw [List.any_eq_false]; rintro ⟨o, lt⟩ hm; simp [(h _ hm).1]
    have h2 : Fixed.loadHidesAddr fx (.ptr as) bs = false := by
      exact ptrHides_of_leaf h0.2
    simp [Fixed.loadRefusal, h1, h2]
  · exact Fixed.loadRefusal_of_leaves (fun as he => ht ⟨as, he⟩) h

/-- **No refusal, so no leaf needs one**: the converse of `Fixed.loadRefusal_of_leaves`, off a
`ptr` load (`ht`, as llvm2lean's `loadRefusal_of_leaves` at `IR/Memory/Laws.lean:1866`:
a `ptr` load's refusal is `ptrHidesAddr`, not its leaf's, `Mem.lean:1253-1257`). -/
theorem leaf_ok_of_refusal_none {fx : BlockId → Option Fixed} {t : Ty} {bs : List Byte}
    (ht : ∀ as, t ≠ .ptr as) (h : Fixed.loadRefusal fx t bs = none) :
    ∀ ol ∈ Ty.leaves t 0,
      Bytes.leafUnspec ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false ∧
        Fixed.leafHidesAddr fx ol.2 ((bs.drop ol.1).take ol.2.storeSize) = false := by
  unfold Fixed.loadRefusal at h
  split at h
  · cases h
  · rename_i hu
    split at h
    · cases h
    · rename_i hh
      intro ol hm
      simp only [Bool.not_eq_true] at hu hh
      unfold Bytes.unspecHit at hu
      unfold Fixed.loadHidesAddr at hh
      split at hh
      · exact absurd rfl (ht _)
      rw [List.any_eq_false] at hu hh
      exact ⟨by simpa using hu ol hm, by simpa using hh ol hm⟩

/-- One pointer's fragments in order: its `ptr` leaf reads no unspecified byte and hides no
address bits (`IR/Memory/Mem.lean:1224-1227`, the head-fragment arm). -/
theorem leaf_ok_frags (fx : BlockId → Option Fixed) (q : Ptr) :
    Bytes.leafUnspec (.ptr 0) (q.frags 0) = false ∧
      Fixed.leafHidesAddr fx (.ptr 0) (q.frags 0) = false := by
  constructor
  · simp [Bytes.leafUnspec, Byte.isUnspec, Ptr.frags_eq]
  · simp [Fixed.leafHidesAddr, Ptr.frags_eq]

/-- A type other than Vellvm's `ptr` has an LLVM2Lean counterpart other than `ptr` (`toTy?`). -/
theorem toTy_ne_ptr {dt : dtyp} {t : Ty} (h : Equiv.Bridge.toTy? dt = some t)
    (hnp : dt ≠ .DTYPE_Base .DTYPE_Pointer) : ∀ as, t ≠ .ptr as := by
  rintro as rfl
  cases dt with
  | DTYPE_Base b =>
    cases b <;> simp [Equiv.Bridge.toTy?] at h hnp
  | DTYPE_Struct p dts => simp [Equiv.Bridge.toTy?] at h
  | DTYPE_Array v n d => cases v <;> simp [Equiv.Bridge.toTy?] at h

/-! ## Lists: `resolveMask` by windows -/

theorem rm_take (r : Byte → Byte) : ∀ (ks : List Bool) (bs : List Byte) (n : Nat),
    (resolveMask r ks bs).take n = resolveMask r (ks.take n) (bs.take n)
  | [], bs, n => by simp
  | _ :: _, [], n => by simp [resolveMask]
  | k :: ks, b :: bs, 0 => by simp [resolveMask]
  | k :: ks, b :: bs, n + 1 => by simp [resolveMask, rm_take r ks bs n]

theorem rm_drop (r : Byte → Byte) : ∀ (ks : List Bool) (bs : List Byte) (n : Nat),
    (resolveMask r ks bs).drop n = resolveMask r (ks.drop n) (bs.drop n)
  | [], bs, n => by simp
  | _ :: _, [], n => by simp [resolveMask]
  | k :: ks, b :: bs, 0 => by simp [resolveMask]
  | k :: ks, b :: bs, n + 1 => by simp [resolveMask, rm_drop r ks bs n]

theorem rm_true (r : Byte → Byte) : ∀ (n : Nat) (bs : List Byte), bs.length ≤ n →
    resolveMask r (List.replicate n true) bs = bs.map r
  | _, [], _ => by cases ‹Nat› <;> rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b :: bs, h => by
    simp only [List.replicate_succ, resolveMask, ite_true, List.map_cons]
    rw [rm_true r n bs (by simp at h; omega)]

/-- A window of a window. -/
theorem win_win {α : Type} (l : List α) (a n b k : Nat) (h : b + k ≤ n) :
    (((l.drop a).take n).drop b).take k = (l.drop (a + b)).take k := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem seg_flat (L : List Bool) : ∀ (n i k : Nat), i < n → k ≤ L.length →
    (((List.replicate n L).flatten.drop (i * L.length)).take k) = L.take k
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, k, _, hk => by
    simp [List.replicate_succ, List.flatten_cons, List.take_append_of_le_length hk]
  | n + 1, i + 1, k, h, hk => by
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
      List.drop_left]
    exact seg_flat L n i k (by omega) hk

/-! ## `Ty.leaves` from any offset -/

mutual
theorem leaves_shift : ∀ (t : Ty) (c : Nat),
    Ty.leaves t c = (Ty.leaves t 0).map (fun ol => (ol.1 + c, ol.2))
  | .arr n t, c => by
    simp only [Ty.leaves, List.map_flatMap]
    congr 1; funext i
    rw [leaves_shift t (c + i * t.allocSize), leaves_shift t (0 + i * t.allocSize), List.map_map]
    congr 1; funext ol; simp only [Function.comp, Prod.mk.injEq, and_true]; omega
  | .struct p fs, c => by simp only [Ty.leaves]; exact fields_shift p fs c 0
  | .vec n t, c => by
    simp only [Ty.leaves]
    split
    · simp only [List.map_map]; congr 1; funext i; simp only [Function.comp, Prod.mk.injEq, and_true]; omega
    · simp
  | .void, c | .int _, c | .byte _, c | .fp _, c | .ptr _, c => by simp [Ty.leaves]
theorem fields_shift (p : Bool) : ∀ (fs : List Ty) (c off : Nat),
    Ty.leavesFields p fs c off = (Ty.leavesFields p fs 0 off).map (fun ol => (ol.1 + c, ol.2))
  | [], _, _ => rfl
  | t :: ts, c, off => by
    simp only [Ty.leavesFields, List.map_append]
    rw [leaves_shift t (c + _), leaves_shift t (0 + _), List.map_map, fields_shift p ts c _]
    congr 1; congr 1; funext ol; simp only [Function.comp, Prod.mk.injEq, and_true]; omega
end

mutual
/-- Each leaf lies inside its type's store size. -/
theorem leaves_bound : ∀ (t : Ty), ∀ ol ∈ Ty.leaves t 0, ol.1 + ol.2.storeSize ≤ t.storeSize
  | .arr n t, ol, h => by
    simp only [Ty.leaves, List.mem_flatMap, List.mem_range] at h
    obtain ⟨i, hi, h⟩ := h
    rw [leaves_shift, List.mem_map] at h
    obtain ⟨ol', hm, rfl⟩ := h
    have := leaves_bound t ol' hm
    have hsa := Ty.storeSize_le_allocSize t
    have hm2 : (i + 1) * t.allocSize ≤ n * t.allocSize := Nat.mul_le_mul_right _ hi
    simp only [Ty.storeSize_arr, Nat.succ_mul] at hm2 ⊢
    omega
  | .vec n t, ol, h => by
    simp only [Ty.leaves] at h
    split at h
    · rename_i hb8
      simp only [List.mem_map, List.mem_range] at h
      obtain ⟨i, hi, rfl⟩ := h
      have hs8 : t.storeSize * 8 = t.bits := by
        simp only [Ty.storeSize, Layout.storeSize, Ty.bits] at hb8 ⊢; omega
      have hm2 : (i + 1) * t.storeSize ≤ n * t.storeSize := Nat.mul_le_mul_right _ hi
      have : n * t.bits = n * t.storeSize * 8 := by rw [← hs8, Nat.mul_assoc]
      simp only [Ty.storeSize_vec, Nat.succ_mul] at hm2 ⊢
      omega
    · simp only [List.mem_singleton] at h; subst h; simp
  | .struct p fs, ol, h => by
    simp only [Ty.leaves] at h
    have := fields_bound p fs 0 1 ol h
    rw [Ty.storeSize_struct]
    have := le_alignTo (Ty.layoutFields p fs 0 1).1 (Ty.layoutFields p fs 0 1).2
    omega
  | .void, ol, h | .int _, ol, h | .byte _, ol, h | .fp _, ol, h | .ptr _, ol, h => by
    simp only [Ty.leaves, List.mem_singleton] at h; subst h; simp
theorem fields_bound (p : Bool) : ∀ (fs : List Ty) (off al : Nat), ∀ ol ∈ Ty.leavesFields p fs 0 off,
    ol.1 + ol.2.storeSize ≤ (Ty.layoutFields p fs off al).1
  | [], _, _, ol, h => by simp [Ty.leavesFields] at h
  | t :: ts, off, al, ol, h => by
    simp only [Ty.leavesFields, List.mem_append] at h
    simp only [Ty.layoutFields]
    have e1 : Ty.fieldAlign p t = (if p then 1 else (Ty.layout t).align) := rfl
    have hA : (Ty.layout t).allocSize = t.allocSize := rfl
    rw [hA]
    rcases h with h | h
    · rw [leaves_shift, List.mem_map] at h
      obtain ⟨ol', hm, rfl⟩ := h
      have := leaves_bound t ol' hm
      have hsa := Ty.storeSize_le_allocSize t
      have := Equiv.Ops.layoutFields_ge p ts
        (alignTo off (if p then 1 else (Ty.layout t).align) + t.allocSize)
        (max al (if p then 1 else (Ty.layout t).align))
      rw [e1] at *
      simp only
      omega
    · rw [e1] at h
      exact fields_bound p ts _ _ ol h
end

/-! ## Leaves with fragments -/

/-- One leaf at offset 0: no refusal when that leaf needs none. -/
theorem refusal_single {fx : BlockId → Option Fixed} {t : Ty} {lbs : List Byte}
    (ht : ∀ as, t ≠ .ptr as) (hlv : Ty.leaves t 0 = [(0, t)]) (hlen : lbs.length = t.storeSize)
    (hok : Bytes.leafUnspec t lbs = false ∧ Fixed.leafHidesAddr fx t lbs = false) :
    Fixed.loadRefusal fx t lbs = none := by
  apply Fixed.loadRefusal_of_leaves ht
  intro ol hm
  rw [hlv, List.mem_singleton] at hm; subst hm
  simpa [List.take_of_length_le (show lbs.length ≤ t.storeSize by omega)] using hok

/-- **A scalar leaf over bytes that may hold pointer fragments** (`MemAggLoad.base_dec` without
`hnf`): integer and floating-point leaves read fragments through `bytes_val_addr`; a `ptr` leaf with a
fragment is one pointer's run (`hrun`, `ptr_run_bytes`), since `leafHidesAddr` is false. -/
theorem base_decR {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (dtb : dtyp_base) (t : Ty) (ht : toTy? (.DTYPE_Base dtb) = some t)
    (hl : layoutOk? (.DTYPE_Base dtb) = true) (hll : LoadLeaves (.DTYPE_Base dtb))
    (vbs : List memory_byte) (lbs : List Byte) (hrel : BytesRel ι vbs lbs) (hlen : lbs.length = t.storeSize)
    (hok : Bytes.leafUnspec t lbs = false ∧ Fixed.leafHidesAddr m.fixedOf t lbs = false)
    (hrun : t = .ptr 0 → (∃ q i as, Byte.frag q i as ∈ lbs) →
      ∃ p, ∀ k (hk : k < vbs.length), vbs[k] = .BYTE_Pointer p (N.ofNat k)) :
    ∃ v, memory_bytes_to_dvalue vbs (.DTYPE_Base dtb) = raise_ret v ∧
      ValRel ι (.DTYPE_Base dtb) v (decode t (resolveMask m.resolveByte (Ty.intMask t) lbs)) := by
  have hsz := nodeOk_sizes _ t ht (layoutOk_node _ hl)
  have hvl : vbs.length = lbs.length := hrel.length
  have htk : Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp
      (.DTYPE_Base dtb)) vbs = vbs :=
    take_all _ _ (by rw [hsz.2]; omega)
  have hr := hrel.get
  have hfin : ∀ dv, memory_bytes_to_dvalue_base vbs dtb = raise_ret dv →
      memory_bytes_to_dvalue vbs (.DTYPE_Base dtb) = raise_ret (.DVALUE_Base dv) := by
    intro dv hdv; unfold memory_bytes_to_dvalue; rw [htk, hdv]; rfl
  cases dtb with
  | DTYPE_I sz =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have hw : sz.toNat % 8 = 0 := by simpa only [LoadLeaves] using hll
    have href := refusal_single (fun _ h => by cases h) (by simp [Ty.leaves]) hlen hok
    have hbv := bytes_val_addr hA hnull _ (.inl ⟨_, rfl, hw⟩) hvl hlen hr href
    rw [show Ty.intMask (.int sz.toNat) = List.replicate (Ty.int sz.toNat).storeSize true from rfl,
      rm_true _ _ _ (by omega)]
    obtain ⟨dv, hdv, hv⟩ := int_decode_of (ι := ι) sz hw
      (by simp only [List.length_map]; rw [hlen]; show (sz.toNat + 7) / 8 = _; omega) hbv
    exact ⟨_, hfin dv hdv, hv⟩
  | DTYPE_FP f =>
    cases f <;> simp only [LoadLeaves] at hll <;> simp [toTy?, fpTy?] at ht <;> subst ht
    · have href := refusal_single (fun _ h => by cases h) (by simp [Ty.leaves]) hlen hok
      have hbv := bytes_val_addr hA hnull _ (.inr ⟨_, rfl⟩) hvl hlen hr href
      rw [show Ty.intMask (.fp .float) = List.replicate (Ty.fp .float).storeSize true from rfl,
        rm_true _ _ _ (by omega)]
      obtain ⟨dv, hdv, hv⟩ := float_decode_of (ι := ι)
        (by simp only [List.length_map]; rw [hlen]; rfl) hbv
      exact ⟨_, hfin dv hdv, hv⟩
    · have href := refusal_single (fun _ h => by cases h) (by simp [Ty.leaves]) hlen hok
      have hbv := bytes_val_addr hA hnull _ (.inr ⟨_, rfl⟩) hvl hlen hr href
      rw [show Ty.intMask (.fp .double) = List.replicate (Ty.fp .double).storeSize true from rfl,
        rm_true _ _ _ (by omega)]
      obtain ⟨dv, hdv, hv⟩ := double_decode_of (ι := ι)
        (by simp only [List.length_map]; rw [hlen]; rfl) hbv
      exact ⟨_, hfin dv hdv, hv⟩
  | DTYPE_Pointer =>
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    rw [show Ty.intMask (.ptr 0) = List.replicate (Ty.ptr 0).storeSize false from rfl,
      resolveMask_false]
    have hl8 : lbs.length = 8 := by rw [hlen]; rfl
    by_cases hnf : ∀ q i as, Byte.frag q i as ∉ lbs
    · obtain ⟨dv, hdv, hv⟩ := ptr_decode (ι := ι) hvl hl8 hr hnf
      exact ⟨_, hfin dv hdv, hv⟩
    · have hf : ∃ q i as, Byte.frag q i as ∈ lbs := by
        apply Classical.byContradiction; intro h; apply hnf; intro q i as hm; exact h ⟨q, i, as, hm⟩
      obtain ⟨p, hp⟩ := hrun rfl hf
      rcases ptr_run_bytes m.fixedOf hvl hl8 hr hp hf with ⟨q, hq, he⟩ | hh | hmx
      · refine ⟨_, ptr_run_decode hq vbs (by omega) hp (by show _ = (8 : Nat); rw [Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; decide), ?_⟩
        rw [he]
        show ValRel _ _ _ (Val.ptr (PPtr.decode (q.frags 0) 0))
        rw [PPtr.decode_frags]
        exact .ptr _ _ hq
      · exfalso
        have : Fixed.loadHidesAddr m.fixedOf (.ptr 0) lbs = false := ptrHides_of_leaf hok.2
        rw [this] at hh; cases hh
      · exfalso
        rw [mixedNull_leafHides m.fixedOf hmx hf] at hok; cases hok.2
  | _ => simp only [LoadLeaves] at hll

theorem psn_fix (r : Byte → Byte) (hr : ∀ v pm, r (.bits v pm) = .bits v pm) (M : List Bool)
    (lbs : List Byte) (a k : Nat) (hp : PsnBytes ((lbs.drop a).take k)) :
    ((resolveMask r M lbs).drop a).take k = (lbs.drop a).take k := by
  rw [rm_drop, rm_take, resolveMask_of_fixed]
  intro b hb; obtain ⟨v, pm, rfl, -⟩ := hp b hb; exact hr v pm

/-- `MemAggLoad.elts_dec` with the decoded bytes `X` (the resolved bytes) and one obligation per
element (`hE`) in place of `DecOk`. -/
theorem elts_decR {ι : PtrMap} (e : dtyp) (te : Ty) (hpt : PsnTy te)
    (hte : toTy? e = some te) (ssz stride : N) (hs : ssz.toNat = te.storeSize)
    (hst : te.storeSize ≤ stride.toNat)
    {whole : List memory_byte} {wl X : List Byte} (hrel : BytesRel ι whole wl)
    (hXp : ∀ a k, PsnBytes ((wl.drop a).take k) → (X.drop a).take k = (wl.drop a).take k)
    {np : N}
    (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true) :
    ∀ (n : Nat) (off : N), off.toNat + n * stride.toNat ≤ whole.length →
      (∀ j < n, ∃ x, memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take ssz
          (whole.drop (off.toNat + j * stride.toNat))) e = raise_ret x ∧
        ValRel ι e x (decode te ((X.drop (off.toNat + j * stride.toNat)).take te.storeSize))) →
      ∃ vs, memory_bytes_to_dvalue.array_elts_to_dvalue_go np stride e ssz n off
          (whole.drop off.toNat) = raise_ret vs ∧ vs.length = n ∧
        ValRelElts ι e vs ((LLVM2Lean.IR.Bytes.chunks stride.toNat n (X.drop off.toNat)).map
          fun c => decode te (c.take te.storeSize))
  | 0, off, _, _ => ⟨[], by rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def]; rfl, rfl, .nil e⟩
  | n + 1, off, hl, hE => by
    have hwl := hrel.length
    rw [Nat.succ_mul] at hl
    obtain ⟨vs, hvs, hvl, hvr⟩ := elts_decR e te hpt hte ssz stride hs hst hrel hXp hnp n (off + stride)
      (by rw [N_add']; omega) (fun j hj => by
        have := hE (j + 1) (by omega)
        rw [N_add', show off.toNat + stride.toNat + j * stride.toNat = off.toNat + (j + 1) * stride.toNat by
          rw [Nat.succ_mul]; omega]
        exact this)
    have hhead : ∃ x, (if (off + ssz).leb np then pure (poison_of_dtyp e)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take ssz (whole.drop off.toNat)) e) =
          raise_ret x ∧ ValRel ι e x (decode te ((X.drop off.toNat).take te.storeSize)) := by
      by_cases hc : (off + ssz).leb np = true
      · simp only [hc, ↓reduceIte]
        rw [Num.N_leb_toNat, N_add'] at hc; simp only [decide_eq_true_eq] at hc
        rw [hXp _ _ (psn_window hrel hnp off.toNat _ (by omega))]
        exact ⟨_, rfl, window_psn hrel hnp hte hpt off.toNat (by omega) (by omega)⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        simpa using hE 0 (by omega)
    obtain ⟨x, hx, hxr⟩ := hhead
    refine ⟨x :: vs, ?_, by simp [hvl], ?_⟩
    · rw [E_succ, hx, lu_drop, List.drop_drop, ← N_add', hvs]; rfl
    · simp only [LLVM2Lean.IR.Bytes.chunks, List.map_cons, List.take_take, List.drop_drop]
      rw [Nat.min_eq_left hst, ← N_add']
      exact .cons hxr hvr

/-- The leaf hypotheses of a load: each leaf `ol` of the list (offset, type) reads bytes that need no
refusal, and a `ptr` leaf holding a fragment reads one Vellvm pointer's eight bytes in order. -/
def LeavesOk (m : Mem) (vbs : List memory_byte) (lbs : List Byte) (L : List (Nat × Ty)) : Prop :=
  ∀ ol ∈ L, Bytes.leafUnspec ol.2 ((lbs.drop ol.1).take ol.2.storeSize) = false ∧
    Fixed.leafHidesAddr m.fixedOf ol.2 ((lbs.drop ol.1).take ol.2.storeSize) = false ∧
    (ol.2 = .ptr 0 → (∃ q i as, Byte.frag q i as ∈ (lbs.drop ol.1).take ol.2.storeSize) →
      ∃ p, ∀ k < 8, vbs[ol.1 + k]? = some (.BYTE_Pointer p (N.ofNat k)))

theorem LeavesOk.window {m : Mem} {vbs : List memory_byte} {lbs : List Byte} {L : List (Nat × Ty)}
    {a S : Nat} (h : LeavesOk m vbs lbs (L.map fun ol => (ol.1 + a, ol.2)))
    (hb : ∀ ol ∈ L, ol.1 + ol.2.storeSize ≤ S) :
    LeavesOk m ((vbs.drop a).take S) ((lbs.drop a).take S) L := by
  intro ol hm
  obtain ⟨h1, h2, h3⟩ := h (ol.1 + a, ol.2) (List.mem_map.mpr ⟨ol, hm, rfl⟩)
  have hw := win_win lbs a S ol.1 ol.2.storeSize (hb ol hm)
  rw [hw, Nat.add_comm a]
  refine ⟨h1, h2, fun hp hf => ?_⟩
  obtain ⟨p, hp'⟩ := h3 hp hf
  refine ⟨p, fun k hk => ?_⟩
  have := hb ol hm
  rw [hp] at this; simp only [Ty.storeSize_ptr] at this
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← hp' k hk]
  congr 1; omega

/-- **`DecOk` over resolved bytes**: related bytes of a load of `t` whose leaves are `LeavesOk`
decode on both sides, LLVM2Lean's through `resolveMask` (`loadBytesBy` at an aggregate). -/
def DecOkR (ι : PtrMap) (m : Mem) (dt : dtyp) (t : Ty) : Prop :=
  ∀ vbs lbs, BytesRel ι vbs lbs → lbs.length = t.storeSize → LeavesOk m vbs lbs (Ty.leaves t 0) →
    ∃ v, memory_bytes_to_dvalue vbs dt = raise_ret v ∧
      ValRel ι dt v (decode t (resolveMask m.resolveByte (Ty.intMask t) lbs))

theorem resolve_bits (m : Mem) (v : BitVec 8) (pm : BitVec 8) : m.resolveByte (.bits v pm) = .bits v pm := rfl


theorem LeavesOk.sub {m : Mem} {vbs : List memory_byte} {lbs : List Byte} {L L' : List (Nat × Ty)}
    (h : LeavesOk m vbs lbs L) (hs : ∀ x ∈ L', x ∈ L) : LeavesOk m vbs lbs L' :=
  fun ol hm => h ol (hs ol hm)

/-- The leaf window of a sub-value at `a` (an element or a field). -/
theorem LeavesOk.at {m : Mem} {vbs : List memory_byte} {lbs : List Byte} {L : List (Nat × Ty)}
    {t : Ty} {a : Nat} (h : LeavesOk m vbs lbs L) (hs : ∀ x ∈ Ty.leaves t a, x ∈ L) :
    LeavesOk m ((vbs.drop a).take t.storeSize) ((lbs.drop a).take t.storeSize) (Ty.leaves t 0) := by
  apply LeavesOk.window (h.sub ?_) (leaves_bound t)
  intro x hx; apply hs; rw [leaves_shift t a]; exact hx

theorem allpsn_relR {ι : PtrMap} {dt : dtyp} {t : Ty} (ht : toTy? dt = some t) (hpt : PsnTy t)
    {vbs : List memory_byte} {lbs : List Byte} (hrel : BytesRel ι vbs lbs)
    (hlen : lbs.length = t.storeSize) (hps : (poison_split vbs).2 = []) (r : Byte → Byte)
    (hr : ∀ v pm, r (.bits v pm) = .bits v pm) (M : List Bool) :
    ValRel ι dt (poison_of_dtyp dt) (decode t (resolveMask r M lbs)) := by
  obtain ⟨h1, h2⟩ := poison_split_spec vbs
  rw [hps] at h1
  have hle : vbs.length ≤ (poison_split vbs).1.toNat := by
    have := congrArg List.length h1; simp at this; omega
  have hwl := hrel.length
  have hP := psn_window hrel h2 0 lbs.length (by omega)
  simp only [List.drop_zero, List.take_length] at hP
  rw [resolveMask_of_fixed _ _ _ (fun b hb => by obtain ⟨v, pm, rfl, -⟩ := hP b hb; exact hr v pm)]
  exact allpsn_rel ht hpt hrel hlen hps

theorem base_okR {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m)
    (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
    (dtb : dtyp_base) (t : Ty) (ht : toTy? (.DTYPE_Base dtb) = some t)
    (hl : layoutOk? (.DTYPE_Base dtb) = true) (hll : LoadLeaves (.DTYPE_Base dtb)) :
    DecOkR ι m (.DTYPE_Base dtb) t := by
  intro vbs lbs hrel hlen hlo
  have hlv : Ty.leaves t 0 = [(0, t)] := by
    cases dtb <;> simp only [LoadLeaves] at hll
    all_goals first
      | (simp only [toTy?, Option.some.injEq] at ht; subst ht; simp [Ty.leaves])
      | skip
    rename_i f
    cases f <;> simp only [LoadLeaves] at hll <;> simp [toTy?, fpTy?] at ht <;> subst ht <;> simp [Ty.leaves]
  obtain ⟨h1, h2, h3⟩ := hlo (0, t) (by rw [hlv]; simp)
  simp only [List.drop_zero, List.take_of_length_le (show lbs.length ≤ t.storeSize by omega)] at h1 h2 h3
  refine base_decR hA hnull dtb t ht hl hll vbs lbs hrel hlen ⟨h1, h2⟩ (fun hp hf => ?_)
  obtain ⟨p, hp'⟩ := h3 hp hf
  refine ⟨p, fun k hk => ?_⟩
  have hl8 : vbs.length = 8 := by rw [hrel.length, hlen, hp]; rfl
  have := hp' k (by omega)
  rw [Nat.zero_add, List.getElem?_eq_getElem hk] at this
  exact Option.some.inj this


theorem arr_okR {ι : PtrMap} {m : Mem} (n : N) (e : dtyp) (te : Ty) (hte : toTy? e = some te)
    (hl : layoutOk? (.DTYPE_Array false n e) = true) (hpt : PsnTy te) (hd : DecOkR ι m e te) :
    DecOkR ι m (.DTYPE_Array false n e) (.arr n.toNat te) := by
  intro vbs lbs hrel hlen hlo
  have ht0 : toTy? (.DTYPE_Array false n e) = some (.arr n.toNat te) := by simp [toTy?, hte]
  have hpt0 : PsnTy (.arr n.toNat te) := hpt
  have hl' := hl
  simp only [layoutOk?, Bool.and_eq_true] at hl'
  obtain ⟨⟨hn, _⟩, hle⟩ := hl'
  have hwl := hrel.length
  have hnn : N.to_nat n = n.toNat := Num.N_to_nat_eq n
  have hsz := nodeOk_sizes e te hte (layoutOk_node e hle)
  have hsa := Ty.storeSize_le_allocSize te
  have hr : ∀ v pm, m.resolveByte (.bits v pm) = .bits v pm := resolve_bits m
  have hlenA : lbs.length = n.toNat * te.allocSize := by rw [hlen]; simp
  rw [memory_bytes_to_dvalue.eq_def]; simp only
  cases hps : (poison_split vbs).snd with
  | nil => exact ⟨_, rfl, allpsn_relR ht0 hpt0 hrel hlen hps _ hr _⟩
  | cons _ _ =>
    simp only [packed_vector_type, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨vs, hvs, hvl, hvr⟩ := elts_decR
      (X := resolveMask m.resolveByte (Ty.intMask (.arr n.toNat te)) lbs) e te hpt hte
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp e) (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp e) hsz.2 (by rw [hsz.1]; exact hsa)
      hrel (fun a k hp => psn_fix _ hr _ _ a k hp) (poison_split_spec vbs).2 n.toNat 0
      (by rw [hsz.1, hwl, hlenA]; simp) (fun j hj => by
        simp only [show N.toNat 0 = 0 from rfl, Nat.zero_add, lu_take, hsz.1, hsz.2]
        have hja : j * te.allocSize + te.storeSize ≤ lbs.length := by
          rw [hlenA]
          have := Nat.mul_le_mul_right te.allocSize (show j + 1 ≤ n.toNat by omega)
          rw [Nat.succ_mul] at this; omega
        have hX : ((resolveMask m.resolveByte (Ty.intMask (.arr n.toNat te)) lbs).drop
            (j * te.allocSize)).take te.storeSize =
            resolveMask m.resolveByte (Ty.intMask te) ((lbs.drop (j * te.allocSize)).take te.storeSize) := by
          rw [rm_drop, rm_take]; congr 1
          simp only [Ty.intMask]
          have hL : (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false).length =
              te.allocSize := by simp [length_intMask]; omega
          have := seg_flat (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false)
            n.toNat j te.storeSize hj (by rw [hL]; exact hsa)
          rw [hL] at this
          rw [this, List.take_append_of_le_length (by rw [length_intMask]; exact Nat.le_refl _),
            List.take_of_length_le (by rw [length_intMask]; exact Nat.le_refl _)]
        obtain ⟨x, hx, hxr⟩ := hd ((vbs.drop (j * te.allocSize)).take te.storeSize)
          ((lbs.drop (j * te.allocSize)).take te.storeSize) ((hrel.drop _).take _) (by simp; omega)
          (LeavesOk.at hlo (fun y hy => by
            simp only [Ty.leaves, List.mem_flatMap, List.mem_range]
            exact ⟨j, hj, by simpa using hy⟩))
        refine ⟨x, hx, ?_⟩
        rw [hX]; exact hxr)
    simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
    rw [hsz.1] at hvr
    refine ⟨_, ?_, ValRel.canonicalize_agg (.arr n e te vs _ (toTy?_sound hte) hvl hvr)⟩
    rw [hnn]
    show (bind (memory_bytes_to_dvalue.array_elts_to_dvalue _ _ e n.toNat 0 vbs) _ : EOU _) = _
    unfold memory_bytes_to_dvalue.array_elts_to_dvalue
    rw [hvs]; rfl


theorem vec_okR {ι : PtrMap} {m : Mem} (n : N) (sz : positive) (hw : sz.toNat % 8 = 0)
    (hl : layoutOk? (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) = true) (hp0 : 0 < sz.toNat)
    (hd : DecOkR ι m (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat)) :
    DecOkR ι m (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) (.vec n.toNat (.int sz.toNat)) := by
  intro vbs lbs hrel hlen hlo
  have hte : toTy? (.DTYPE_Base (.DTYPE_I sz)) = some (.int sz.toNat) := rfl
  have ht0 : toTy? (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) = some (.vec n.toNat (.int sz.toNat)) := rfl
  have hb8 : (Ty.int sz.toNat).bits % 8 = 0 := hw
  have hpt : PsnTy (.int sz.toNat) := hp0
  have hpt0 : PsnTy (.vec n.toNat (.int sz.toNat)) := ⟨hb8, hpt⟩
  have hl' := hl
  simp only [layoutOk?, Bool.and_eq_true] at hl'
  obtain ⟨⟨hn, _⟩, hle⟩ := hl'
  have hwl := hrel.length
  have hnn : N.to_nat n = n.toNat := Num.N_to_nat_eq n
  have hsz := nodeOk_sizes _ _ hte (layoutOk_node _ hle)
  have hr : ∀ v pm, m.resolveByte (.bits v pm) = .bits v pm := resolve_bits m
  have hs8 : (Ty.int sz.toNat).storeSize * 8 = (Ty.int sz.toNat).bits := by
    simp only [Ty.storeSize, LLVM2Lean.IR.Layout.storeSize, Ty.bits] at hb8 ⊢; omega
  have hlenS : lbs.length = n.toNat * (Ty.int sz.toNat).storeSize := by
    rw [hlen, Ty.storeSize_vec]
    have : n.toNat * (Ty.int sz.toNat).bits = n.toNat * (Ty.int sz.toNat).storeSize * 8 := by
      rw [← hs8, Nat.mul_assoc]
    omega
  have hX : resolveMask m.resolveByte (Ty.intMask (.vec n.toNat (.int sz.toNat))) lbs = lbs.map m.resolveByte := by
    show resolveMask _ (List.replicate _ true) _ = _
    exact rm_true _ _ _ (by omega)
  rw [hX]
  rw [memory_bytes_to_dvalue.eq_def]; simp only
  cases hps : (poison_split vbs).snd with
  | nil =>
    have := allpsn_relR ht0 hpt0 hrel hlen hps _ hr (Ty.intMask (.vec n.toNat (.int sz.toNat)))
    rw [hX] at this
    exact ⟨_, rfl, this⟩
  | cons _ _ =>
    simp only [packed_none n _ _ hte hb8]
    obtain ⟨vs, hvs, hvl, hvr⟩ := elts_decR (X := lbs.map m.resolveByte) _ _ hpt hte
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp _) (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp _)
      hsz.2 (by rw [hsz.2]; exact Nat.le_refl _)
      hrel (fun a k hp => by
        have := psn_fix m.resolveByte hr (List.replicate lbs.length true) lbs a k hp
        rwa [rm_true _ _ _ (Nat.le_refl _)] at this) (poison_split_spec vbs).2 n.toNat 0
      (by rw [hsz.2, hwl, hlenS]; simp)
      (fun j hj => by
        simp only [show N.toNat 0 = 0 from rfl, Nat.zero_add, lu_take, hsz.2]
        have hja : j * (Ty.int sz.toNat).storeSize + (Ty.int sz.toNat).storeSize ≤ lbs.length := by
          rw [hlenS]
          have := Nat.mul_le_mul_right (Ty.int sz.toNat).storeSize (show j + 1 ≤ n.toNat by omega)
          rw [Nat.succ_mul] at this; omega
        obtain ⟨x, hx, hxr⟩ := hd ((vbs.drop (j * (Ty.int sz.toNat).storeSize)).take (Ty.int sz.toNat).storeSize)
          ((lbs.drop (j * (Ty.int sz.toNat).storeSize)).take (Ty.int sz.toNat).storeSize)
          ((hrel.drop _).take _) (by simp only [List.length_take, List.length_drop]; omega)
          (LeavesOk.at hlo (fun y hy => by
            simp only [Ty.leaves, hb8, ↓reduceIte, List.mem_map, List.mem_range]
            simp only [Ty.leaves, List.mem_singleton] at hy
            exact ⟨j, hj, by rw [hy, Nat.zero_add]⟩))
        refine ⟨x, hx, ?_⟩
        have hm : Ty.intMask (.int sz.toNat) = List.replicate (Ty.int sz.toNat).storeSize true := rfl
        rw [hm, rm_true _ _ _ (by simp only [List.length_take, List.length_drop]; omega), List.map_take, List.map_drop] at hxr
        exact hxr)
    simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
    rw [hsz.2, chunks_take_self] at hvr
    refine ⟨canonicalize_agg (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))) vs, ?_, ?_⟩
    · rw [hnn]
      simp only [ite_true]
      show (bind (memory_bytes_to_dvalue.array_elts_to_dvalue _ _ _ n.toNat 0 vbs) _ : EOU _) = _
      unfold memory_bytes_to_dvalue.array_elts_to_dvalue
      rw [hvs]; rfl
    · apply ValRel.canonicalize_agg
      simp only [decode, hb8, ↓reduceIte]
      exact .vec n _ _ vs _ (toTy?_sound hte) hvl hvr


/-- `DecOkR` field by field. -/
def DecOkRList (ι : PtrMap) (m : Mem) : List dtyp → List Ty → Prop
  | [], [] => True
  | d :: ds, t :: ts => DecOkR ι m d t ∧ DecOkRList ι m ds ts
  | _, _ => False

/-- The mask of the fields from `off`: the field's window is its own `intMask`. -/
theorem imf_head (p : Bool) (t : Ty) (ts : List Ty) (off : Nat) (rest : List Bool) :
    (((Ty.intMaskFields p (t :: ts) off ++ rest).drop (alignTo off (t.fieldAlign p) - off)).take
      t.storeSize = Ty.intMask t) ∧
    ((Ty.intMaskFields p (t :: ts) off ++ rest).drop (alignTo off (t.fieldAlign p) + t.allocSize - off) =
      Ty.intMaskFields p ts (alignTo off (t.fieldAlign p) + t.allocSize) ++ rest) := by
  have hge := le_alignTo off (t.fieldAlign p)
  have hsa := Ty.storeSize_le_allocSize t
  have hl := length_intMask t
  simp only [Ty.intMaskFields, List.append_assoc]
  constructor
  · rw [List.drop_append_of_le_length (by simp), List.drop_replicate, Nat.sub_self, List.replicate_zero,
      List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · generalize alignTo off (t.fieldAlign p) = o at hge ⊢
    rw [show o + t.allocSize - off = (List.replicate (o - off) false).length +
        ((Ty.intMask t).length + (List.replicate (t.allocSize - t.storeSize) false).length) by simp; omega,
      ← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left, List.drop_left]


open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp dtyp_alignment) in
/-- `MemAggLoad.fields_dec` over resolved bytes: the mask from `off` is the remaining fields' mask
(`hM`), and the remaining fields' leaves are `LeavesOk`. -/
theorem fields_decR {ι : PtrMap} {m : Mem} (p : Bool) (mx : N) {whole : List memory_byte}
    {wl : List Byte} (hrel : BytesRel ι whole wl) (M : List Bool) {np : N}
    (hnp : ∀ i (h : i < whole.length), i < np.toNat → is_all_poison_byte whole[i] = true) :
    ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts → layoutOkList? dts = true →
      PsnTyList ts → DecOkRList ι m dts ts →
      ∀ off : N, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
        (vEnd p dts off).toNat ≤ whole.length →
        ∀ rest, M.drop off.toNat = Ty.intMaskFields p ts off.toNat ++ rest →
        LeavesOk m whole wl (Ty.leavesFields p ts 0 off.toNat) →
        ∃ vs, memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np (if p then none else some mx) off dts
            (whole.drop off.toNat) = raise_ret vs ∧
          ValRelFields ι dts vs (decodeFields p ts ((resolveMask m.resolveByte M wl).drop off.toNat) off.toNat)
  | [], ts, hts, _, _, _, off, _, _, _, _, _ => by
    simp [toTyList?] at hts; subst hts
    exact ⟨[], by rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def]; rfl, .nil⟩
  | d :: dts, ts, hts, hl, hpt, hd, off, hoff, hend, rest, hM, hlo => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [layoutOkList?, Bool.and_eq_true] at hl
    obtain ⟨hpt1, hpt2⟩ := hpt
    obtain ⟨hd1, hd2⟩ := hd
    have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
    have hle := Ty.storeSize_le_allocSize t
    have hr : ∀ v pm, m.resolveByte (.bits v pm) = .bits v pm := resolve_bits m
    have hmk := imf_head p t ts' off.toNat rest
    rw [← hM] at hmk
    simp only [Ty.leavesFields, Nat.zero_add] at hlo
    simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, List.cons.injEq] at hoff
    obtain ⟨h1, h2⟩ := hoff
    have hwl := hrel.length
    obtain ⟨P, hP, hPeq⟩ : ∃ P, (match (if p then none else some mx) with
        | some _ => Vellvm.Semantics.Interfaces.Sizeof.pad_amount (dtyp_alignment d).preferred_alignment off
        | none => 0) = P ∧ off + P = vAlign p d off := by
      cases p
      · exact ⟨_, rfl, rfl⟩
      · refine ⟨0, rfl, Num.N_toNat_inj ?_⟩
        rw [N_add']; simp [vAlign]
    generalize ho : alignTo off.toNat (Ty.fieldAlign p t) = o at h1 h2 hmk hlo
    have hoN : (vAlign p d off).toNat = o := h1.symm
    have hge : off.toNat ≤ o := ho ▸ le_alignTo _ _
    have hend' : o + t.allocSize ≤ whole.length := by
      have := vEnd_ge p dts (vAlign p d off + alloc_size_dtyp d)
      simp only [vEnd] at hend; rw [N_add', hoN, hsz.1] at this; omega
    have h2' : Ty.fieldOffsetsFrom p ts' (vAlign p d off + alloc_size_dtyp d).toNat =
        (vOffs p dts (vAlign p d off + alloc_size_dtyp d)).map N.toNat := by
      rw [← h2, N_add', hoN, hsz.1]
    have hN2 : (vAlign p d off + alloc_size_dtyp d).toNat = o + t.allocSize := by rw [N_add', hoN, hsz.1]
    obtain ⟨vs, hvs, hvr⟩ := fields_decR p mx hrel M hnp dts ts' hts' hl.2 hpt2 hd2
      (vAlign p d off + alloc_size_dtyp d) h2' (by simpa [vEnd] using hend) rest
      (by rw [hN2, ← hmk.2, List.drop_drop, Nat.add_sub_cancel' (by omega)])
      (hlo.sub (fun x hx => List.mem_append_right _ (by rw [hN2] at hx; exact hx)))
    have hdropP : Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat) = whole.drop o := by
      rw [lu_drop, List.drop_drop]; congr 1; rw [← hoN, ← hPeq, N_add']
    have hXo : ((resolveMask m.resolveByte M wl).drop o).take t.storeSize =
        resolveMask m.resolveByte (Ty.intMask t) ((wl.drop o).take t.storeSize) := by
      rw [rm_drop, rm_take, ← hmk.1, List.drop_drop, Nat.add_sub_cancel' hge]
    have hhead : ∃ x, (if N.leb ((off + P) + store_size_dtyp d) np then pure (poison_of_dtyp d)
          else memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take (store_size_dtyp d)
            (Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat))) d) = raise_ret x ∧
          ValRel ι d x (decode t (((resolveMask m.resolveByte M wl).drop o).take t.storeSize)) := by
      by_cases hc : N.leb ((off + P) + store_size_dtyp d) np = true
      · simp only [hc, ↓reduceIte]
        rw [Num.N_leb_toNat, N_add', hPeq, hoN, hsz.2] at hc; simp only [decide_eq_true_eq] at hc
        rw [psn_fix _ hr _ _ _ _ (psn_window hrel hnp o _ hc)]
        exact ⟨_, rfl, window_psn hrel hnp ht hpt1 o hc (by omega)⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hdropP, lu_take, hsz.2, hXo]
        exact hd1 _ _ ((hrel.drop _).take _) (by simp; omega)
          (LeavesOk.at hlo (fun x hx => List.mem_append_left _ hx))
    obtain ⟨x, hx, hxr⟩ := hhead
    refine ⟨x :: vs, ?_, ?_⟩
    · rw [L_cons np _ off d dts _ P hP, hx]
      show (bind (raise_ret x) _ : EOU _) = _
      simp only [bind]
      rw [lu_drop, hdropP, List.drop_drop, hPeq]
      have : (vAlign p d off + alloc_size_dtyp d).toNat = o + (alloc_size_dtyp d).toNat := by rw [N_add', hoN]
      rw [← this, hvs]; rfl
    · simp only [decodeFields]
      rw [ho, List.drop_drop, Nat.add_sub_cancel' hge, List.drop_drop]
      rw [hN2] at hvr
      exact .cons hxr hvr


open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp dtyp_alignment) in
theorem struct_okR {ι : PtrMap} {m : Mem} (p : Bool) (dts : List dtyp) (ts : List Ty)
    (hts : toTyList? dts = some ts) (hl : layoutOk? (.DTYPE_Struct p dts) = true) (hpt : PsnTyList ts)
    (hd : DecOkRList ι m dts ts) : DecOkR ι m (.DTYPE_Struct p dts) (.struct p ts) := by
  intro vbs lbs hrel hlen hlo
  have ht0 : toTy? (.DTYPE_Struct p dts) = some (.struct p ts) := by simp [toTy?, hts]
  have hpt0 : PsnTy (.struct p ts) := hpt
  have hl' := hl
  simp only [layoutOk?, Bool.and_eq_true] at hl'
  obtain ⟨⟨hn, hfo⟩, hlls⟩ := hl'
  have hr : ∀ v pm, m.resolveByte (.bits v pm) = .bits v pm := resolve_bits m
  rw [memory_bytes_to_dvalue.eq_def]; simp only
  cases hps : (poison_split vbs).snd with
  | nil => exact ⟨_, rfl, allpsn_relR ht0 hpt0 hrel hlen hps _ hr _⟩
  | cons _ _ =>
    simp only
    have hsz := nodeOk_sizes _ _ ht0 hn
    have hend : (vEnd p dts 0).toNat ≤ vbs.length := by
      rw [hrel.length, hlen, ← hsz.2, store_size_struct]
      split
      · exact Nat.le_refl _
      · rw [pad_to_toNat]; exact le_alignTo _ _
    obtain ⟨vs, hvs, hvr⟩ := fields_decR p _ hrel (Ty.intMask (.struct p ts)) (poison_split_spec vbs).2
      dts ts hts hlls hpt hd 0 (fieldOffsets_vOffs p dts ts hts hfo) hend _ rfl
      (by simpa [Ty.leaves] using hlo)
    simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at hvs hvr
    refine ⟨_, ?_, ValRel.canonicalize_agg (.struct p dts vs _ hvr)⟩
    rw [hvs]; rfl


open Equiv.Sim.InstrF6Load (ByteRel.restrict) in
open Vellvm.Utils.ListUtil in
open Vellvm.Semantics.LLVMEvents (Load) in
open LLVM2Lean.IR in
/-- **A `load` whose decode is `DecOkR`** (`InstrF6Load.load_scalar_frag` at an aggregate): when
LLVM2Lean does not refuse, the bytes read have `LeavesOk` (the refusal's leaf clauses, and one
pointer under each `ptr` leaf, `hptr`), so the loads agree strictly on `ι'`. -/
theorem load_decR (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m) {ι' : PtrMap}
    (hle : PtrLe ι' μ.ι) (dt : dtyp) (t : Ty) (hdec : DecOkR ι' m dt t)
    (hlb : ∀ bs, m.loadBytes t bs = resolveMask m.resolveByte (Ty.intMask t) bs)
    (hst : t.storable = true) (hss : StoreSizeAgree dt t) (hpos : 0 < t.storeSize)
    (htp : ∀ as, t ≠ .ptr as)
    (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) false)
    (hnopad : ∀ i < t.storeSize, μ.pad b ((blockPtr b addr base).off.toNat + i) = false)
    (hsub : ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ι'.blockOf aid' = some (q.blk, base'))
    (hptr : ∀ ol ∈ Ty.leaves t 0, ol.2 = .ptr 0 → ∀ vbs : List memory_byte, vbs.length = t.storeSize →
      (∀ i (h : i < vbs.length), read_byte_raw_mem (memV s) (Z.ofInt (addr.toInt + i)) = some (vbs[i], some aid)) →
      ∃ p, ∀ k < 8, vbs[ol.1 + k]? = some (.BYTE_Pointer p (N.ofNat k)))
    (href : Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none) :
    MemResultRel.Strict (fun (s', v) (w, m') => s' = s ∧ m' = m ∧ ValRel μ.ι dt v w)
      (runMemE (handle_memoryM (Load dt (vptr (addr, some [aid])))) s)
      ((Mem.loadU m t (.val (blockPtr b addr base)) al).map (·, m)) := by
  rw [load_run, loadU_val _ _ _ _ hst]
  have hn : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt = N.ofNat t.storeSize := by
    rw [← hss, Equiv.Bridge.Num.N_ofNat_toNat]
  rw [hn]
  have hr := read_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al hpos hacc hnopad
  revert hr
  generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat t.storeSize)) s = r
  rcases hc : m.check (blockPtr b addr base) t.storeSize al .read with e | k
  · intro hr
    cases hr with
    | ub s why => exact .ub s why
    | oom s => exact .oom s
  · intro hr
    cases hr with
    | val a _ h =>
    obtain ⟨s', vbs⟩ := a
    obtain ⟨rfl, -, hlv, hll, hrel, hraw⟩ := h
    have hbo := bytesOf_of_check' hc hacc.notDead
    have hblk : (blockPtr b addr base).blk = b := rfl
    rw [hblk] at hbo
    rw [hbo] at hll hrel
    generalize hL : m.readBytes b (blockPtr b addr base).off.toNat t.storeSize = lbs at hll hrel href
    have hrel' : BytesRel ι' vbs lbs := by
      refine BytesRel.of_get (by omega) fun i h1 h2 => ByteRel.restrict (hrel i h1 h2) ?_
      intro q j as he
      have hi : i < t.storeSize := by omega
      subst hL
      simp only [Mem.readBytes, List.getElem_map, List.getElem_range] at he
      exact hsub i hi q j as he
    have hlo : LeavesOk m vbs lbs (Ty.leaves t 0) := by
      intro ol hm
      obtain ⟨h1, h2⟩ := leaf_ok_of_refusal_none htp href ol hm
      exact ⟨h1, h2, fun hp _ => hptr ol hm hp vbs (by omega) hraw⟩
    obtain ⟨v, hv, hvr⟩ := hdec vbs lbs hrel' hll hlo
    dsimp only [Except.bind]
    rw [hbo, hL, href, hlb]
    show MemResultRel.Strict _ ((fun v => (s', v)) <$> memory_bytes_to_dvalue vbs _) _
    rw [hv]
    exact .val _ _ ⟨rfl, rfl, hvr.mono hle⟩


end Equiv.Sim.InstrF6LoadAgg

import Equiv.Sim.LoadWildPairF6WDec

/-!
# the pairing clause of a decoded load, every F6 memory type

`wildDec6`: `LoadWildPairF6WDec.WildDec` at every F6 memory type (`memTyD6`), by recursion on the
type. The base types are `wildDec_base`; arrays, vectors and structures recurse through the
element/field byte slices, as `InstrF6LoadAgg.load_decR` (`elts_decR`, `fields_decR`) does for `ValRel`.

* poison: Vellvm's `poison_split` branch returns `DVALUE_Poison dt`, which pairs with anything
  (`wp_poison6`, using `ne6`: an F6 memory type is never empty);
* vector: at F6 only integer vectors, whose LLVM2Lean lanes are integers (`wp_vec`);
* array: `elts_wild`, element by element, on the windows `j * allocSize`, `storeSize` of both byte
  lists (the mask window is `InstrF6LoadAgg.seg_flat`/`rm_drop`/`rm_take`; the leaf runs are
  `LeafRuns.at`);
* structure: `fields_wild`, field by field, at Vellvm's field offsets (`fieldOffsets_vOffs`).
-/

open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Equiv.Whole.WildPairsF6 (WildPair WildPairV)
set_option autoImplicit false

namespace Equiv.Sim.LoadWildPairF6W
open LLVM2Lean.IR
open Equiv.Bridge Equiv.Ops
open Equiv.Sim.InstrF6Mem (memTyD6 memTyD6L)
open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp dtyp_alignment)

theorem bind_ret_inv {X Y : Type} {c : EOU X} {k : X → EOU Y} {y : Y}
    (h : (c >>= k) = raise_ret y) : ∃ x, c = raise_ret x ∧ k x = raise_ret y := by
  cases c with
  | raise_ret x => exact ⟨x, rfl, h⟩
  | _ => cases h

theorem map_ret_inv {X Y : Type} {c : EOU X} {f : X → Y} {y : Y}
    (h : (f <$> c) = raise_ret y) : ∃ x, c = raise_ret x ∧ y = f x := by
  cases c with
  | raise_ret x => exact ⟨x, rfl, (EOU.raise_ret.inj h).symm⟩
  | _ => cases h

theorem pure_inv {X : Type} {a b : X} (h : (pure a : EOU X) = raise_ret b) : a = b :=
  EOU.raise_ret.inj h

theorem wp_psn (w : Val) : WildPairV (.DVALUE_Base .DVALUE_Poison) w := by
  cases w <;> trivial

mutual
theorem ne6 : ∀ dt : dtyp, memTyD6 dt = true → dtyp_is_empty dt = false
  | .DTYPE_Base _, _ => by rw [dtyp_is_empty.eq_1]
  | .DTYPE_Array v n e, h => by
    rw [dtyp_is_empty.eq_3]
    cases v
    · simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [ne6 e h.2, Bool.or_false, Equiv.Bridge.Num.N_eqb_toNat]
      simpa using h.1
    · cases e with
      | DTYPE_Base b =>
        cases b <;> simp only [memTyD6, Bool.false_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        rw [dtyp_is_empty.eq_1, Bool.or_false, Equiv.Bridge.Num.N_eqb_toNat]
        simpa using h.1
      | _ => simp [memTyD6] at h
  | .DTYPE_Struct p dts, h => by
    rw [dtyp_is_empty.eq_2]
    cases p
    · simp only [memTyD6, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ne6L dts h.2 h.1
    · simp [memTyD6] at h
theorem ne6L : ∀ dts : List dtyp, memTyD6L dts = true → dts.isEmpty = false → dts.all dtyp_is_empty = false
  | [], _, h => by simp at h
  | d :: _, h, _ => by
    simp only [memTyD6L, Bool.and_eq_true] at h
    simp [ne6 d h.1]
end

theorem wp_poison6 {dt : dtyp} (h : memTyD6 dt = true) (w : Val) : WildPairV (poison_of_dtyp dt) w := by
  unfold poison_of_dtyp; rw [ne6 dt h]; exact wp_psn w

theorem wp_canon_struct (p : Bool) (dts : List dtyp) (vs : List dvalue) (ws : List Val)
    (h : WildPairV.WildPairL vs ws) : WildPairV (canonicalize_agg (.DTYPE_Struct p dts) vs) (.agg ws) := by
  unfold canonicalize_agg; split
  · exact wp_psn _
  · exact h

theorem wp_canon_arr (n : N) (e : dtyp) (vs : List dvalue) (ws : List Val)
    (h : WildPairV.WildPairL vs ws) : WildPairV (canonicalize_agg (.DTYPE_Array false n e) vs) (.agg ws) := by
  unfold canonicalize_agg; split
  · exact wp_psn _
  · exact h

theorem wpl_ints : ∀ (vs : List dvalue) (ws : List Val), (∀ w ∈ ws, ∃ k x, w = Val.int k x) →
    WildPairV.WildPairL vs ws
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => trivial
  | v :: vs, w :: ws, h => by
    obtain ⟨k, x, rfl⟩ := h w (by simp)
    exact ⟨wildPairV_int v k x, wpl_ints vs ws (fun w hw => h w (by simp [hw]))⟩

theorem wp_vec (v : dvalue) (ws : List Val) (h : ∀ w ∈ ws, ∃ k x, w = Val.int k x) :
    WildPairV v (.vec ws) := by
  cases v with
  | DVALUE_Array b vs =>
    cases b with
    | false => trivial
    | true => exact wpl_ints vs ws h
  | DVALUE_Base x => cases x <;> trivial
  | _ => trivial


/-- `LeafRuns` on a window `[a, a + S)` of both byte lists. -/
theorem LeafRuns.window {vbs : List memory_byte} {lbs : List Byte} {L : List (Nat × Ty)}
    {a S : Nat} (h : LeafRuns vbs lbs (L.map fun ol => (ol.1 + a, ol.2)))
    (hb : ∀ ol ∈ L, ol.1 + ol.2.storeSize ≤ S) :
    LeafRuns ((vbs.drop a).take S) ((lbs.drop a).take S) L := by
  intro ol hm as has
  obtain ⟨h0, pp, hrun, hw⟩ := h (ol.1 + a, ol.2) (List.mem_map.mpr ⟨ol, hm, rfl⟩) as has
  have hb' := hb ol hm
  rw [has, Ty.storeSize_ptr] at hb'
  refine ⟨h0, pp, fun k hk => ?_, ?_⟩
  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← hrun k hk]
    congr 1; omega
  · have hw' := Equiv.Sim.InstrF6LoadAgg.win_win lbs a S ol.1 8 hb'
    rw [hw', Nat.add_comm a]
    exact hw

/-- The `LeafRuns` window of a sub-value at `a` (an element or a field). -/
theorem LeafRuns.at {vbs : List memory_byte} {lbs : List Byte} {L : List (Nat × Ty)}
    {t : Ty} {a : Nat} (h : LeafRuns vbs lbs L) (hs : ∀ x ∈ Ty.leaves t a, x ∈ L) :
    LeafRuns ((vbs.drop a).take t.storeSize) ((lbs.drop a).take t.storeSize) (Ty.leaves t 0) := by
  apply LeafRuns.window (h.sub ?_) (Equiv.Sim.InstrF6LoadAgg.leaves_bound t)
  intro x hx; apply hs; rw [Equiv.Sim.InstrF6LoadAgg.leaves_shift t a]; exact hx

/-- An F6 memory type's layout facts: `layoutOk?` and the two size agreements. -/
theorem lay6 {dt : dtyp} {t : Ty} (ht : toTy? dt = some t) (hd : memTyD6 dt = true) :
    layoutOk? dt = true ∧ (alloc_size_dtyp dt).toNat = t.allocSize ∧
      (store_size_dtyp dt).toNat = t.storeSize := by
  obtain ⟨t', hg⟩ := Equiv.Sim.InstrF6Mem.good6 dt hd
  have e : t' = t := Option.some.inj (hg.1.symm.trans ht)
  subst e
  exact ⟨hg.2.2.1, nodeOk_sizes dt t' ht (layoutOk_node dt hg.2.2.1)⟩

/-- **Array elements keep the pairing clause**: Vellvm's elements, read `stride` apart from `off`,
against LLVM2Lean's chunks of `X`, given the clause at each element (`hE`). A poison element
(below the first non-poison byte `np`) is `poison_of_dtyp e`, which pairs with anything at a
non-empty `e`. -/
theorem elts_wild (e : dtyp) (te : Ty) (he : memTyD6 e = true) (ssz stride : N) (hst : te.storeSize ≤ stride.toNat)
    {whole : List memory_byte} {X : List Byte} {np : N} :
    ∀ (n : Nat) (off : N) (vs : List dvalue),
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np stride e ssz n off (whole.drop off.toNat) =
        raise_ret vs →
      (∀ j < n, ∀ x, memory_bytes_to_dvalue (Vellvm.Utils.ListUtil.take ssz
          (whole.drop (off.toNat + j * stride.toNat))) e = raise_ret x →
        WildPairV x (decode te ((X.drop (off.toNat + j * stride.toNat)).take te.storeSize))) →
      WildPairV.WildPairL vs ((Bytes.chunks stride.toNat n (X.drop off.toNat)).map
        fun c => decode te (c.take te.storeSize))
  | 0, _, vs, _, _ => by
    simp only [Bytes.chunks, List.map_nil]
    cases vs <;> trivial
  | n + 1, off, vs, hvs, hE => by
    rw [E_succ] at hvs
    obtain ⟨x, hx, hk⟩ := bind_ret_inv hvs
    obtain ⟨vs', hvs', hk'⟩ := bind_ret_inv hk
    cases pure_inv hk'
    have hdrop : Vellvm.Utils.ListUtil.drop stride (whole.drop off.toNat) =
        whole.drop (off + stride).toNat := by
      rw [lu_drop, List.drop_drop, N_add']
    rw [hdrop] at hvs'
    have ih := elts_wild e te he ssz stride hst n (off + stride) vs' hvs' (fun j hj x hx => by
      have := hE (j + 1) (by omega) x (by
        rw [show off.toNat + (j + 1) * stride.toNat = (off + stride).toNat + j * stride.toNat by
          rw [N_add', Nat.succ_mul]; omega]
        exact hx)
      rw [show off.toNat + (j + 1) * stride.toNat = (off + stride).toNat + j * stride.toNat by
          rw [N_add', Nat.succ_mul]; omega] at this
      exact this)
    simp only [Bytes.chunks, List.map_cons]
    refine ⟨?_, ?_⟩
    · by_cases hc : (off + ssz).leb np = true
      · simp only [hc, ↓reduceIte] at hx
        cases pure_inv hx
        exact wp_poison6 he _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
        have := hE 0 (by omega) x (by simpa using hx)
        simp only [Nat.zero_mul, Nat.add_zero] at this
        rw [List.take_take, Nat.min_eq_left hst]
        exact this
    · rw [List.drop_drop, ← N_add']
      exact ih

/-- `WildDec` field by field. -/
def WildDecList (r : Byte → Byte) : List dtyp → List Ty → Prop
  | [], [] => True
  | d :: ds, t :: ts => WildDec r d t ∧ WildDecList r ds ts
  | _, _ => False

/-- **Struct fields keep the pairing clause** (`InstrF6LoadAgg.fields_decR` for `WildPairV`): the
fields from `off`, Vellvm's read by `list_memory_bytes_to_dvalue`, LLVM2Lean's by `decodeFields`
through the mask `M` (whose part from `off` is the remaining fields' mask, `hM`). A poison field is
`poison_of_dtyp d`, which pairs with anything at a non-empty `d`. -/
theorem fields_wild (r : Byte → Byte) (p : Bool) (mx : N) {whole : List memory_byte}
    {wl : List Byte} (hlen : wl.length = whole.length) (M : List Bool) {np : N} :
    ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts → layoutOkList? dts = true →
      memTyD6L dts = true → WildDecList r dts ts →
      ∀ off : N, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
        (vEnd p dts off).toNat ≤ whole.length →
        ∀ rest, M.drop off.toNat = Ty.intMaskFields p ts off.toNat ++ rest →
        LeafRuns whole wl (Ty.leavesFields p ts 0 off.toNat) →
        ∀ vs, memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np (if p then none else some mx) off dts
            (whole.drop off.toNat) = raise_ret vs →
          WildPairV.WildPairL vs (decodeFields p ts ((resolveMask r M wl).drop off.toNat) off.toNat)
  | [], ts, hts, _, _, _, off, _, _, _, _, _, vs, hvs => by
    simp [toTyList?] at hts; subst hts
    simp only [decodeFields]; cases vs <;> trivial
  | d :: dts, ts, hts, hl, h6, hd, off, hoff, hend, rest, hM, hlo, vs, hvs => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [layoutOkList?, Bool.and_eq_true] at hl
    simp only [memTyD6L, Bool.and_eq_true] at h6
    obtain ⟨hd1, hd2⟩ := hd
    have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
    have hle := Ty.storeSize_le_allocSize t
    have hmk := Equiv.Sim.InstrF6LoadAgg.imf_head p t ts' off.toNat rest
    rw [← hM] at hmk
    simp only [Ty.leavesFields, Nat.zero_add] at hlo
    simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, List.cons.injEq] at hoff
    obtain ⟨h1, h2⟩ := hoff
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
    have hdropP : Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat) = whole.drop o := by
      rw [lu_drop, List.drop_drop]; congr 1; rw [← hoN, ← hPeq, N_add']
    have hXo : ((resolveMask r M wl).drop o).take t.storeSize =
        resolveMask r (Ty.intMask t) ((wl.drop o).take t.storeSize) := by
      rw [Equiv.Sim.InstrF6LoadAgg.rm_drop, Equiv.Sim.InstrF6LoadAgg.rm_take, ← hmk.1, List.drop_drop,
        Nat.add_sub_cancel' hge]
    rw [L_cons np _ off d dts _ P hP] at hvs
    obtain ⟨x, hx, hk⟩ := bind_ret_inv hvs
    obtain ⟨vs', hvs', hk'⟩ := bind_ret_inv hk
    cases pure_inv hk'
    have hrd : Vellvm.Utils.ListUtil.drop (alloc_size_dtyp d) (Vellvm.Utils.ListUtil.drop P (whole.drop off.toNat)) =
        whole.drop (vAlign p d off + alloc_size_dtyp d).toNat := by
      rw [lu_drop, hdropP, List.drop_drop, hN2, hsz.1]
    rw [hrd, hPeq] at hvs'
    have ih := fields_wild r p mx hlen M dts ts' hts' hl.2 h6.2 hd2
      (vAlign p d off + alloc_size_dtyp d) h2' (by simpa [vEnd] using hend) rest
      (by rw [hN2, ← hmk.2, List.drop_drop, Nat.add_sub_cancel' (by omega)])
      (hlo.sub (fun x hx => List.mem_append_right _ (by rw [hN2] at hx; exact hx))) vs' hvs'
    simp only [decodeFields]
    rw [ho, List.drop_drop, Nat.add_sub_cancel' hge, List.drop_drop]
    rw [hN2] at ih
    refine ⟨?_, ?_⟩
    · by_cases hc : N.leb ((off + P) + store_size_dtyp d) np = true
      · simp only [hc, ↓reduceIte] at hx
        cases pure_inv hx
        exact wp_poison6 h6.1 _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
        rw [hdropP, lu_take, hsz.2] at hx
        rw [hXo]
        exact hd1 _ _ x (by simp; omega) (by simp; omega)
          (LeafRuns.at hlo (fun x hx => List.mem_append_left _ hx)) hx
    · first | exact ih | (rw [show t.allocSize + o = o + t.allocSize by omega]; exact ih)

mutual
/-- **Decoding keeps the pairing clause at every F6 memory type** (`memTyD6`), by recursion on the
type: `wildDec_base` at the base types; at an array, `elts_wild` over the elements with this lemma at
the element type; at a structure, `fields_wild` over the fields with `wildDec6L`; at a vector (of
integers only, at F6) LLVM2Lean's lanes are integers, which pair with anything. -/
theorem wildDec6 (r : Byte → Byte) : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t →
    Equiv.Sim.InstrF6Mem.memTyD6 dt = true → WildDec r dt t
  | .DTYPE_Base dtb, t, ht, hd => wildDec_base r dtb t ht hd
  | .DTYPE_Array true n e, t, ht, h => by
    cases e with
    | DTYPE_Base b =>
      cases b <;> simp only [memTyD6, Bool.false_eq_true] at h
      rename_i sz
      simp only [toTy?, Option.map_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨te, rfl, rfl⟩ := ht
      simp only [Bool.and_eq_true] at h
      have := Equiv.Ops.LayoutMemTy.bw_cases h.2
      have hb8 : (Ty.int sz.toNat).bits % 8 = 0 := by simp only [Ty.bits_int]; omega
      intro vbs lbs v' _ _ _ _
      simp only [decode, hb8, ↓reduceIte]
      apply wp_vec
      intro w hw
      simp only [List.mem_map] at hw
      obtain ⟨c, -, rfl⟩ := hw
      exact ⟨_, _, rfl⟩
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false n e, t, ht, h => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨te, hte, rfl⟩ := ht
    have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
    have hIH := wildDec6 r e te hte he
    have hsz := (lay6 hte he).2
    have hsa := Ty.storeSize_le_allocSize te
    intro vbs lbs v' hvl hll hlo hv
    have hlenA : lbs.length = n.toNat * te.allocSize := by rw [hll]; simp
    rw [memory_bytes_to_dvalue.eq_def] at hv; simp only at hv
    cases hps : (poison_split vbs).snd with
    | nil =>
      rw [hps] at hv; simp only at hv
      cases pure_inv hv; exact wp_poison6 h _
    | cons _ _ =>
      rw [hps] at hv
      simp only [packed_vector_type, Bool.false_eq_true, ↓reduceIte] at hv
      obtain ⟨vs, hvs, hk⟩ := bind_ret_inv hv
      cases pure_inv hk
      rw [Equiv.Bridge.Num.N_to_nat_eq] at hvs
      unfold memory_bytes_to_dvalue.array_elts_to_dvalue at hvs
      simp only [decode]
      apply wp_canon_arr
      have := elts_wild e te he (store_size_dtyp e) (alloc_size_dtyp e) (by rw [hsz.1]; exact hsa)
        (X := resolveMask r (Ty.intMask (.arr n.toNat te)) lbs) n.toNat 0 vs
        (by simpa using hvs) (fun j hj x hx => by
          simp only [show N.toNat 0 = 0 from rfl, Nat.zero_add, lu_take, hsz.1, hsz.2] at hx ⊢
          have hja : j * te.allocSize + te.storeSize ≤ lbs.length := by
            rw [hlenA]
            have := Nat.mul_le_mul_right te.allocSize (show j + 1 ≤ n.toNat by omega)
            rw [Nat.succ_mul] at this; omega
          have hX : ((resolveMask r (Ty.intMask (.arr n.toNat te)) lbs).drop
              (j * te.allocSize)).take te.storeSize =
              resolveMask r (Ty.intMask te) ((lbs.drop (j * te.allocSize)).take te.storeSize) := by
            rw [Equiv.Sim.InstrF6LoadAgg.rm_drop, Equiv.Sim.InstrF6LoadAgg.rm_take]; congr 1
            simp only [Ty.intMask]
            have hL : (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false).length =
                te.allocSize := by simp [length_intMask]; omega
            have := Equiv.Sim.InstrF6LoadAgg.seg_flat
              (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false)
              n.toNat j te.storeSize hj (by rw [hL]; exact hsa)
            rw [hL] at this
            rw [this, List.take_append_of_le_length (by rw [length_intMask]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [length_intMask]; exact Nat.le_refl _)]
          rw [hX]
          exact hIH _ _ x (by simp; omega) (by simp; omega)
            (LeafRuns.at hlo (fun y hy => by
              simp only [Ty.leaves, List.mem_flatMap, List.mem_range]
              exact ⟨j, hj, by simpa using hy⟩)) hx)
      simpa [hsz.1] using this
  | .DTYPE_Struct p dts, t, ht, h => by
    cases p
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      have hs : memTyD6L dts = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      have hIH := wildDec6L r dts ts hts hs
      have ht0 : toTy? (.DTYPE_Struct false dts) = some (.struct false ts) := by simp [toTy?, hts]
      obtain ⟨hl, hsz⟩ := lay6 ht0 h
      have hl' := hl
      simp only [layoutOk?, Bool.and_eq_true] at hl'
      obtain ⟨⟨hn, hfo⟩, hlls⟩ := hl'
      intro vbs lbs v' hvl hll hlo hv
      rw [memory_bytes_to_dvalue.eq_def] at hv; simp only at hv
      cases hps : (poison_split vbs).snd with
      | nil =>
        rw [hps] at hv; simp only at hv
        cases pure_inv hv; exact wp_poison6 h _
      | cons _ _ =>
        rw [hps] at hv; simp only at hv
        obtain ⟨vs, hvs, rfl⟩ := map_ret_inv hv
        have hend : (vEnd false dts 0).toNat ≤ vbs.length := by
          rw [hvl, ← hsz.2, store_size_struct]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [pad_to_toNat]; exact le_alignTo _ _
        have := fields_wild r false _ (hll.trans hvl.symm) (Ty.intMask (.struct false ts))
          dts ts hts hlls hs hIH 0 (fieldOffsets_vOffs false dts ts hts hfo) hend _ rfl
          (by simpa [Ty.leaves] using hlo) vs (by simpa using hvs)
        simp only [show N.toNat 0 = 0 from rfl, List.drop_zero] at this
        simp only [decode]
        exact wp_canon_struct _ _ _ _ this
    · simp [memTyD6] at h
/-- `wildDec6` field by field. -/
theorem wildDec6L (r : Byte → Byte) : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    memTyD6L dts = true → WildDecList r dts ts
  | [], ts, hts, _ => by simp [toTyList?] at hts; subst hts; trivial
  | d :: ds, ts, hts, h => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [memTyD6L, Bool.and_eq_true] at h
    exact ⟨wildDec6 r d t ht h.1, wildDec6L r ds ts' hts' h.2⟩
end

end Equiv.Sim.LoadWildPairF6W

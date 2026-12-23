import Equiv.Ops.PtrBytesFragStepW
import Equiv.Whole.RelF3
import Equiv.Whole.WildPairsF6

/-!
# `SerFragFacingW`: a store of a paired value writes what `PtrBytesFrag … true` asks

The `wild := true` twin of `SerFragFacing`. For `ValRel ι dt v w` in
`store_agree`'s scope (`LayoutAgree dt t`, `ByteVecs t`, `t.storable`) and a value whose pointer
leaves are paired (`WildPairsF6.WildPairV v w`: a wildcard
Vellvm leaf `(a, none)` faces `.noprov`, a leaf with a provenance does not), every Vellvm pointer byte of `dvalue_to_memory_bytes dt v none`
faces what `PtrBytesFrag … true` asks of `encode t w` (`FragFacingW`): a fragment for a provenance,
the data byte `.bits (addrByte a j) 0` for the wildcard (`serFragFacingW`). It is the `hfr` of
`PtrBytesFrag.storeW`.

The proof is `SerFragFacing`'s, i.e. `MemAgg.ser_ok`'s mutual induction re-run with `BytesRelFW`
(`BytesRel ∧ FragFacingW`), with `WildPairV` in place of `valNoprov w = false`:

* a scalar leaf (`fragFacingW_base`): a paired pointer is `PtrRel.alloc`/`nullBlock` (`.val`, eight
  fragments, `Ptr.frags`) or `PtrRel.noprovWild` (`.noprov a`, whose encoding `Bytes.ofRaw 8 a 0`
  is `addrByte a j` at `j`); every other scalar writes no Vellvm pointer byte;
* padding and poison at an aggregate type: Vellvm writes `poison_memory_byte`;
* concatenation: `FragFacingW.append`.

`WildPairV` is needed: `PtrRel.nullBlockWild` relates `(a, none)` to `.val ⟨0, a, []⟩` (fragments
where `true` asks for data bytes) and `PtrRel.noprovNil` relates `(a, some [])` to `.noprov`
(data bytes where `true` asks for fragments). At `wild := false` the `LocalsLive` texts exclude
both; at `true` the pairing is `EnvRel6 true` conjunct `WildPairs6`, read at the stored
operand (`StoreW6Proof.opd_val6W`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open LLVM2Lean.IR (Ty Val Byte encode encodeFields alignTo)
open Equiv.Bridge
open Vellvm.Semantics.Interfaces.Sizeof (pad_to_align alloc_size_dtyp store_size_dtyp dtyp_alignment)

namespace Equiv.Ops.SerFragFacingW
open Equiv.Ops (FragFacingW BytesRel vAlign vOffs vEnd acc_poison base_acc ByteVecs ByteVecsList)

open Equiv.Whole.WildPairsF6 (WildPair WildPairV)

/-! ## `FragFacingW` on concatenations and poison -/

theorem FragFacingW.nil : FragFacingW [] [] := fun _ h1 _ => absurd h1 (Nat.not_lt_zero _)

theorem FragFacingW.append {a c : List memory_byte} {b d : List Byte} (h1 : FragFacingW a b)
    (h2 : FragFacingW c d) (hl : a.length = b.length) : FragFacingW (a ++ c) (b ++ d) := by
  intro i i1 i2 p j he
  by_cases hi : i < a.length
  · rw [List.getElem_append_left hi] at he
    rw [List.getElem_append_left (hl ▸ hi)]
    exact h1 i hi (hl ▸ hi) p j he
  · simp only [List.length_append] at i1 i2
    rw [List.getElem_append_right (by omega)] at he
    rw [List.getElem_append_right (by omega)]
    obtain ⟨hf1, hf2⟩ := h2 (i - a.length) (by omega) (by omega) p j he
    have hil : i - a.length = i - b.length := by omega
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨q, j', as, hq⟩ := hf1 hn
      exact ⟨q, j', as, by rw [← hq]; simp only [hil]⟩
    · rw [← hf2 hn]; simp only [hil]

theorem FragFacingW.poisons (n : Nat) (lbs : List Byte) :
    FragFacingW (List.replicate n poison_memory_byte) lbs := by
  intro i h1 _ p j he
  simp [poison_memory_byte] at he

/-- `BytesRel` with every Vellvm pointer byte facing what `PtrBytesFrag … true` asks (`FragFacingW`). -/
def BytesRelFW (ι : PtrMap) (vbs : List memory_byte) (lbs : List Byte) : Prop :=
  BytesRel ι vbs lbs ∧ FragFacingW vbs lbs

theorem BytesRelFW.nil {ι : PtrMap} : BytesRelFW ι [] [] := ⟨.nil, FragFacingW.nil⟩

theorem BytesRelFW.length {ι : PtrMap} {a b} (h : BytesRelFW ι a b) : a.length = b.length := h.1.length

theorem BytesRelFW.append {ι : PtrMap} {a b c d} (h1 : BytesRelFW ι a b) (h2 : BytesRelFW ι c d) :
    BytesRelFW ι (a ++ c) (b ++ d) :=
  ⟨h1.1.append h2.1, FragFacingW.append h1.2 h2.2 h1.1.length⟩

theorem BytesRelFW.poisons {ι : PtrMap} (n : Nat) (lbs : List Byte) (hl : lbs.length = n)
    (h : ∀ b ∈ lbs, b = Byte.poison) : BytesRelFW ι (List.replicate n poison_memory_byte) lbs :=
  ⟨BytesRel.poisons n lbs hl h, FragFacingW.poisons n lbs⟩

/-! ## Scalars -/

/-- **A scalar leaf** at `wild := true`: Vellvm's bytes of a scalar (`baseGen`) put a pointer byte
only for a pointer. A paired pointer (`WildPairV`) is either `.val` against a provenance, whose
bytes are all fragments, or `.noprov` against the wildcard provenance (`PtrRel.noprovWild`), whose
bytes are the address's data bytes `addrByte a j`. -/
theorem fragFacingW_base (ι : PtrMap) (dtb : dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (dv : dvalue_base) (w : Val) (hv : ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (hpr : WildPairV (.DVALUE_Base dv) w) (n : Nat) :
    FragFacingW ((List.range n).map fun j => baseGen dv (N.ofNat j)) (encode t w) := by
  generalize hdt : dtyp.DTYPE_Base dtb = dt at hty hv
  generalize hdv : dvalue.DVALUE_Base dv = v at hv hpr
  cases hv with
  | ptr p q hpq =>
    cases hdt; cases hdv; cases hty
    intro i h1 h2 p' j he
    simp only [List.getElem_map, List.getElem_range, baseGen] at he
    cases he
    have hfr : ∀ (q : LLVM2Lean.IR.Ptr) (h : i < (encode (.ptr 0) (.ptr (.val q))).length),
        ∃ q' j' as, (encode (.ptr 0) (.ptr (.val q)))[i] = .frag q' j' as := by
      intro q h
      have hi8 : i < 8 := by simpa [LLVM2Lean.IR.length_encode] using h
      exact ⟨q, ⟨i, hi8⟩, 0, by simp [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags]⟩
    cases hpq with
    | alloc a aid b base _ => exact ⟨fun _ => hfr _ h2, fun hn => by simp at hn⟩
    | nullBlock a => exact ⟨fun _ => hfr _ h2, fun hn => by simp at hn⟩
    | noprovNil a res sole => simp [WildPairV, WildPair] at hpr
    | nullBlockWild a => simp [WildPairV, WildPair] at hpr
    | noprovWild a res sole =>
      refine ⟨fun hn => absurd rfl hn, fun _ => ?_⟩
      have hi8 : i < 8 := by simpa [LLVM2Lean.IR.length_encode] using h2
      simp only [encode, LLVM2Lean.IR.PPtr.encode]
      rw [ofRaw_getElem, Equiv.Ops.addrByte_eq, Equiv.Bridge.Num.N_toNat_ofNat]
      simp
  | struct | arr | vec => cases hdv
  | _ =>
    cases hdv
    intro i h1 _ p j he
    simp only [List.getElem_map, List.getElem_range] at he
    simp [baseGen, memory_byte_of_dvalue_bv, poison_memory_byte] at he

/-! ## `MemAgg.ser_ok` with `BytesRelFW` -/

/-- `MemAgg.SerOk` with `BytesRelFW`. -/
def SerOkFW (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val) : Prop :=
  ∀ acc, ∃ (vbs : List memory_byte) (c : N),
    acc_dvalue_to_memory_bytes_h dt v 0 none acc = .raise_ret (c, vbs.reverse ++ acc) ∧
    c.toNat = vbs.length ∧ BytesRelFW ι vbs (encode t w)


theorem serFW_base (ι : PtrMap) (dtb : dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t)
    (dv : dvalue_base) (w : Val) (hv : ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (hnp : WildPairV (.DVALUE_Base dv) w) :
    SerOkFW ι (.DTYPE_Base dtb) (.DVALUE_Base dv) t w := by
  intro acc
  refine ⟨_, _, base_acc dtb dv acc, ?_, ?_⟩
  · show (N.add _ 0).toNat = _
    rw [Num.N_add_toNat]; simp
  · unfold StoreSizeAgree at hss
    refine ⟨?_, fragFacingW_base ι dtb t hty dv w hv hnp _⟩
    apply BytesRel.of_get (by simp [hss, LLVM2Lean.IR.length_encode])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact base_byteRel ι dtb t hty hst dv w hv i (by simp [hss] at h1; exact h1)

/-- The elements of an array or vector, each serialised as `SerOkFW` says. -/
def EltsSerFW (ι : PtrMap) (e : dtyp) (vs : List dvalue) (t : Ty) (ws : List Val) : Prop :=
  ∀ (pad : N) (padL : Nat), pad.toNat = padL → ∀ (off : N) acc, ∃ (vbs : List memory_byte) (off' : N),
    acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop none e pad vs off acc =
      .raise_ret (off', vbs.reverse ++ acc) ∧
    off'.toNat = off.toNat + vbs.length ∧
    BytesRelFW ι vbs (ws.map fun w => encode t w ++ Byte.poisons padL).flatten

theorem eltsSerFW_nil (ι : PtrMap) (e : dtyp) (t : Ty) : EltsSerFW ι e [] t [] := by
  intro pad padL _ off acc
  refine ⟨[], off, ?_, by simp, by simpa using BytesRelFW.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_1]; rfl

theorem eltsSerFW_cons (ι : PtrMap) (e : dtyp) (t : Ty) (v : dvalue) (w : Val) (vs ws)
    (h : SerOkFW ι e v t w) (hs : EltsSerFW ι e vs t ws) : EltsSerFW ι e (v :: vs) t (w :: ws) := by
  intro pad padL hpad off acc
  obtain ⟨vb, c, hv, hc, hrel⟩ := h acc
  rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_2, hv]
  show ∃ vbs off', acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop none e pad vs
      (off + c + pad) (accumulate_poison_bytes pad (vb.reverse ++ acc)) = _ ∧ _
  rw [acc_poison]
  obtain ⟨vbs, off', h1, h2, h3⟩ := hs pad padL hpad (off + c + pad)
    (List.replicate pad.toNat poison_memory_byte ++ (vb.reverse ++ acc))
  refine ⟨vb ++ List.replicate pad.toNat poison_memory_byte ++ vbs, off', ?_, ?_, ?_⟩
  · rw [h1]; simp
  · rw [h2]; show (N.add (N.add off c) pad).toNat + _ = _
    simp only [Num.N_add_toNat, List.length_append, List.length_replicate, hc]; omega
  · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    refine hrel.append ((BytesRelFW.poisons _ _ (by simp [hpad]) (by simp)).append h3)


/-- The struct loop `accumulate_struct_bytes` over related fields, from `off` where the two
sides agree on the remaining field offsets: the body bytes match `encodeFields`. -/
def FieldsSerFW (ι : PtrMap) (p : Bool) (m : N) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) : Prop :=
  ∀ (off : N) acc, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
    ∃ body : List memory_byte,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none (if p then none else some m) vs dts off acc =
        .raise_ret (accumulate_padding (vEnd p dts off) (if p then none else some m) (body.reverse ++ acc)) ∧
      (vEnd p dts off).toNat = off.toNat + body.length ∧
      BytesRelFW ι body (encodeFields p ts ws off.toNat)

theorem fieldsSerFW_nil (ι : PtrMap) (p : Bool) (m : N) : FieldsSerFW ι p m [] [] [] [] := by
  intro off acc _
  refine ⟨[], ?_, by simp [vEnd], by simpa [encodeFields] using BytesRelFW.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1]
  cases p <;> rfl

theorem fieldsSerFW_cons (ι : PtrMap) (p : Bool) (m : N) (d : dtyp) (t : Ty) (v : dvalue) (w : Val)
    (dts vs ts ws) (hs : (store_size_dtyp d).toNat = t.storeSize)
    (ha : (alloc_size_dtyp d).toNat = t.allocSize)
    (h : SerOkFW ι d v t w) (hr : FieldsSerFW ι p m dts vs ts ws) :
    FieldsSerFW ι p m (d :: dts) (v :: vs) (t :: ts) (w :: ws) := by
  intro off acc hoff
  simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, List.cons.injEq] at hoff
  obtain ⟨h1, h2⟩ := hoff
  -- the aligned start, as a byte count on both sides
  have hpre : ∃ (k : Nat), k + off.toNat = (vAlign p d off).toNat ∧
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none (if p then none else some m)
        (v :: vs) (d :: dts) off acc =
      (do
        let __x ← acc_dvalue_to_memory_bytes_h d v 0 none (List.replicate k poison_memory_byte ++ acc)
        match __x with
        | (coff, bs) =>
          match accumulate_padding_bytes (vAlign p d off + coff)
              (alloc_size_dtyp d - store_size_dtyp d) bs with
          | (offset'', bs') => acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none (if p then none else some m) vs dts offset'' bs') := by
    cases p
    · refine ⟨(Vellvm.Semantics.Interfaces.Sizeof.pad_amount
          (dtyp_alignment d).preferred_alignment off).toNat, ?_, ?_⟩
      · simp only [vAlign, Bool.false_eq_true, ite_false]
        show _ = (N.add off _).toNat
        rw [Num.N_add_toNat]; omega
      · simp only [Bool.false_eq_true, ite_false]
        rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_2]
        simp only [accumulate_padding, acc_poison]; rfl
    · refine ⟨0, by simp [vAlign], ?_⟩
      simp only [ite_true]
      rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_3]; rfl
  obtain ⟨k, hpl, hrw⟩ := hpre
  obtain ⟨vb, c, hv, hc, hrel⟩ := h (List.replicate k poison_memory_byte ++ acc)
  have hcs : c.toNat = t.storeSize := by rw [hc, hrel.length, LLVM2Lean.IR.length_encode]
  have hle := Ty.storeSize_le_allocSize t
  have hoff' : vAlign p d off + c + (alloc_size_dtyp d - store_size_dtyp d) =
      vAlign p d off + alloc_size_dtyp d := by
    apply Num.N_toNat_inj
    show (N.add (N.add _ c) (N.sub _ _)).toNat = (N.add _ _).toNat
    simp only [Num.N_add_toNat, Num.N_sub_toNat]; omega
  rw [hrw, hv]
  show ∃ body, acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none _ vs dts
      (vAlign p d off + c + (alloc_size_dtyp d - store_size_dtyp d))
      (accumulate_poison_bytes (alloc_size_dtyp d - store_size_dtyp d) (vb.reverse ++ (List.replicate k poison_memory_byte ++ acc))) = _ ∧ _
  rw [hoff', acc_poison]
  have h2' : Ty.fieldOffsetsFrom p ts (vAlign p d off + alloc_size_dtyp d).toNat =
      (vOffs p dts (vAlign p d off + alloc_size_dtyp d)).map N.toNat := by
    rw [← h2]; congr 1
    show (N.add _ _).toNat = _; rw [Num.N_add_toNat, ha, h1]
  obtain ⟨body, hb1, hb2, hb3⟩ := hr _ (List.replicate (alloc_size_dtyp d - store_size_dtyp d).toNat
    poison_memory_byte ++ (vb.reverse ++ (List.replicate k poison_memory_byte ++ acc))) h2'
  have hpad : (alloc_size_dtyp d - store_size_dtyp d).toNat = t.allocSize - t.storeSize := by
    show (N.sub _ _).toNat = _; rw [Num.N_sub_toNat, ha, hs]
  refine ⟨List.replicate k poison_memory_byte ++ vb ++ List.replicate (alloc_size_dtyp d - store_size_dtyp d).toNat poison_memory_byte
    ++ body, ?_, ?_, ?_⟩
  · rw [hb1]; simp [vEnd]
  · simp only [vEnd]; rw [hb2]
    show (N.add _ _).toNat + _ = _
    simp only [Num.N_add_toNat, List.length_append, List.length_replicate, hpad]; omega
  · simp only [encodeFields, List.headD_cons, List.tail_cons]
    have hpl' : alignTo off.toNat (Ty.fieldAlign p t) + t.allocSize =
        (vAlign p d off + alloc_size_dtyp d).toNat := by
      show _ = (N.add _ _).toNat; rw [Num.N_add_toNat, ha, h1]
    rw [hpl']
    simp only [List.append_assoc]
    refine (BytesRelFW.poisons _ _ ?_ ?_).append (hrel.append ((BytesRelFW.poisons _ _ ?_ ?_).append hb3))
    · simp; omega
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2
    · simp [hpad]
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2


theorem serFW_struct (ι : PtrMap) (p : Bool) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) (hlen : ws.length = ts.length)
    (hss : (store_size_dtyp (.DTYPE_Struct p dts)).toNat = (Ty.struct p ts).storeSize)
    (hoffs : Ty.fieldOffsetsFrom p ts (N.toNat 0) = (vOffs p dts 0).map N.toNat)
    (hf : FieldsSerFW ι p (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) dts vs ts ws) :
    SerOkFW ι (.DTYPE_Struct p dts) (.DVALUE_Struct p vs) (.struct p ts) (.agg ws) := by
  intro acc
  obtain ⟨body, hb1, hb2, hb3⟩ := hf 0 acc hoffs
  have hbl : body.length = (Ty.layoutFields p ts 0 1).1 := by
    rw [hb3.length]; have := LLVM2Lean.IR.length_encodeFields p ts ws 0 1; simpa using this
  have henc : encode (.struct p ts) (.agg ws) =
      encodeFields p ts ws 0 ++ Byte.poisons ((Ty.struct p ts).storeSize - body.length) := by
    simp only [encode, hlen, ite_true, LLVM2Lean.IR.Ty.tailPad, hbl]
  have hss' := hss
  rw [store_size_struct] at hss'
  rw [acc_dvalue_to_memory_bytes_h.eq_def]
  simp only
  rw [hb1]
  have hz : (N.toNat 0) = 0 := rfl
  cases p
  · simp only [Bool.false_eq_true, ite_false] at hss' ⊢
    refine ⟨body ++ List.replicate (Vellvm.Semantics.Interfaces.Sizeof.pad_amount
      (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) (vEnd false dts 0)).toNat
      poison_memory_byte, vEnd false dts 0 + Vellvm.Semantics.Interfaces.Sizeof.pad_amount
      (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) (vEnd false dts 0), ?_, ?_, ?_⟩
    · simp only [accumulate_padding, acc_poison]; simp
    · have : (Vellvm.Semantics.Interfaces.Sizeof.pad_to _ (vEnd false dts 0)).toNat = _ := hss'
      show (N.add _ _).toNat = _
      rw [Num.N_add_toNat, List.length_append, List.length_replicate, hb2, hz]; omega
    · rw [henc]; rw [hz] at hb3
      refine hb3.append (BytesRelFW.poisons _ _ ?_ ?_)
      · have : (Vellvm.Semantics.Interfaces.Sizeof.pad_to _ (vEnd false dts 0)).toNat = _ := hss'
        unfold Vellvm.Semantics.Interfaces.Sizeof.pad_to at this
        rw [show ∀ a b : N, a + b = N.add a b from fun _ _ => rfl, Num.N_add_toNat, hb2, hz] at this
        simp; omega
      · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2
  · simp only [ite_true] at hss' ⊢
    refine ⟨body, vEnd true dts 0, ?_, ?_, ?_⟩
    · rfl
    · rw [hb2, hz]; simp
    · rw [henc]; rw [hz] at hb3
      have : body.length = (Ty.struct true ts).storeSize := by rw [← hss', hb2, hz]; simp
      rw [this, Nat.sub_self]; simpa [Byte.poisons] using hb3


/-! ## Arrays and vectors -/

theorem serFW_arr (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat)
    (hs : (store_size_dtyp e).toNat = t.storeSize) (ha : (alloc_size_dtyp e).toNat = t.allocSize)
    (h : EltsSerFW ι e vs t ws) :
    SerOkFW ι (.DTYPE_Array false n e) (.DVALUE_Array false vs) (.arr n.toNat t) (.agg ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h (alloc_size_dtyp e - store_size_dtyp e)
    (t.allocSize - t.storeSize) (by show (N.sub _ _).toNat = _; rw [Num.N_sub_toNat, ha, hs]) 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [packed_vector_type]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true]; exact h3

theorem serFW_vec (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat) (hpk : packed_vector_type (.DTYPE_Array true n e) = none)
    (hbits : t.bits % 8 = 0)
    (h : EltsSerFW ι e vs t ws) :
    SerOkFW ι (.DTYPE_Array true n e) (.DVALUE_Array true vs) (.vec n.toNat t) (.vec ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h 0 0 rfl 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [hpk]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true, hbits]
    simpa [Byte.poisons] using h3

theorem serFW_poison_agg (ι : PtrMap) (dt : dtyp) (t : Ty) (hbase : ∀ b, dt ≠ .DTYPE_Base b)
    (hss : (store_size_dtyp dt).toNat = t.storeSize) (hbv : ByteVecs t) :
    SerOkFW ι dt (.DVALUE_Base .DVALUE_Poison) t (Val.poisonOf t) := by
  intro acc
  have hrw : acc_dvalue_to_memory_bytes_h dt (.DVALUE_Base .DVALUE_Poison) 0 none acc =
      .raise_ret (0 + store_size_dtyp dt, accumulate_poison_bytes (store_size_dtyp dt) acc) := by
    rw [acc_dvalue_to_memory_bytes_h.eq_def]
    cases dt with
    | DTYPE_Base b => exact absurd rfl (hbase b)
    | DTYPE_Struct p dts => rfl
    | DTYPE_Array v n e => rfl
  refine ⟨List.replicate (store_size_dtyp dt).toNat poison_memory_byte, 0 + store_size_dtyp dt, ?_, ?_, ?_⟩
  · rw [hrw, acc_poison]; simp
  · show (N.add 0 _).toNat = _; rw [Num.N_add_toNat]; simp
  · exact BytesRelFW.poisons _ _ (by rw [LLVM2Lean.IR.length_encode, hss]) (encode_poisonOf t hbv)

mutual
/-- **Serialisation agrees** for related values at a type in `LayoutAgree`'s scope whose vectors
have byte-sized elements (`ByteVecs`, G1). -/
theorem serFW_ok (ι : PtrMap) : ∀ {dt v w}, ValRel ι dt v w → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → WildPairV v w → SerOkFW ι dt v t w
  | _, _, _, .int sz x, t, ht, hl, _, hst, hnp =>
      serFW_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.int sz x) hnp
  | _, _, _, .float f, t, ht, hl, _, hst, hnp =>
      serFW_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.float f) hnp
  | _, _, _, .double f, t, ht, hl, _, hst, hnp =>
      serFW_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.double f) hnp
  | _, _, _, .ptr p q hpq, t, ht, hl, _, hst, hnp =>
      serFW_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.ptr p q hpq) hnp
  | _, _, _, .none, t, ht, hl, _, hst, hnp =>
      serFW_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ .none hnp
  | _, _, _, .poison dt t' ht', t, ht, hl, hbv, hst, hnp => by
      rw [ht] at ht'; cases ht'
      cases dt with
      | DTYPE_Base b =>
        exact serFW_base ι _ t' (toTy?_sound ht) hst (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 _ _ (.poison _ _ ht) hnp
      | DTYPE_Struct p dts =>
        exact serFW_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
      | DTYPE_Array v n e =>
        exact serFW_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
  | _, _, _, .struct p dts vs ws hf, t, ht, hl, hbv, hst, hnp => by
      simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨hn, hfo⟩, hll⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      exact serFW_struct ι p dts vs ts ws
        (by rw [fieldsRel_length hf, toTyList_length dts ts hts])
        (nodeOk_sizes _ _ (by simp [toTy?, hts]) hn).2
        (fieldOffsets_vOffs p dts ts hts hfo)
        (fieldsFW_ok ι hf p _ ts hts hll hbv hst (by simpa [WildPairV] using hnp))
  | _, _, _, .arr n e te vs ws hte hlen he, t, ht, hl, hbv, hst, hnp => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      have hsz := nodeOk_sizes e te hte' (layoutOk_node e hle)
      exact serFW_arr ι n e te vs ws (by rw [eltsRel_length he, hlen]) hsz.2 hsz.1
        (eltsFW_ok ι he te hte' hle hbv hst (by simpa [WildPairV] using hnp))
  | _, _, _, .vec n e te vs ws hte hlen he, t, ht, hl, hbv, hst, hnp => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact serFW_vec ι n e te vs ws (by rw [eltsRel_length he, hlen])
        (packed_none n e te hte' hbv.1) hbv.1
        (eltsFW_ok ι he te hte' hle hbv.2 (storable_vecElt te hst.1.2) (by simpa [WildPairV] using hnp))
theorem fieldsFW_ok (ι : PtrMap) : ∀ {dts vs ws}, ValRelFields ι dts vs ws → ∀ p m ts,
    toTyList? dts = some ts → layoutOkList? dts = true → ByteVecsList ts →
    Ty.storableFields ts = true → WildPairV.WildPairL vs ws → FieldsSerFW ι p m dts vs ts ws
  | _, _, _, .nil, p, m, ts, hts, _, _, _, _ => by
      simp [toTyList?] at hts; subst hts; exact fieldsSerFW_nil ι p m
  | _, _, _, .cons (dt := d) hv hf, p, m, ts, hts, hl, hbv, hst, hnp => by
      simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hts
      obtain ⟨t, ht, ts', hts', rfl⟩ := hts
      simp only [layoutOkList?, Bool.and_eq_true] at hl
      simp only [ByteVecsList] at hbv
      simp only [Ty.storableFields, Bool.and_eq_true] at hst
      have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
      exact fieldsSerFW_cons ι p m d t _ _ _ _ _ _ hsz.2 hsz.1
        (serFW_ok ι hv t ht hl.1 hbv.1 hst.1 (by simp only [WildPairV.WildPairL] at hnp; exact hnp.1))
        (fieldsFW_ok ι hf p m ts' hts' hl.2 hbv.2 hst.2 (by simp only [WildPairV.WildPairL] at hnp; exact hnp.2))
theorem eltsFW_ok (ι : PtrMap) : ∀ {dt vs ws}, ValRelElts ι dt vs ws → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → WildPairV.WildPairL vs ws → EltsSerFW ι dt vs t ws
  | _, _, _, .nil dt, t, _, _, _, _, _ => eltsSerFW_nil ι dt t
  | _, _, _, .cons hv he, t, ht, hl, hbv, hst, hnp =>
      have hnp' : _ ∧ _ := by simpa only [WildPairV.WildPairL] using hnp
      eltsSerFW_cons ι _ t _ _ _ _ (serFW_ok ι hv t ht hl hbv hst hnp'.1) (eltsFW_ok ι he t ht hl hbv hst hnp'.2)
end

open Vellvm.Semantics.MemoryBytes in
/-- **`SerFragFacing` at `wild := true`**: a store of a paired value (`WildPairV`), in
`store_agree`'s scope, puts an LLVM2Lean fragment wherever Vellvm writes a pointer byte with a
provenance and the address's data byte wherever it writes a wildcard one (`FragFacingW`). -/
theorem serFragFacingW :
    ∀ (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val), ValRel ι dt v w → LayoutAgree dt t →
      ByteVecs t → t.storable = true → WildPairV v w →
      ∀ vbs, dvalue_to_memory_bytes dt v none = .raise_ret vbs → FragFacingW vbs (encode t w) := by
  intro ι dt v t w hv hlay hbv hst hnp vbs hdv
  obtain ⟨vbs', c, hser, -, hbr⟩ := serFW_ok ι hv t hlay.1 hlay.2 hbv hst hnp []
  have hdv' : dvalue_to_memory_bytes dt v none = .raise_ret vbs' := by
    simp only [dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  rw [hdv'] at hdv
  cases hdv
  exact hbr.2

/-! ## Rule 6 -/

namespace Examples

/-- Instance: an `inttoptr` result `(a, none)` against `.noprov` (`PtrRel.noprovWild`) is paired. -/
example (a : Z) (x : BitVec 64) :
    WildPairV (.DVALUE_Base (.DVALUE_Pointer (a, none))) (.ptr (.noprov x)) := by
  simp [WildPairV, WildPair]

/-- Instance: an allocation's pointer against `.val` (`PtrRel.alloc`) is paired, also in a struct. -/
example (a : Z) (aid : N) (q : LLVM2Lean.IR.Ptr) :
    WildPairV (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_Pointer (a, some [aid]))])
      (.agg [.ptr (.val q)]) := by
  simp [WildPairV, WildPairV.WildPairL, WildPair]

/-- Mutation: `PtrRel.nullBlockWild`'s pair `(a, none)` / `.val` is not paired. -/
example (a : Z) (q : LLVM2Lean.IR.Ptr) :
    ¬ WildPairV (.DVALUE_Base (.DVALUE_Pointer (a, none))) (.ptr (.val q)) := by
  simp [WildPairV, WildPair]

/-- Mutation: `PtrRel.noprovNil`'s pair `(a, some [])` / `.noprov` is not paired, also as an array
element. -/
example (a : Z) (x : BitVec 64) :
    ¬ WildPairV (.DVALUE_Array false [.DVALUE_Base (.DVALUE_Pointer (a, some []))])
      (.agg [.ptr (.noprov x)]) := by
  simp [WildPairV, WildPairV.WildPairL, WildPair]

/-- Mutation: without the pairing the conclusion fails. A wildcard pointer byte facing a fragment
(`nullBlockWild`'s serialisation) is not `FragFacingW`. -/
example (a : Z) (q : LLVM2Lean.IR.Ptr) (j : Fin 8) :
    ¬ FragFacingW [.BYTE_Pointer (a, none) 0] [.frag q j 0] := by
  intro h
  have := (h 0 (by simp) (by simp) (a, none) 0 rfl).2 rfl
  simp at this

end Examples

end Equiv.Ops.SerFragFacingW

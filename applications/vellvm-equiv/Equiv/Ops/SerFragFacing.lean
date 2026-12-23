import Equiv.Ops.PtrBytesFragStep
import Equiv.Whole.RelF3

/-!
# `SerFragFacing`: a store of a value without `noprov` leaf writes a fragment at every Vellvm pointer byte

`InstrF6Store.SerFragFacing` is a named premise of `storeSim6`
and `stepParts6`: for `ValRel ι dt v w` in `store_agree`'s scope (`LayoutAgree dt t`, `ByteVecs t`,
`t.storable`) and an LLVM2Lean value with no provenance-free pointer leaf
(`RelF3.valNoprov w = false`), every Vellvm pointer byte of `dvalue_to_memory_bytes dt v none` faces
an LLVM2Lean fragment of `encode t w` (`PtrBytesFragStep.FragFacing`). This file proves it
(`serFragFacing`), so the premise can be discharged.

The proof is `MemAgg.ser_ok`'s mutual induction, re-run with `BytesRelF` (`BytesRel ∧ FragFacing`)
in place of `BytesRel` (`SerOkF`, `EltsSerF`, `FieldsSerF`; the loop lemmas are `MemAgg`'s with that
one change) and with `valNoprov w = false` carried to the leaves:

* a scalar leaf (`serF_base`, `fragFacing_base`): a pointer `.ptr q` with `PtrRel` and no `noprov`
  is `.val q'`, and LLVM2Lean writes its eight fragments (`Ptr.frags`); every other scalar writes no
  Vellvm pointer byte (`BYTE_I` or poison's `BYTE_Mixed`; `ValRel` has no `DVALUE_B`);
* padding and poison at an aggregate type: Vellvm writes `poison_memory_byte`, never a pointer byte;
* concatenation: `FragFacing.append`.

`valNoprov w = false` is needed: `ByteRel.noprov` relates a Vellvm pointer byte to LLVM2Lean data
bits when the LLVM2Lean pointer is `.noprov` (`InstrF6StoreExamples`' second example).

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

namespace Equiv.Ops.SerFragFacing
open Equiv.Ops (FragFacing BytesRel vAlign vOffs vEnd acc_poison base_acc ByteVecs ByteVecsList)
open Equiv.Whole.RelF3 (valNoprov)

/-! ## `FragFacing` on concatenations and poison -/

theorem FragFacing.nil : FragFacing [] [] := fun _ h1 _ => absurd h1 (Nat.not_lt_zero _)

theorem FragFacing.append {a c : List memory_byte} {b d : List Byte} (h1 : FragFacing a b)
    (h2 : FragFacing c d) (hl : a.length = b.length) : FragFacing (a ++ c) (b ++ d) := by
  intro i i1 i2 p j he
  by_cases hi : i < a.length
  · rw [List.getElem_append_left hi] at he
    rw [List.getElem_append_left (hl ▸ hi)]
    exact h1 i hi (hl ▸ hi) p j he
  · simp only [List.length_append] at i1 i2
    rw [List.getElem_append_right (by omega)] at he
    rw [List.getElem_append_right (by omega)]
    obtain ⟨q, j', as, hq⟩ := h2 (i - a.length) (by omega) (by omega) p j he
    exact ⟨q, j', as, by rw [← hq]; congr 1; omega⟩

theorem FragFacing.poisons (n : Nat) (lbs : List Byte) :
    FragFacing (List.replicate n poison_memory_byte) lbs := by
  intro i h1 _ p j he
  simp [poison_memory_byte] at he

/-- `BytesRel` with a fragment facing every Vellvm pointer byte. -/
def BytesRelF (ι : PtrMap) (vbs : List memory_byte) (lbs : List Byte) : Prop :=
  BytesRel ι vbs lbs ∧ FragFacing vbs lbs

theorem BytesRelF.nil {ι : PtrMap} : BytesRelF ι [] [] := ⟨.nil, FragFacing.nil⟩

theorem BytesRelF.length {ι : PtrMap} {a b} (h : BytesRelF ι a b) : a.length = b.length := h.1.length

theorem BytesRelF.append {ι : PtrMap} {a b c d} (h1 : BytesRelF ι a b) (h2 : BytesRelF ι c d) :
    BytesRelF ι (a ++ c) (b ++ d) :=
  ⟨h1.1.append h2.1, FragFacing.append h1.2 h2.2 h1.1.length⟩

theorem BytesRelF.poisons {ι : PtrMap} (n : Nat) (lbs : List Byte) (hl : lbs.length = n)
    (h : ∀ b ∈ lbs, b = Byte.poison) : BytesRelF ι (List.replicate n poison_memory_byte) lbs :=
  ⟨BytesRel.poisons n lbs hl h, FragFacing.poisons n lbs⟩

/-! ## Scalars -/

/-- **A scalar leaf**: Vellvm's bytes of a scalar (`baseGen`) put a pointer byte only for a pointer,
and a pointer without `noprov` is `.val`, whose bytes are all fragments. -/
theorem fragFacing_base (ι : PtrMap) (dtb : dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (dv : dvalue_base) (w : Val) (hv : ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (hnp : valNoprov w = false) (n : Nat) :
    FragFacing ((List.range n).map fun j => baseGen dv (N.ofNat j)) (encode t w) := by
  generalize hdt : dtyp.DTYPE_Base dtb = dt at hty hv
  generalize hdv : dvalue.DVALUE_Base dv = v at hv
  cases hv with
  | ptr p q hpq =>
    cases hdt; cases hdv; cases hty
    cases hpq <;> first
      | (simp [valNoprov] at hnp; done)
      | (refine Equiv.Ops.fragFacing_of_allFrag ?_
         intro x hx
         simp only [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags_eq] at hx
         simp at hx
         rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
           exact ⟨_, _, _, rfl⟩)
  | struct | arr | vec => cases hdv
  | _ =>
    cases hdv
    intro i h1 _ p j he
    simp only [List.getElem_map, List.getElem_range] at he
    simp [baseGen, memory_byte_of_dvalue_bv, poison_memory_byte] at he

/-! ## `MemAgg.ser_ok` with `BytesRelF` -/

/-- `MemAgg.SerOk` with `BytesRelF`. -/
def SerOkF (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val) : Prop :=
  ∀ acc, ∃ (vbs : List memory_byte) (c : N),
    acc_dvalue_to_memory_bytes_h dt v 0 none acc = .raise_ret (c, vbs.reverse ++ acc) ∧
    c.toNat = vbs.length ∧ BytesRelF ι vbs (encode t w)


theorem serF_base (ι : PtrMap) (dtb : dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t)
    (dv : dvalue_base) (w : Val) (hv : ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w)
    (hnp : valNoprov w = false) :
    SerOkF ι (.DTYPE_Base dtb) (.DVALUE_Base dv) t w := by
  intro acc
  refine ⟨_, _, base_acc dtb dv acc, ?_, ?_⟩
  · show (N.add _ 0).toNat = _
    rw [Num.N_add_toNat]; simp
  · unfold StoreSizeAgree at hss
    refine ⟨?_, fragFacing_base ι dtb t hty dv w hv hnp _⟩
    apply BytesRel.of_get (by simp [hss, LLVM2Lean.IR.length_encode])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact base_byteRel ι dtb t hty hst dv w hv i (by simp [hss] at h1; exact h1)

/-- The elements of an array or vector, each serialised as `SerOkF` says. -/
def EltsSerF (ι : PtrMap) (e : dtyp) (vs : List dvalue) (t : Ty) (ws : List Val) : Prop :=
  ∀ (pad : N) (padL : Nat), pad.toNat = padL → ∀ (off : N) acc, ∃ (vbs : List memory_byte) (off' : N),
    acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop none e pad vs off acc =
      .raise_ret (off', vbs.reverse ++ acc) ∧
    off'.toNat = off.toNat + vbs.length ∧
    BytesRelF ι vbs (ws.map fun w => encode t w ++ Byte.poisons padL).flatten

theorem eltsSerF_nil (ι : PtrMap) (e : dtyp) (t : Ty) : EltsSerF ι e [] t [] := by
  intro pad padL _ off acc
  refine ⟨[], off, ?_, by simp, by simpa using BytesRelF.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_1]; rfl

theorem eltsSerF_cons (ι : PtrMap) (e : dtyp) (t : Ty) (v : dvalue) (w : Val) (vs ws)
    (h : SerOkF ι e v t w) (hs : EltsSerF ι e vs t ws) : EltsSerF ι e (v :: vs) t (w :: ws) := by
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
    refine hrel.append ((BytesRelF.poisons _ _ (by simp [hpad]) (by simp)).append h3)


/-- The struct loop `accumulate_struct_bytes` over related fields, from `off` where the two
sides agree on the remaining field offsets: the body bytes match `encodeFields`. -/
def FieldsSerF (ι : PtrMap) (p : Bool) (m : N) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) : Prop :=
  ∀ (off : N) acc, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
    ∃ body : List memory_byte,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none (if p then none else some m) vs dts off acc =
        .raise_ret (accumulate_padding (vEnd p dts off) (if p then none else some m) (body.reverse ++ acc)) ∧
      (vEnd p dts off).toNat = off.toNat + body.length ∧
      BytesRelF ι body (encodeFields p ts ws off.toNat)

theorem fieldsSerF_nil (ι : PtrMap) (p : Bool) (m : N) : FieldsSerF ι p m [] [] [] [] := by
  intro off acc _
  refine ⟨[], ?_, by simp [vEnd], by simpa [encodeFields] using BytesRelF.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1]
  cases p <;> rfl

theorem fieldsSerF_cons (ι : PtrMap) (p : Bool) (m : N) (d : dtyp) (t : Ty) (v : dvalue) (w : Val)
    (dts vs ts ws) (hs : (store_size_dtyp d).toNat = t.storeSize)
    (ha : (alloc_size_dtyp d).toNat = t.allocSize)
    (h : SerOkF ι d v t w) (hr : FieldsSerF ι p m dts vs ts ws) :
    FieldsSerF ι p m (d :: dts) (v :: vs) (t :: ts) (w :: ws) := by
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
    refine (BytesRelF.poisons _ _ ?_ ?_).append (hrel.append ((BytesRelF.poisons _ _ ?_ ?_).append hb3))
    · simp; omega
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2
    · simp [hpad]
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2


theorem serF_struct (ι : PtrMap) (p : Bool) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) (hlen : ws.length = ts.length)
    (hss : (store_size_dtyp (.DTYPE_Struct p dts)).toNat = (Ty.struct p ts).storeSize)
    (hoffs : Ty.fieldOffsetsFrom p ts (N.toNat 0) = (vOffs p dts 0).map N.toNat)
    (hf : FieldsSerF ι p (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) dts vs ts ws) :
    SerOkF ι (.DTYPE_Struct p dts) (.DVALUE_Struct p vs) (.struct p ts) (.agg ws) := by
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
      refine hb3.append (BytesRelF.poisons _ _ ?_ ?_)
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

theorem serF_arr (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat)
    (hs : (store_size_dtyp e).toNat = t.storeSize) (ha : (alloc_size_dtyp e).toNat = t.allocSize)
    (h : EltsSerF ι e vs t ws) :
    SerOkF ι (.DTYPE_Array false n e) (.DVALUE_Array false vs) (.arr n.toNat t) (.agg ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h (alloc_size_dtyp e - store_size_dtyp e)
    (t.allocSize - t.storeSize) (by show (N.sub _ _).toNat = _; rw [Num.N_sub_toNat, ha, hs]) 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [packed_vector_type]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true]; exact h3

theorem serF_vec (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat) (hpk : packed_vector_type (.DTYPE_Array true n e) = none)
    (hbits : t.bits % 8 = 0)
    (h : EltsSerF ι e vs t ws) :
    SerOkF ι (.DTYPE_Array true n e) (.DVALUE_Array true vs) (.vec n.toNat t) (.vec ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h 0 0 rfl 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [hpk]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true, hbits]
    simpa [Byte.poisons] using h3

theorem serF_poison_agg (ι : PtrMap) (dt : dtyp) (t : Ty) (hbase : ∀ b, dt ≠ .DTYPE_Base b)
    (hss : (store_size_dtyp dt).toNat = t.storeSize) (hbv : ByteVecs t) :
    SerOkF ι dt (.DVALUE_Base .DVALUE_Poison) t (Val.poisonOf t) := by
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
  · exact BytesRelF.poisons _ _ (by rw [LLVM2Lean.IR.length_encode, hss]) (encode_poisonOf t hbv)

mutual
/-- **Serialisation agrees** for related values at a type in `LayoutAgree`'s scope whose vectors
have byte-sized elements (`ByteVecs`, G1). -/
theorem serF_ok (ι : PtrMap) : ∀ {dt v w}, ValRel ι dt v w → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → valNoprov w = false → SerOkF ι dt v t w
  | _, _, _, .int sz x, t, ht, hl, _, hst, hnp =>
      serF_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.int sz x) hnp
  | _, _, _, .float f, t, ht, hl, _, hst, hnp =>
      serF_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.float f) hnp
  | _, _, _, .double f, t, ht, hl, _, hst, hnp =>
      serF_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.double f) hnp
  | _, _, _, .ptr p q hpq, t, ht, hl, _, hst, hnp =>
      serF_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.ptr p q hpq) hnp
  | _, _, _, .none, t, ht, hl, _, hst, hnp =>
      serF_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ .none hnp
  | _, _, _, .poison dt t' ht', t, ht, hl, hbv, hst, hnp => by
      rw [ht] at ht'; cases ht'
      cases dt with
      | DTYPE_Base b =>
        exact serF_base ι _ t' (toTy?_sound ht) hst (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 _ _ (.poison _ _ ht) hnp
      | DTYPE_Struct p dts =>
        exact serF_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
      | DTYPE_Array v n e =>
        exact serF_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
  | _, _, _, .struct p dts vs ws hf, t, ht, hl, hbv, hst, hnp => by
      simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨hn, hfo⟩, hll⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      exact serF_struct ι p dts vs ts ws
        (by rw [fieldsRel_length hf, toTyList_length dts ts hts])
        (nodeOk_sizes _ _ (by simp [toTy?, hts]) hn).2
        (fieldOffsets_vOffs p dts ts hts hfo)
        (fieldsF_ok ι hf p _ ts hts hll hbv hst (by simpa [valNoprov] using hnp))
  | _, _, _, .arr n e te vs ws hte hlen he, t, ht, hl, hbv, hst, hnp => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      have hsz := nodeOk_sizes e te hte' (layoutOk_node e hle)
      exact serF_arr ι n e te vs ws (by rw [eltsRel_length he, hlen]) hsz.2 hsz.1
        (eltsF_ok ι he te hte' hle hbv hst (by simpa [valNoprov] using hnp))
  | _, _, _, .vec n e te vs ws hte hlen he, t, ht, hl, hbv, hst, hnp => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact serF_vec ι n e te vs ws (by rw [eltsRel_length he, hlen])
        (packed_none n e te hte' hbv.1) hbv.1
        (eltsF_ok ι he te hte' hle hbv.2 (storable_vecElt te hst.1.2) (by simpa [valNoprov] using hnp))
theorem fieldsF_ok (ι : PtrMap) : ∀ {dts vs ws}, ValRelFields ι dts vs ws → ∀ p m ts,
    toTyList? dts = some ts → layoutOkList? dts = true → ByteVecsList ts →
    Ty.storableFields ts = true → valNoprov.valNoprovL ws = false → FieldsSerF ι p m dts vs ts ws
  | _, _, _, .nil, p, m, ts, hts, _, _, _, _ => by
      simp [toTyList?] at hts; subst hts; exact fieldsSerF_nil ι p m
  | _, _, _, .cons (dt := d) hv hf, p, m, ts, hts, hl, hbv, hst, hnp => by
      simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hts
      obtain ⟨t, ht, ts', hts', rfl⟩ := hts
      simp only [layoutOkList?, Bool.and_eq_true] at hl
      simp only [ByteVecsList] at hbv
      simp only [Ty.storableFields, Bool.and_eq_true] at hst
      have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
      exact fieldsSerF_cons ι p m d t _ _ _ _ _ _ hsz.2 hsz.1
        (serF_ok ι hv t ht hl.1 hbv.1 hst.1 (by simp only [valNoprov.valNoprovL, Bool.or_eq_false_iff] at hnp; exact hnp.1))
        (fieldsF_ok ι hf p m ts' hts' hl.2 hbv.2 hst.2 (by simp only [valNoprov.valNoprovL, Bool.or_eq_false_iff] at hnp; exact hnp.2))
theorem eltsF_ok (ι : PtrMap) : ∀ {dt vs ws}, ValRelElts ι dt vs ws → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → valNoprov.valNoprovL ws = false → EltsSerF ι dt vs t ws
  | _, _, _, .nil dt, t, _, _, _, _, _ => eltsSerF_nil ι dt t
  | _, _, _, .cons hv he, t, ht, hl, hbv, hst, hnp =>
      have hnp' : _ ∧ _ := by simpa only [valNoprov.valNoprovL, Bool.or_eq_false_iff] using hnp
      eltsSerF_cons ι _ t _ _ _ _ (serF_ok ι hv t ht hl hbv hst hnp'.1) (eltsF_ok ι he t ht hl hbv hst hnp'.2)
end

open Vellvm.Semantics.MemoryBytes in
/-- **`InstrF6Store.SerFragFacing`'s body** (the text of its def with
`StoreFragFacing` unfolded): a store of a value without `noprov` leaf, in `store_agree`'s scope,
puts an LLVM2Lean fragment wherever Vellvm writes a pointer byte. -/
theorem serFragFacing :
    ∀ (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val), ValRel ι dt v w → LayoutAgree dt t →
      ByteVecs t → t.storable = true → Equiv.Whole.RelF3.valNoprov w = false →
      ∀ vbs, dvalue_to_memory_bytes dt v none = .raise_ret vbs → FragFacing vbs (encode t w) := by
  intro ι dt v t w hv hlay hbv hst hnp vbs hdv
  obtain ⟨vbs', c, hser, -, hbr⟩ := serF_ok ι hv t hlay.1 hlay.2 hbv hst hnp []
  have hdv' : dvalue_to_memory_bytes dt v none = .raise_ret vbs' := by
    simp only [dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  rw [hdv'] at hdv
  cases hdv
  exact hbr.2

end Equiv.Ops.SerFragFacing

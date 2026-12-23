import Equiv.Ops.MemLoad
/-!
# Aggregate `store` under `MemRel μ`

Vellvm's serialiser `acc_dvalue_to_memory_bytes_h` against LLVM2Lean's `encode`, for related
values (`ValRel`) at a type in `LayoutAgree`'s scope.

The main result is `ser_ok`. For `ValRel ι dt v w`, with `toTy? dt = some t`, `layoutOk? dt`,
`ByteVecs t` and `t.storable`, Vellvm writes bytes related by `ByteRel` to `encode t w`, and their
number is `t.storeSize`. The proof is a mutual induction over `ValRel`, `ValRelFields` and
`ValRelElts`:

* scalars: `ser_base`;
* poison at an aggregate type: `ser_poison_agg`, because `encode t (poisonOf t)` is all poison;
* structs: the loop `accumulate_struct_bytes` against `encodeFields`, which is `FieldsSer`.
  Vellvm's field offsets (`vOffs`) are LLVM2Lean's `fieldOffsetsFrom`, by `fieldsOk`
  (`fieldOffsets_vOffs`). The tail padding is `pad_to maxpref` against
  `storeSize - layoutFields.1`, by `nodeOk`;
* arrays: the element padding `alloc - store`, by `nodeOk` of the element;
* vectors: contiguous elements.

`ByteVecs t`, every vector of `t` with byte-sized elements, is a scope hypothesis. Vellvm packs
the bits of a `<4 x i1>` (`packed_vector_type`), and LLVM2Lean's
`packLanes` packs them as well. Equating the two is a separate proof, not attempted here. The
induction uses `ByteVecs` only at vector nodes, and for poison at an aggregate type.
-/
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open LLVM2Lean.IR (Ty Val Byte encode encodeFields alignTo)
open Equiv.Bridge

namespace Equiv.Ops

/-- Two byte lists related position by position by `ByteRel`. -/
inductive BytesRel (ι : PtrMap) : List memory_byte → List Byte → Prop where
  | nil : BytesRel ι [] []
  | cons {a : memory_byte} {b : Byte} {as : List memory_byte} {bs : List Byte} :
      ByteRel ι a b → BytesRel ι as bs → BytesRel ι (a :: as) (b :: bs)

theorem BytesRel.append {ι : PtrMap} : ∀ {a b c d}, BytesRel ι a b → BytesRel ι c d →
    BytesRel ι (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons x hs, h => .cons x (hs.append h)

theorem BytesRel.length {ι : PtrMap} : ∀ {a b}, BytesRel ι a b → a.length = b.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [hs.length]

theorem BytesRel.get {ι : PtrMap} : ∀ {a b}, BytesRel ι a b →
    ∀ i (h1 : i < a.length) (h2 : i < b.length), ByteRel ι a[i] b[i]
  | _, _, .nil, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, _, .cons x _, 0, _, _ => x
  | _, _, .cons _ hs, i + 1, h1, h2 => hs.get i (by simpa using h1) (by simpa using h2)

theorem BytesRel.of_get {ι : PtrMap} : ∀ {a : List memory_byte} {b : List Byte}, a.length = b.length →
    (∀ i (h1 : i < a.length) (h2 : i < b.length), ByteRel ι a[i] b[i]) → BytesRel ι a b
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h => .cons (h 0 (by simp) (by simp))
      (BytesRel.of_get (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem BytesRel.poisons {ι : PtrMap} : ∀ (n : Nat) (lbs : List Byte), lbs.length = n →
    (∀ b ∈ lbs, b = Byte.poison) → BytesRel ι (List.replicate n poison_memory_byte) lbs
  | 0, [], _, _ => .nil
  | n + 1, b :: bs, hl, h => by
      rw [List.replicate_succ]
      have hb := h b (by simp); subst hb
      exact .cons (ByteRel.poison ι 0)
        (BytesRel.poisons n bs (by simpa using hl) fun x hx => h x (by simp [hx]))
  | 0, _ :: _, hl, _ => by simp at hl
  | _ + 1, [], hl, _ => by simp at hl

theorem acc_poison (n : N) (acc : List memory_byte) :
    accumulate_poison_bytes n acc = List.replicate n.toNat poison_memory_byte ++ acc := by
  unfold accumulate_poison_bytes accumulate_memory_bytes
  rw [rev_loop_acc_eq]; simp [List.map_const']

theorem alignTo_eq (x a : Nat) : x + (a - x % a) % a = alignTo x a := by
  unfold alignTo
  split
  · subst_vars; simp
  · rename_i ha
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hx := Nat.div_add_mod x a
    have hr := Nat.mod_lt x ha'
    by_cases hr0 : x % a = 0
    · rw [hr0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      have : (x + a - 1) / a = x / a := by
        rw [Nat.div_eq_iff ha']; constructor <;> (rw [Nat.mul_comm]; omega)
      rw [this]; rw [Nat.mul_comm]; omega
    · rw [Nat.mod_eq_of_lt (by omega : a - x % a < a)]
      have : (x + a - 1) / a = x / a + 1 := by
        rw [Nat.div_eq_iff ha']; constructor <;> (rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

theorem pad_to_toNat (a x : N) :
    (Vellvm.Semantics.Interfaces.Sizeof.pad_to a x).toNat = alignTo x.toNat a.toNat := by
  show (N.add x (N.modulo (N.sub a (N.modulo x a)) a)).toNat = _
  simp only [Num.N_add_toNat, Num.N_modulo_toNat, Num.N_sub_toNat]
  exact alignTo_eq _ _

/-- What the serialiser gives for a related value: bytes `vbs`, pushed reversed onto `acc`, as
many as the returned offset counts, related to LLVM2Lean's `encode t w`. -/
def SerOk (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val) : Prop :=
  ∀ acc, ∃ (vbs : List memory_byte) (c : N),
    acc_dvalue_to_memory_bytes_h dt v 0 none acc = .raise_ret (c, vbs.reverse ++ acc) ∧
    c.toNat = vbs.length ∧ BytesRel ι vbs (encode t w)

theorem base_acc (dtb : dtyp_base) (dv : dvalue_base) (acc : List memory_byte) :
    acc_dvalue_to_memory_bytes_h (.DTYPE_Base dtb) (.DVALUE_Base dv) 0 none acc =
      .raise_ret (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb) + 0,
        ((List.range (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (.DTYPE_Base dtb)).toNat).map
          fun j => baseGen dv (N.ofNat j)).reverse ++ acc) := by
  rw [acc_dvalue_to_memory_bytes_h.eq_1]
  unfold acc_memory_bytes_of_dvalue_base
  simp only [accumulate_padding]
  rw [rev_loop_acc_eq]
  simp only [show N.toNat 0 = 0 from rfl, Nat.zero_add]
  cases dv <;> rfl

theorem ser_base (ι : PtrMap) (dtb : dtyp_base) (t : Ty) (hty : TyRel (.DTYPE_Base dtb) t)
    (hst : t.storable = true) (hss : StoreSizeAgree (.DTYPE_Base dtb) t)
    (dv : dvalue_base) (w : Val) (hv : ValRel ι (.DTYPE_Base dtb) (.DVALUE_Base dv) w) :
    SerOk ι (.DTYPE_Base dtb) (.DVALUE_Base dv) t w := by
  intro acc
  refine ⟨_, _, base_acc dtb dv acc, ?_, ?_⟩
  · show (N.add _ 0).toNat = _
    rw [Num.N_add_toNat]; simp
  · unfold StoreSizeAgree at hss
    apply BytesRel.of_get (by simp [hss, LLVM2Lean.IR.length_encode])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact base_byteRel ι dtb t hty hst dv w hv i (by simp [hss] at h1; exact h1)

/-- The elements of an array or vector, each serialised as `SerOk` says. -/
def EltsSer (ι : PtrMap) (e : dtyp) (vs : List dvalue) (t : Ty) (ws : List Val) : Prop :=
  ∀ (pad : N) (padL : Nat), pad.toNat = padL → ∀ (off : N) acc, ∃ (vbs : List memory_byte) (off' : N),
    acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop none e pad vs off acc =
      .raise_ret (off', vbs.reverse ++ acc) ∧
    off'.toNat = off.toNat + vbs.length ∧
    BytesRel ι vbs (ws.map fun w => encode t w ++ Byte.poisons padL).flatten

theorem eltsSer_nil (ι : PtrMap) (e : dtyp) (t : Ty) : EltsSer ι e [] t [] := by
  intro pad padL _ off acc
  refine ⟨[], off, ?_, by simp, by simpa using BytesRel.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_1]; rfl

theorem eltsSer_cons (ι : PtrMap) (e : dtyp) (t : Ty) (v : dvalue) (w : Val) (vs ws)
    (h : SerOk ι e v t w) (hs : EltsSer ι e vs t ws) : EltsSer ι e (v :: vs) t (w :: ws) := by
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
    refine hrel.append ((BytesRel.poisons _ _ (by simp [hpad]) (by simp)).append h3)


open Vellvm.Semantics.Interfaces.Sizeof (pad_to_align alloc_size_dtyp store_size_dtyp dtyp_alignment)

/-! ## Structs -/

/-- Vellvm's start of a field at offset `o`: aligned to its preferred alignment unless packed. -/
def vAlign (p : Bool) (d : dtyp) (o : N) : N := if p then o else pad_to_align (dtyp_alignment d) o
/-- Vellvm's field offsets from `o` (`gep_struct_field`'s, `gep_struct_field_eq`). -/
def vOffs (p : Bool) : List dtyp → N → List N
  | [], _ => []
  | d :: ds, o => vAlign p d o :: vOffs p ds (vAlign p d o + alloc_size_dtyp d)
/-- The end of the last field, from `o`. -/
def vEnd (p : Bool) : List dtyp → N → N
  | [], o => o
  | d :: ds, o => vEnd p ds (vAlign p d o + alloc_size_dtyp d)

/-- The struct loop `accumulate_struct_bytes` over related fields, from `off` where the two
sides agree on the remaining field offsets: the body bytes match `encodeFields`. -/
def FieldsSer (ι : PtrMap) (p : Bool) (m : N) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) : Prop :=
  ∀ (off : N) acc, Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
    ∃ body : List memory_byte,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes none (if p then none else some m) vs dts off acc =
        .raise_ret (accumulate_padding (vEnd p dts off) (if p then none else some m) (body.reverse ++ acc)) ∧
      (vEnd p dts off).toNat = off.toNat + body.length ∧
      BytesRel ι body (encodeFields p ts ws off.toNat)

theorem fieldsSer_nil (ι : PtrMap) (p : Bool) (m : N) : FieldsSer ι p m [] [] [] [] := by
  intro off acc _
  refine ⟨[], ?_, by simp [vEnd], by simpa [encodeFields] using BytesRel.nil⟩
  rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1]
  cases p <;> rfl

theorem fieldsSer_cons (ι : PtrMap) (p : Bool) (m : N) (d : dtyp) (t : Ty) (v : dvalue) (w : Val)
    (dts vs ts ws) (hs : (store_size_dtyp d).toNat = t.storeSize)
    (ha : (alloc_size_dtyp d).toNat = t.allocSize)
    (h : SerOk ι d v t w) (hr : FieldsSer ι p m dts vs ts ws) :
    FieldsSer ι p m (d :: dts) (v :: vs) (t :: ts) (w :: ws) := by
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
    refine (BytesRel.poisons _ _ ?_ ?_).append (hrel.append ((BytesRel.poisons _ _ ?_ ?_).append hb3))
    · simp; omega
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2
    · simp [hpad]
    · intro b hb; exact (by simpa [Byte.poisons] using hb : _ ∧ _).2

def vStep (p : Bool) (acc : N) (d : dtyp) : N := vAlign p d acc + alloc_size_dtyp d

theorem vOffs_length (p : Bool) : ∀ (ds : List dtyp) o, (vOffs p ds o).length = ds.length
  | [], _ => rfl
  | _ :: ds, _ => by simp [vOffs, vOffs_length p ds]

theorem vOffs_get (p : Bool) : ∀ (ds : List dtyp) (o : N) (n : Nat),
    (vOffs p ds o)[n]? = ds[n]?.map fun e => vAlign p e ((ds.take n).foldl (vStep p) o)
  | [], _, n => by simp [vOffs]
  | d :: ds, o, 0 => by simp [vOffs]
  | d :: ds, o, n + 1 => by
      simp only [vOffs, List.getElem?_cons_succ, List.take_succ_cons, List.foldl_cons]
      exact vOffs_get p ds _ n

theorem gep_struct_field_eq (p : Bool) (dts : List dtyp) (n : Nat) (e : dtyp) (he : dts[n]? = some e) :
    Vellvm.Semantics.Operations.Gep.gep_struct_field p dts n =
      some (vAlign p e ((dts.take n).foldl (vStep p) 0), e) := by
  unfold Vellvm.Semantics.Operations.Gep.gep_struct_field; rw [he]
  cases p
  · rfl
  · simp only [ite_true, vAlign]; rfl

theorem fOffs_length (p : Bool) : ∀ (fs : List Ty) (off : Nat),
    (Ty.fieldOffsetsFrom p fs off).length = fs.length
  | [], _ => rfl
  | _ :: fs, _ => by simp [Ty.fieldOffsetsFrom, fOffs_length p fs]

theorem toTyList_length : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    ts.length = dts.length
  | [], ts, h => by simp [toTyList?] at h; subst h; rfl
  | d :: ds, ts, h => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, _, ts', hts, rfl⟩ := h
    simp [toTyList_length ds ts' hts]

theorem fieldOffsets_vOffs (p : Bool) (dts : List dtyp) (ts : List Ty)
    (hts : toTyList? dts = some ts) (hf : fieldsOk p dts = true) :
    Ty.fieldOffsetsFrom p ts (N.toNat 0) = (vOffs p dts 0).map N.toNat := by
  have hl : ts.length = dts.length := toTyList_length dts ts hts
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map, vOffs_get]
  by_cases hn : n < dts.length
  · obtain ⟨e, he⟩ : ∃ e, dts[n]? = some e := ⟨dts[n], List.getElem?_eq_getElem hn⟩
    have := fieldsOk_get p dts ts hts hf n _ e (gep_struct_field_eq p dts n e he) hn
    rw [he]; simpa [Ty.fieldOffsets] using this
  · have h1 : (Ty.fieldOffsetsFrom p ts (N.toNat 0))[n]? = none :=
      List.getElem?_eq_none (by rw [fOffs_length]; omega)
    have h2 : dts[n]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]; rfl

theorem vEnd_foldl (p : Bool) : ∀ (ds : List dtyp) (o : N), vEnd p ds o = ds.foldl (vStep p) o
  | [], _ => rfl
  | _ :: ds, _ => vEnd_foldl p ds _

theorem store_size_struct (p : Bool) (dts : List dtyp) :
    store_size_dtyp (.DTYPE_Struct p dts) =
      (if p then vEnd p dts 0 else
        Vellvm.Semantics.Interfaces.Sizeof.pad_to
          (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) (vEnd p dts 0)) := by
  rw [vEnd_foldl]
  show Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp _ = _
  cases p
  · rw [Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; rfl
  · rw [Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]
    simp only [ite_true]; rfl

theorem ser_struct (ι : PtrMap) (p : Bool) (dts : List dtyp) (vs : List dvalue) (ts : List Ty)
    (ws : List Val) (hlen : ws.length = ts.length)
    (hss : (store_size_dtyp (.DTYPE_Struct p dts)).toNat = (Ty.struct p ts).storeSize)
    (hoffs : Ty.fieldOffsetsFrom p ts (N.toNat 0) = (vOffs p dts 0).map N.toNat)
    (hf : FieldsSer ι p (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment dts) dts vs ts ws) :
    SerOk ι (.DTYPE_Struct p dts) (.DVALUE_Struct p vs) (.struct p ts) (.agg ws) := by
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
      refine hb3.append (BytesRel.poisons _ _ ?_ ?_)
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

theorem ser_arr (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat)
    (hs : (store_size_dtyp e).toNat = t.storeSize) (ha : (alloc_size_dtyp e).toNat = t.allocSize)
    (h : EltsSer ι e vs t ws) :
    SerOk ι (.DTYPE_Array false n e) (.DVALUE_Array false vs) (.arr n.toNat t) (.agg ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h (alloc_size_dtyp e - store_size_dtyp e)
    (t.allocSize - t.storeSize) (by show (N.sub _ _).toNat = _; rw [Num.N_sub_toNat, ha, hs]) 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [packed_vector_type]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true]; exact h3

theorem ser_vec (ι : PtrMap) (n : N) (e : dtyp) (t : Ty) (vs : List dvalue) (ws : List Val)
    (hn : ws.length = n.toNat) (hpk : packed_vector_type (.DTYPE_Array true n e) = none)
    (hbits : t.bits % 8 = 0)
    (h : EltsSer ι e vs t ws) :
    SerOk ι (.DTYPE_Array true n e) (.DVALUE_Array true vs) (.vec n.toNat t) (.vec ws) := by
  intro acc
  obtain ⟨vbs, off', h1, h2, h3⟩ := h 0 0 rfl 0 acc
  refine ⟨vbs, off', ?_, by rw [h2, show N.toNat 0 = 0 from rfl, Nat.zero_add], ?_⟩
  · rw [acc_dvalue_to_memory_bytes_h.eq_def]
    simp only [hpk]
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def]
    exact h1
  · simp only [encode, hn, ite_true, hbits]
    simpa [Byte.poisons] using h3

/-! ## Poison at aggregate type -/

mutual
/-- Every vector node of `t` has byte-sized elements (`LayoutAgree`'s `gep_indexable`). -/
def ByteVecs : Ty → Prop
  | .vec _ t => t.bits % 8 = 0 ∧ ByteVecs t
  | .arr _ t => ByteVecs t
  | .struct _ ts => ByteVecsList ts
  | _ => True
def ByteVecsList : List Ty → Prop
  | [] => True
  | t :: ts => ByteVecs t ∧ ByteVecsList ts
end

theorem mem_poisons {b : Byte} {n : Nat} (h : b ∈ Byte.poisons n) : b = Byte.poison :=
  (by simpa [Byte.poisons] using h : _ ∧ _).2

mutual
theorem encode_poisonOf : ∀ (t : Ty), ByteVecs t → ∀ b ∈ encode t (Val.poisonOf t), b = Byte.poison
  | .void, _, b, hb => by
      simp only [encode] at hb; exact mem_poisons hb
  | .int w, _, b, hb => by
      simp only [Val.poisonOf, Val.fill, encode, ite_true, LLVM2Lean.IR.PVal.encode] at hb
      exact mem_poisons hb
  | .fp f, _, b, hb => by
      simp only [Val.poisonOf, Val.fill, encode, ite_true, LLVM2Lean.IR.PVal.encode] at hb
      exact mem_poisons hb
  | .ptr as, _, b, hb => by
      simp only [Val.poisonOf, Val.fill, encode, LLVM2Lean.IR.PPtr.encode] at hb
      exact mem_poisons hb
  | .byte w, _, b, hb => by
      simp only [Val.poisonOf, Val.fill, encode] at hb
      split at hb <;> exact mem_poisons hb
  | .vec n t, h, b, hb => by
      simp only [ByteVecs] at h
      simp only [Val.poisonOf, Val.fill, encode, List.length_replicate, ite_true, h.1] at hb
      obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      rw [(List.mem_replicate.mp hv).2] at hbl
      exact encode_poisonOf t h.2 b hbl
  | .arr n t, h, b, hb => by
      simp only [ByteVecs] at h
      simp only [Val.poisonOf, Val.fill, encode, List.length_replicate, ite_true] at hb
      obtain ⟨l, hl, hbl⟩ := List.mem_flatten.mp hb
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      rw [(List.mem_replicate.mp hv).2] at hbl
      rcases List.mem_append.mp hbl with hbl | hbl
      · exact encode_poisonOf t h b hbl
      · exact mem_poisons hbl
  | .struct p ts, h, b, hb => by
      simp only [ByteVecs] at h
      simp only [Val.poisonOf, Val.fill] at hb
      simp only [encode, fillList_length, ite_true] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact encodeFields_poisonOf p ts h 0 b hb
      · exact mem_poisons hb
theorem fillList_length : ∀ (ts : List Ty),
    (Val.fillList ⟨fun _ => .poison, .poison⟩ ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [Val.fillList, fillList_length ts]
theorem encodeFields_poisonOf (p : Bool) : ∀ (ts : List Ty), ByteVecsList ts → ∀ off,
    ∀ b ∈ encodeFields p ts (Val.fillList ⟨fun _ => .poison, .poison⟩ ts) off, b = Byte.poison
  | [], _, _, b, hb => by simp [encodeFields] at hb
  | t :: ts, h, off, b, hb => by
      simp only [ByteVecsList] at h
      simp only [encodeFields, Val.fillList, List.headD_cons, List.tail_cons, List.mem_append] at hb
      rcases hb with ((hb | hb) | hb) | hb
      · exact mem_poisons hb
      · exact encode_poisonOf t h.1 b hb
      · exact mem_poisons hb
      · exact encodeFields_poisonOf p ts h.2 _ b hb
end

theorem ser_poison_agg (ι : PtrMap) (dt : dtyp) (t : Ty) (hbase : ∀ b, dt ≠ .DTYPE_Base b)
    (hss : (store_size_dtyp dt).toNat = t.storeSize) (hbv : ByteVecs t) :
    SerOk ι dt (.DVALUE_Base .DVALUE_Poison) t (Val.poisonOf t) := by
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
  · exact BytesRel.poisons _ _ (by rw [LLVM2Lean.IR.length_encode, hss]) (encode_poisonOf t hbv)

/-! ## The induction -/

theorem nodeOk_sizes (dt : dtyp) (t : Ty) (ht : toTy? dt = some t) (h : nodeOk dt = true) :
    (alloc_size_dtyp dt).toNat = t.allocSize ∧ (store_size_dtyp dt).toNat = t.storeSize := by
  unfold nodeOk at h; rw [ht] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

theorem packed_none (n : N) (e : dtyp) (te : Ty) (ht : toTy? e = some te) (hb : te.bits % 8 = 0) :
    packed_vector_type (.DTYPE_Array true n e) = none := by
  cases e with
  | DTYPE_Base b =>
    cases b with
    | DTYPE_I m =>
      simp [toTy?] at ht; subst ht
      simp only [packed_vector_type]
      have h8 : (Npos m % 8).eqb 0 = true := by
        rw [Vellvm.Semantics.Interfaces.Sizeof.N_eqb_iff_toNat]
        show (N.modulo (Npos m) 8).toNat = (0 : N).toNat
        rw [Num.N_modulo_toNat]; simpa using hb
      simp only [h8, ite_true]
    | DTYPE_B m =>
      simp [toTy?] at ht; subst ht
      simp only [packed_vector_type]
      have h8 : (Npos m % 8).eqb 0 = true := by
        rw [Vellvm.Semantics.Interfaces.Sizeof.N_eqb_iff_toNat]
        show (N.modulo (Npos m) 8).toNat = (0 : N).toNat
        rw [Num.N_modulo_toNat]; simpa using hb
      simp only [h8, ite_true]
    | _ => rfl
  | _ => rfl


theorem eltsRel_length {ι : PtrMap} : ∀ {dt vs ws}, ValRelElts ι dt vs ws → ws.length = vs.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ h => by simp [eltsRel_length h]

theorem fieldsRel_length {ι : PtrMap} : ∀ {dts vs ws}, ValRelFields ι dts vs ws → ws.length = dts.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [fieldsRel_length h]

theorem storable_vecElt (t : Ty) (h : t.isVecElt = true) : t.storable = true := by
  cases t <;> simp_all [Ty.isVecElt, Ty.storable]

mutual
/-- **Serialisation agrees** for related values at a type in `LayoutAgree`'s scope whose vectors
have byte-sized elements (`ByteVecs`, G1). -/
theorem ser_ok (ι : PtrMap) : ∀ {dt v w}, ValRel ι dt v w → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → SerOk ι dt v t w
  | _, _, _, .int sz x, t, ht, hl, _, hst =>
      ser_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.int sz x)
  | _, _, _, .float f, t, ht, hl, _, hst =>
      ser_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.float f)
  | _, _, _, .double f, t, ht, hl, _, hst =>
      ser_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.double f)
  | _, _, _, .ptr p q hpq, t, ht, hl, _, hst =>
      ser_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ (.ptr p q hpq)
  | _, _, _, .none, t, ht, hl, _, hst =>
      ser_base ι _ t (toTy?_sound ht) hst (nodeOk_sizes _ t ht (layoutOk_node _ hl)).2 _ _ .none
  | _, _, _, .poison dt t' ht', t, ht, hl, hbv, hst => by
      rw [ht] at ht'; cases ht'
      cases dt with
      | DTYPE_Base b =>
        exact ser_base ι _ t' (toTy?_sound ht) hst (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 _ _ (.poison _ _ ht)
      | DTYPE_Struct p dts =>
        exact ser_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
      | DTYPE_Array v n e =>
        exact ser_poison_agg ι _ t' (fun _ h => by cases h)
          (nodeOk_sizes _ t' ht (layoutOk_node _ hl)).2 hbv
  | _, _, _, .struct p dts vs ws hf, t, ht, hl, hbv, hst => by
      simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨hn, hfo⟩, hll⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      exact ser_struct ι p dts vs ts ws
        (by rw [fieldsRel_length hf, toTyList_length dts ts hts])
        (nodeOk_sizes _ _ (by simp [toTy?, hts]) hn).2
        (fieldOffsets_vOffs p dts ts hts hfo)
        (fields_ok ι hf p _ ts hts hll hbv hst)
  | _, _, _, .arr n e te vs ws hte hlen he, t, ht, hl, hbv, hst => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable] at hst
      have hsz := nodeOk_sizes e te hte' (layoutOk_node e hle)
      exact ser_arr ι n e te vs ws (by rw [eltsRel_length he, hlen]) hsz.2 hsz.1
        (elts_ok ι he te hte' hle hbv hst)
  | _, _, _, .vec n e te vs ws hte hlen he, t, ht, hl, hbv, hst => by
      have hte' := toTy?_complete hte
      simp only [toTy?, hte', Option.map_some, Option.some.injEq] at ht
      subst ht
      simp only [layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [ByteVecs] at hbv
      simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq] at hst
      exact ser_vec ι n e te vs ws (by rw [eltsRel_length he, hlen])
        (packed_none n e te hte' hbv.1) hbv.1
        (elts_ok ι he te hte' hle hbv.2 (storable_vecElt te hst.1.2))
theorem fields_ok (ι : PtrMap) : ∀ {dts vs ws}, ValRelFields ι dts vs ws → ∀ p m ts,
    toTyList? dts = some ts → layoutOkList? dts = true → ByteVecsList ts →
    Ty.storableFields ts = true → FieldsSer ι p m dts vs ts ws
  | _, _, _, .nil, p, m, ts, hts, _, _, _ => by
      simp [toTyList?] at hts; subst hts; exact fieldsSer_nil ι p m
  | _, _, _, .cons (dt := d) hv hf, p, m, ts, hts, hl, hbv, hst => by
      simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hts
      obtain ⟨t, ht, ts', hts', rfl⟩ := hts
      simp only [layoutOkList?, Bool.and_eq_true] at hl
      simp only [ByteVecsList] at hbv
      simp only [Ty.storableFields, Bool.and_eq_true] at hst
      have hsz := nodeOk_sizes d t ht (layoutOk_node d hl.1)
      exact fieldsSer_cons ι p m d t _ _ _ _ _ _ hsz.2 hsz.1
        (ser_ok ι hv t ht hl.1 hbv.1 hst.1) (fields_ok ι hf p m ts' hts' hl.2 hbv.2 hst.2)
theorem elts_ok (ι : PtrMap) : ∀ {dt vs ws}, ValRelElts ι dt vs ws → ∀ t, toTy? dt = some t →
    layoutOk? dt = true → ByteVecs t → t.storable = true → EltsSer ι dt vs t ws
  | _, _, _, .nil dt, t, _, _, _, _ => eltsSer_nil ι dt t
  | _, _, _, .cons hv he, t, ht, hl, hbv, hst =>
      eltsSer_cons ι _ t _ _ _ _ (ser_ok ι hv t ht hl hbv hst) (elts_ok ι he t ht hl hbv hst)
end

/-! ## `store` -/

open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] MemoryModelPrimitivesV
open LLVM2Lean.IR (Mem) in
open Vellvm.Semantics.LLVMEvents (Store) in
/-- **`store`** of related values through an allocation's pointer: the same UB, or memories
related by the same `μ`. Vellvm writes `ser_ok`'s bytes, LLVM2Lean `encode t w`, and `write_core`
relates the two writes. Scope: `LayoutAgree dt t` (D-0006: otherwise a field offset may differ),
`ByteVecs t` (G1: `<4 x i1>` and other vectors of non-byte elements are excluded), the offset into
the block between `0` and `2^64` (F7: Vellvm's addresses are `Z`, LLVM2Lean's offsets 64-bit), and
`0 < t.storeSize` (a zero-size store, e.g. of `{}`, is not covered: LLVM2Lean still runs `check`,
`write_core`'s `n = 0` case does not; through a freed, dead, out-of-bounds or null pointer Vellvm
writes no byte and LLVM2Lean gives UB, **D-0044**). -/
theorem store_agree (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (hpos : 0 < t.storeSize)
    (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w) (hadm : t.admits w = true)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk m (blockPtr b addr base) t.storeSize al (μ.size aid) true) :
    MemResultRel.Strict (fun (s', _) (_, m') => MemRel μ s' m')
      (runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s)
      ((Mem.store m t (.val (blockPtr b addr base)) w al).map ((), ·)) := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have e1 : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s =
      runMemE (write_bytes (addr, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift,
      dvalue_to_memory_bytes]
    rw [hser]
    show runMemE _ s = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have e2 : Mem.store m t (.val (blockPtr b addr base)) w al =
      (do let _ ← m.check (blockPtr b addr base) t.storeSize al .write
          return m.writeBytes b (blockPtr b addr base).off.toNat (encode t w)) := by
    simp only [Mem.store, Mem.deref, hst, hadm]; rfl
  rw [e1, e2]
  have hl := hbr.length
  rw [LLVM2Lean.IR.length_encode] at hl
  have := write_core μ s m hmem addr aid b base hι (by omega) hoff.2 t.storeSize al vbs (encode t w)
    hl (LLVM2Lean.IR.length_encode t w) (fun i h1 h2 => hbr.get i h1 h2) (fun _ => hacc)
  rwa [if_neg (by omega)] at this
end Equiv.Ops

namespace Equiv.Ops
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] MemoryModelPrimitivesV
open LLVM2Lean.IR (Mem) in
open Vellvm.Semantics.LLVMEvents (Store) in
/-- **Zero-size `store`, where LLVM2Lean's `check` passes** (the companion of `store_agree`'s
`hpos`): when `t.storeSize = 0` (e.g. `{}`) and LLVM2Lean's access check succeeds, both sides
write nothing and return memories related by the same `μ` (unchanged on both sides). Where the
check fails (a freed, dead, out-of-bounds or null pointer), Vellvm still writes no byte while
LLVM2Lean gives UB: that is **D-0044**, outside this lemma.

`hι` and `hoff` are unused by the proof (no byte is written); they are kept so that the binders
match `store_agree`'s and a caller can dispatch on `t.storeSize` with the same arguments. -/
theorem store_agree_zero (μ : MemMap) (s : VState) (m : Mem) (hmem : MemRel μ s m)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (hz : t.storeSize = 0)
    (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w) (hadm : t.admits w = true)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (k : LLVM2Lean.IR.BlockMeta)
    (hck : m.check (blockPtr b addr base) 0 al .write = .ok k) :
    MemResultRel.Strict (fun (s', _) (_, m') => s' = s ∧ m' = m ∧ MemRel μ s' m')
      (runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s)
      ((Mem.store m t (.val (blockPtr b addr base)) w al).map ((), ·)) := by
  obtain ⟨vbs, c, hser, -, hbr⟩ := ser_ok μ.ι hv t hlay.1 hlay.2 hbv hst []
  have e1 : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) s =
      runMemE (write_bytes (addr, some [aid]) vbs) s := by
    simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift,
      dvalue_to_memory_bytes]
    rw [hser]
    show runMemE _ s = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hl := hbr.length
  rw [LLVM2Lean.IR.length_encode, hz] at hl
  have hv0 : vbs = [] := List.eq_nil_of_length_eq_zero hl
  have he : LLVM2Lean.IR.encode t w = [] :=
    List.eq_nil_of_length_eq_zero (by rw [LLVM2Lean.IR.length_encode, hz])
  have e2 : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m := by
    have hw0 : ∀ q : LLVM2Lean.IR.Ptr, m.writeBytes q.blk q.off.toNat [] = m := fun _ => rfl
    simp only [Mem.store, Mem.deref, hst, hadm, hz, he, hw0]
    show (do let _ ← m.check (blockPtr b addr base) 0 al .write; pure m) = _
    rw [hck]; rfl
  rw [e1, e2, hv0, runMemE_write_bytes s addr aid [] (fun i h => absurd h (Nat.not_lt_zero _))]
  simp only [setRange, setMem_memV]
  exact .val _ _ ⟨rfl, rfl, hmem⟩
end Equiv.Ops

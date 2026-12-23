import Equiv.Ops.AccBytesInduct
import Equiv.Whole.F6MemTypingAids
import Equiv.Whole.AidsDeep

/-!
# Deep allocation ids through Vellvm's serialiser and deserialiser

`F6MemTyping.ser_aids` needs `noBV`: `RelF3.dvAids` ignores the payload of a `DVALUE_B` leaf, which
can carry a pointer (`ser_aids_needs_noBV`). Over `AidsDeep.dvAidsDeep`, which counts those payload
ids, both directions hold with no premise:

* `ser_aidsDeep`: every allocation id carried by a byte of `dvalue_to_memory_bytes dt v ta` is in
  `dvAidsDeep v`.
* `deser_aidsDeep`: every `dvAidsDeep` id of `memory_bytes_to_dvalue dbs dt` is carried by a byte of
  `dbs`. The `DTYPE_B` reader keeps the pointer bits it reads (a pointer slice, `BYTE_Mixed` bits),
  and a packed vector's `bM` elements are slices of the bytes' bits.
* Rule 6: `ser_aidsDeep_inst` (the `ser_aids_needs_noBV` value: aid 7 is a deep id of the value and
  is carried by its byte) and `not_ser_aids_shallow` (the same statement over `dvAids` is false);
  `deser_aidsDeep_inst` (that byte read back at `DTYPE_B 8`: the reader keeps the pointer, aid 7 is
  a deep id of the value and is not a shallow one).
-/

namespace Equiv.Whole.F6MemTyping

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU
open Equiv.Whole.GlueF4 (mbAids mbitAids)
open Equiv.Whole.AidsDeep (bvAids dvAidsDeep)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false


/-! ## Bits and bytes -/

theorem mem_mbitAids {k : N} : ∀ {bits : List memory_bit}, k ∈ mbitAids bits →
    ∃ p i, Bit_ptr p i ∈ bits ∧ k ∈ (Equiv.Bridge.VPtr.aid? p).toList
  | [], h => by cases h
  | c :: cs, h => by
    cases c with
    | Bit_ptr p i =>
      simp only [mbitAids, List.mem_append] at h
      rcases h with h | h
      · exact ⟨p, i, List.mem_cons_self .., h⟩
      · obtain ⟨p', i', hm, hk⟩ := mem_mbitAids h
        exact ⟨p', i', List.mem_cons_of_mem _ hm, hk⟩
    | Bit_psn =>
      obtain ⟨p', i', hm, hk⟩ := mem_mbitAids (bits := cs) (by simpa [mbitAids] using h)
      exact ⟨p', i', List.mem_cons_of_mem _ hm, hk⟩
    | Bit_bit _ =>
      obtain ⟨p', i', hm, hk⟩ := mem_mbitAids (bits := cs) (by simpa [mbitAids] using h)
      exact ⟨p', i', List.mem_cons_of_mem _ hm, hk⟩

theorem mbitAids_of_mem {k : N} {p : Equiv.Bridge.VPtr} {i : N} :
    ∀ {bits : List memory_bit}, Bit_ptr p i ∈ bits → k ∈ (Equiv.Bridge.VPtr.aid? p).toList →
      k ∈ mbitAids bits
  | [], h, _ => by cases h
  | c :: cs, h, hk => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [mbitAids, List.mem_append]; exact .inl hk
    · have := mbitAids_of_mem h hk
      cases c <;> simp only [mbitAids, List.mem_append] <;> first | exact .inr this | exact this

theorem mbitAids_sub {k : N} {bits bits' : List memory_bit}
    (h : ∀ p i, Bit_ptr p i ∈ bits → Bit_ptr p i ∈ bits') (hk : k ∈ mbitAids bits) : k ∈ mbitAids bits' := by
  obtain ⟨p, i, hm, hk⟩ := mem_mbitAids hk
  exact mbitAids_of_mem (h p i hm) hk

theorem mem_bits_from {f : N → memory_bit} {n s : N} {c : memory_bit}
    (hc : c ∈ memory_bits_from f n s) : ∃ j, c = f j := by
  unfold memory_bits_from at hc
  rw [List.reverseAux_eq, List.append_nil, Equiv.Ops.rev_loop_acc_eq, List.append_nil,
    List.reverse_reverse] at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact ⟨_, rfl⟩

/-! ## Serialisation -/

/-- Every deep aid of `v` is in `S`. -/
def SerOkD (S : List N) (v : dvalue) : Prop := ∀ k ∈ dvAidsDeep v, k ∈ S

/-- `SerOkD`, for each element. -/
def SerOkDL (S : List N) (vs : List dvalue) : Prop := ∀ k ∈ dvAidsDeep.dvAidsDeepL vs, k ∈ S

/-- Every aid carried by a pointer bit of `bits` is in `S`. -/
def BitsIn (S : List N) (bits : List memory_bit) : Prop :=
  ∀ p i, Bit_ptr p i ∈ bits → ∀ k ∈ (Equiv.Bridge.VPtr.aid? p).toList, k ∈ S

theorem serOkDL_cons {S : List N} {v : dvalue} {vs : List dvalue} (h : SerOkDL S (v :: vs)) :
    SerOkD S v ∧ SerOkDL S vs := by
  simp only [SerOkDL, dvAidsDeep.dvAidsDeepL, List.mem_append] at h
  exact ⟨fun k hk => h k (.inl hk), fun k hk => h k (.inr hk)⟩

theorem serOkD_struct {S : List N} {p : Bool} {fs : List dvalue} (h : SerOkD S (DVALUE_Struct p fs)) :
    SerOkDL S fs := fun k hk => h k (by simpa [dvAidsDeep] using hk)

theorem serOkD_array {S : List N} {p : Bool} {es : List dvalue} (h : SerOkD S (DVALUE_Array p es)) :
    SerOkDL S es := fun k hk => h k (by simpa [dvAidsDeep] using hk)

theorem serOkDL_mem {S : List N} {v : dvalue} {vs : List dvalue} (h : SerOkDL S vs) (hv : v ∈ vs) :
    SerOkD S v := fun k hk => h k (Equiv.Whole.AidsDeep.mem_dvAidsDeepL_iff.2 ⟨v, hv, hk⟩)

/-- The bytes `memory_byte_of_dvalue_bv bv j` carry only `bv`'s aids. -/
theorem mbAids_of_bv {sz : positive} (bv : dvalue_bv sz) (j : N) :
    ∀ k ∈ mbAids (memory_byte_of_dvalue_bv bv j), k ∈ bvAids bv := by
  intro k hk
  cases bv with
  | BYTE_Pointer p _ => simpa [memory_byte_of_dvalue_bv, mbAids, bvAids] using hk
  | BYTE_I _ => simp [memory_byte_of_dvalue_bv, mbAids] at hk
  | BYTE_Mixed bits =>
    simp only [memory_byte_of_dvalue_bv, mbAids, bvAids] at hk ⊢
    refine mbitAids_sub (fun p i hm => ?_) hk
    rcases List.mem_append.1 hm with hm | hm
    · exact mem_of_mem_lu_drop (mem_of_mem_lu_take hm)
    · split at hm
      · have := List.eq_of_mem_replicate hm; cases this
      · cases hm

theorem aidsIn_baseD {S : List N} (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : SerOkD S (DVALUE_Base dv)) (h : AidsIn S acc) :
    AidsIn S (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, ∀ k ∈ mbAids (Equiv.Ops.baseGen dv j), k ∈ S := by
    intro j k hk
    cases dv with
    | DVALUE_Pointer a => exact hc k (by simpa [dvAidsDeep, Equiv.Ops.baseGen, mbAids] using hk)
    | DVALUE_B _ bv => exact hc k (by simpa [dvAidsDeep] using mbAids_of_bv bv j k hk)
    | DVALUE_Poison => rw [Equiv.Ops.baseGen, mbAids_poison] at hk; cases hk
    | DVALUE_None => rw [Equiv.Ops.baseGen, mbAids_poison] at hk; cases hk
    | _ => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv, mbAids] at hk
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine aidsIn_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem mbAids_of_bitsD {S : List N} {bits : List memory_bit} (h : BitsIn S bits) :
    ∀ k ∈ mbAids (memory_byte_of_bits bits), k ∈ S := by
  intro k hk
  unfold memory_byte_of_bits at hk
  split at hk
  · simp [mbAids] at hk
  · obtain ⟨p, i, hm, hk⟩ := mem_mbitAids (by simpa [mbAids] using hk)
    exact h p i hm k hk

theorem aidsIn_bitsD {S : List N} : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte},
    BitsIn S bits → AidsIn S acc → AidsIn S (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, _, h => h
  | n + 1, bits, acc, hb, h => by
    unfold acc_bits_to_memory_bytes
    refine aidsIn_bitsD n _ (fun p i hc => hb p i (mem_of_mem_lu_drop hc)) (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mbAids_of_bitsD (fun p i hc => hb p i (mem_of_mem_lu_take hc))
    · exact h x hx

theorem bitsIn_elt {S : List N} {m : positive} {e : dvalue} {bits : List memory_bit}
    (hn : SerOkD S e) (h : packed_elt_bits m e = raise_ret bits) : BitsIn S bits := by
  unfold packed_elt_bits at h
  split at h
  · cases h; intro p i hc
    obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
  · rename_i bv
    cases h; intro p i hc k hk
    cases bv with
    | BYTE_I _ => obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
    | BYTE_Pointer q _ =>
      obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
      exact hn k (by simpa [dvAidsDeep, bvAids] using hk)
    | BYTE_Mixed bs =>
      exact hn k (by simpa [dvAidsDeep, bvAids, dvalue_bv_to_memory_bits] using mbitAids_of_mem hc hk)
  · cases h; intro p i hc; cases List.eq_of_mem_replicate hc
  · cases h

theorem bitsIn_packed {S : List N} {m : positive} {es : List dvalue} {bss : List (List memory_bit)}
    (hn : SerOkDL S es)
    (h : Vellvm.Utils.ListUtil.map_monad (packed_elt_bits m) es = raise_ret bss) (pad : List memory_bit)
    (hp : BitsIn S pad) : BitsIn S (List.flatten bss ++ pad) := by
  intro p i hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨bits, hb, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨e, he, hbe⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ es bss h bits hb
    exact bitsIn_elt (serOkDL_mem hn he) hbe p i hc
  · exact hp p i hc

theorem acc_aidsInD (S : List N) : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    SerOkD S dv → AidsIn S acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      AidsIn S r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => SerOkDL S fs → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → AidsIn S r.2)
    (motive2 := fun dt dv o ta acc => SerOkD S dv → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AidsIn S r.2)
    (motive3 := fun ta vec dt es o acc => SerOkDL S es → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → AidsIn S r.2)
    (motive4 := fun ta dt ep es o acc => SerOkDL S es → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop ta dt ep es o acc = raise_ret r →
        AidsIn S r.2)
    ?s0 ?s1 ?s2 ?b0 ?b1 ?st0 ?st1 ?st2 ?ar0 ?ar1 ?ar2 ?ar3 ?ex ?l0 ?l1 dt dv o ta acc
  case s0 =>
    intro ta pad o acc o1 acc1 hp _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1] at h
    simp only [hp] at h
    cases h
    exact aidsIn_padding _ _ (by simpa [hp] using aidsIn_padding o pad ha)
  case s1 =>
    intro ta pad o acc f fs dt dts a o1 acc1 hp ihf ihs hc ha r h
    obtain ⟨hcf, hcs⟩ := serOkDL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    simp only at h
    generalize hX : (accumulate_padding o _ acc) = X at h
    have hXa : AidsIn S X.2 := by rw [← hX]; exact aidsIn_padding _ _ ha
    have hX' : X = (o1, acc1) := hX.symm.trans hp
    subst hX'
    refine aidsIn_bind (fun b hb r' h' => ?_) h
    have hb := ihf hcf hXa b hb
    exact ihs _ _ hcs (aidsIn_padding_bytes _ _ hb) r' h'
  case b0 =>
    intro o ta acc dtb dv o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := aidsIn_baseD dtb dv o hc ha
    rw [hb] at this
    exact aidsIn_padding _ _ this
  case b1 =>
    intro dv o ta acc dtb hne hc ha r h
    cases dv with
    | DVALUE_Base b => exact (hne b rfl).elim
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case st0 =>
    intro o ta acc p dts p' fs pad ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only at h
    exact ih (serOkD_struct hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := aidsIn_padding_bytes (S := S) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
    rw [hb] at this
    exact aidsIn_padding _ _ this
  case st2 =>
    intro dv o ta acc p dts h1 h2 hc ha r h
    cases dv with
    | DVALUE_Struct p' fs => exact (h1 p' fs rfl).elim
    | DVALUE_Base b =>
      cases b <;> first | exact (h2 rfl).elim | (rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h)
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case ar0 =>
    intro o ta acc vec sz et v es fst m hpk hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    refine aidsIn_bind (fun b hb r' h' => ?_) h
    cases h'
    refine aidsIn_padding _ _ (aidsIn_bitsD _ _ ?_ ha)
    refine bitsIn_packed (serOkD_array hc) hb _ ?_
    intro p i hc'
    have := List.eq_of_mem_replicate hc'; cases this
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (serOkD_array hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := aidsIn_padding_bytes (S := S) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
    rw [hb] at this
    exact aidsIn_padding _ _ this
  case ar3 =>
    intro dv o ta acc vec sz et h1 h2 hc ha r h
    cases dv with
    | DVALUE_Array v es => exact (h1 v es rfl).elim
    | DVALUE_Base b =>
      cases b <;> first | exact (h2 rfl).elim | (rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h)
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case ex =>
    intro ta vec dt es o acc ep ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes.eq_def] at h
    exact ih hc ha r h
  case l0 =>
    intro ta dt ep o acc _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    cases h
    exact aidsIn_padding _ _ ha
  case l1 =>
    intro ta dt ep o acc e es ihe ihs hc ha r h
    obtain ⟨hce, hcs⟩ := serOkDL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    simp only at h
    refine aidsIn_bind (fun b hb r' h' => ?_) h
    exact ihs _ _ hcs (aidsIn_padding_bytes _ _ (ihe hce ha b hb)) r' h'
  case s2 =>
    intro ta pad fs dts o acc h1 h2 hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    split at h
    · exact (h1 rfl rfl).elim
    · exact (h2 _ _ _ _ rfl rfl).elim
    · cases h


/-- **(2), deep**: every allocation id carried by a byte of Vellvm's serialisation of `v` (at any
type and tail alignment) is a deep id of `v`. No `noBV` premise. -/
theorem ser_aidsDeep {dt : dtyp} {v : dvalue} {ta : Option N} {bs : List memory_byte}
    (h : dvalue_to_memory_bytes dt v ta = raise_ret bs) :
    ∀ mb ∈ bs, ∀ k ∈ mbAids mb, k ∈ dvAidsDeep v := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 ta [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_aidsInD (dvAidsDeep v) dt v 0 ta [] (fun _ h => h) (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h


/-! ## Deserialisation -/

open Equiv.Whole.RelF4 (eou_bind_ret)

theorem mem_rev_loop {f : N → memory_bit} {n s : N} {c : memory_bit}
    (hc : c ∈ List.reverseAux (Vellvm.Utils.ListUtil.N.rev_loop_acc f n s []) []) : ∃ j, c = f j :=
  mem_bits_from hc

/-- A pointer bit of a byte's bits carries an aid of the byte. -/
theorem byteBits_aids {mb : memory_byte} {p : Equiv.Bridge.VPtr} {i : N}
    (h : Bit_ptr p i ∈ memory_byte_to_memory_bits mb) :
    ∀ k ∈ (Equiv.Bridge.VPtr.aid? p).toList, k ∈ mbAids mb := by
  intro k hk
  cases mb with
  | BYTE_Pointer q idx =>
    unfold memory_byte_to_memory_bits at h
    obtain ⟨j, hj⟩ := mem_rev_loop h
    cases hj; simpa [mbAids] using hk
  | BYTE_I x =>
    unfold memory_byte_to_memory_bits at h
    obtain ⟨j, hj⟩ := mem_rev_loop h
    cases hj
  | BYTE_Mixed bits => exact mbitAids_of_mem h hk

/-- A pointer bit read by `get_bits_of_memory_byte_list` is in the accumulator or a byte's bits. -/
theorem getBits_ptr {p : Equiv.Bridge.VPtr} {i : N} : ∀ (n : N) (dbs : List memory_byte) (acc : List memory_bit),
    Bit_ptr p i ∈ get_bits_of_memory_byte_list n dbs acc →
      Bit_ptr p i ∈ acc ∨ ∃ mb ∈ dbs, Bit_ptr p i ∈ memory_byte_to_memory_bits mb
  | n, [], acc, h => by
    unfold get_bits_of_memory_byte_list at h
    split at h
    · exact .inl h
    · rw [Equiv.Ops.rev_loop_acc_eq] at h
      rcases List.mem_append.1 h with h | h
      · simp at h
      · exact .inl h
  | n, b :: bs, acc, h => by
    unfold get_bits_of_memory_byte_list at h
    simp only at h
    split at h
    · rw [List.reverseAux_eq] at h
      rcases List.mem_append.1 h with h | h
      · exact .inr ⟨b, List.mem_cons_self .., mem_of_mem_lu_take (List.mem_reverse.1 h)⟩
      · exact .inl h
    · rcases getBits_ptr _ bs _ h with h | h
      · rw [List.reverseAux_eq] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr ⟨b, List.mem_cons_self .., List.mem_reverse.1 h⟩
        · exact .inl h
      · obtain ⟨mb, hm, h⟩ := h; exact .inr ⟨mb, List.mem_cons_of_mem _ hm, h⟩

/-- The pointer of a pointer slice is carried by its first byte. -/
theorem slice_aid {dbs : List memory_byte} {p : Equiv.Bridge.VPtr} {k' : N}
    (h : memory_bytes_to_pointer_slice dbs = some (p, k')) :
    ∀ k ∈ (Equiv.Bridge.VPtr.aid? p).toList, ∃ mb ∈ dbs, k ∈ mbAids mb := by
  unfold memory_bytes_to_pointer_slice at h
  split at h
  · split at h
    · cases h; intro k hk; exact ⟨_, List.mem_cons_self .., by simpa [mbAids] using hk⟩
    · cases h
  · simp only at h
    split at h
    · cases h; intro k hk
      exact ⟨_, List.mem_cons_self .., by simp only [mbAids, mbitAids, List.mem_append]; exact .inl hk⟩
    · cases h
  · cases h

/-- The bits value read from `dbs` carries only aids of `dbs`. -/
theorem bitsValue_aids (sz : positive) (dbs : List memory_byte) :
    ∀ k ∈ bvAids (memory_bytes_to_bits_value sz dbs), ∃ mb ∈ dbs, k ∈ mbAids mb := by
  intro k hk
  unfold memory_bytes_to_bits_value at hk
  simp only at hk
  split at hk
  · obtain ⟨p, i, hm, hk⟩ := mem_mbitAids (by simpa [bvAids] using hk)
    rw [List.mem_reverse] at hm
    rcases getBits_ptr _ _ _ hm with hm | ⟨mb, hmb, hm⟩
    · cases hm
    · exact ⟨mb, hmb, byteBits_aids hm k hk⟩
  · split at hk <;> simp [bvAids] at hk

theorem byteValue_aids {sz : positive} {dbs : List memory_byte} {bv : dvalue_bv sz}
    (h : memory_bytes_to_byte_value sz dbs = raise_ret bv) :
    ∀ k ∈ bvAids bv, ∃ mb ∈ dbs, k ∈ mbAids mb := by
  unfold memory_bytes_to_byte_value at h
  split at h
  · rename_i p k' hs
    split at h
    · cases h; intro k hk; exact slice_aid hs k (by simpa [bvAids] using hk)
    · cases h; exact bitsValue_aids sz dbs
  · cases h; exact bitsValue_aids sz dbs

/-- Only `DTYPE_B` deserialises to a `DVALUE_B`. -/
theorem base_not_B {dbs : List memory_byte} {b : dtyp_base} {x : dvalue_base}
    (hb : ∀ sz, b ≠ DTYPE_B sz) (h : memory_bytes_to_dvalue_base dbs b = raise_ret x) :
    ∀ sz bv, x ≠ DVALUE_B sz bv := by
  intro sz bv hp
  subst hp
  cases b with
  | DTYPE_B sz => exact hb sz rfl
  | DTYPE_FP fp =>
    cases fp <;> simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h <;>
      first
      | cases h
      | (obtain ⟨y, -, hy⟩ := eou_bind_ret h; cases y <;> cases hy)
  | DTYPE_Iptr =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    obtain ⟨y, -, hy⟩ := eou_bind_ret h
    cases y with
    | none => cases hy
    | some z => obtain ⟨a, ha⟩ := eou_map_ret hy; cases ha
  | _ =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    first
    | cases h
    | (obtain ⟨y, -, hy⟩ := eou_bind_ret h; cases y <;> cases hy)

theorem deep_base_nil {x : dvalue_base} (h1 : ∀ p, x ≠ DVALUE_Pointer p)
    (h2 : ∀ sz bv, x ≠ DVALUE_B sz bv) : dvAidsDeep (DVALUE_Base x) = [] := by
  cases x <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _)

/-- A base value read from `dbs` carries only aids of `dbs`. -/
theorem base_deep {dbs : List memory_byte} {b : dtyp_base} {x : dvalue_base}
    (h : memory_bytes_to_dvalue_base dbs b = raise_ret x) : FromBytes dbs (dvAidsDeep (DVALUE_Base x)) := by
  cases b with
  | DTYPE_Pointer =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    obtain ⟨y, hy, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h; exact fromBytes_nil _
    | some p => cases h; exact ptr_aid hy
  | DTYPE_B sz =>
    simp only [memory_bytes_to_dvalue_base] at h
    split at h
    · cases h; exact fromBytes_nil _
    · obtain ⟨bv, hbv, hy⟩ := eou_bind_ret h
      split at hy
      · cases hy; exact fromBytes_nil _
      · cases hy; exact byteValue_aids hbv
  | _ =>
    rw [deep_base_nil (base_not_ptr (by simp) h) (base_not_B (by simp) h)]
    exact fromBytes_nil _

/-- The elements of an unpacked vector carry only aids of its bits' pointer bits. -/
theorem packed_deep {tb : dtyp_base} {m : positive} {e : dvalue} {k : N} :
    ∀ (n : Nat) (bits : List memory_bit), e ∈ packed_bits_to_elts tb m n bits → k ∈ dvAidsDeep e →
      ∃ p i, Bit_ptr p i ∈ bits ∧ k ∈ (Equiv.Bridge.VPtr.aid? p).toList
  | 0, _, h, _ => by simp [packed_bits_to_elts] at h
  | n + 1, bits, h, hk => by
    rw [packed_bits_to_elts] at h
    rcases List.mem_cons.1 h with rfl | h
    · unfold packed_bits_to_dvalue at hk
      split at hk
      · split at hk
        · simp [dvAidsDeep] at hk
        · split at hk
          · simp [dvAidsDeep, bvAids] at hk
          · obtain ⟨p, i, hm, hk⟩ := mem_mbitAids (by simpa [dvAidsDeep, bvAids] using hk)
            exact ⟨p, i, mem_of_mem_lu_take hm, hk⟩
      · split at hk <;> simp [dvAidsDeep] at hk
    · obtain ⟨p, i, hm, hk⟩ := packed_deep n _ h hk
      exact ⟨p, i, mem_of_mem_lu_drop hm, hk⟩

theorem fromBytesD_canon {dbs : List memory_byte} {dt : dtyp} {vs : List dvalue}
    (h : FromBytes dbs (dvAidsDeep.dvAidsDeepL vs)) : FromBytes dbs (dvAidsDeep (canonicalize_agg dt vs)) :=
  fun k hk => by
    obtain ⟨v, hv, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact h k (Equiv.Whole.AidsDeep.mem_dvAidsDeepL_iff.2 ⟨v, hv, hk⟩)

theorem fromBytesD_cons {dbs : List memory_byte} {v : dvalue} {vs : List dvalue}
    (h1 : FromBytes dbs (dvAidsDeep v)) (h2 : FromBytes dbs (dvAidsDeep.dvAidsDeepL vs)) :
    FromBytes dbs (dvAidsDeep.dvAidsDeepL (v :: vs)) := fun k hk => by
  simp only [dvAidsDeep.dvAidsDeepL, List.mem_append] at hk
  rcases hk with hk | hk
  · exact h1 k hk
  · exact h2 k hk

theorem deser_aidsD_gen : ∀ (dbs : List memory_byte) (dt : dtyp) (v : dvalue),
    memory_bytes_to_dvalue dbs dt = raise_ret v → FromBytes dbs (dvAidsDeep v) := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs →
        FromBytes dbs (dvAidsDeep.dvAidsDeepL vs))
    (motive3 := fun np s t n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs →
        FromBytes dbs (dvAidsDeep.dvAidsDeepL vs))
    (motive4 := fun np s t ssz n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs →
        FromBytes dbs (dvAidsDeep.dvAidsDeepL vs))
  with
  | case1 =>
    rename_i h; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h; cases h
    exact fromBytes_nil _
  | case2 np pad off dbs dt dts _ _ _ _ _ _ ihf ihr =>
    rename_i vs h
    rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    refine fromBytesD_cons ?_ (fromBytes_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_drop h))
      (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.AidsDeep.deep_poison]; exact fromBytes_nil _
    · exact fromBytes_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_take h)) (ihf f hf)
  | case3 dbs b =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      exact fromBytes_mono (fun _ h => mem_of_mem_lu_take h) (base_deep hb)
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.AidsDeep.deep_poison]; exact fromBytes_nil _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h
    intro k hk
    obtain ⟨e, he, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    obtain ⟨p, i, hm, hk⟩ := packed_deep _ _ he hk
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hm
    rcases getBits_ptr _ _ _ hm with hm | ⟨mb, hmb, hm⟩
    · cases hm
    · exact ⟨mb, hmb, byteBits_aids hm k hk⟩
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact fromBytesD_canon (ih es hes)
  | case7 dbs pk fs off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.AidsDeep.deep_poison]; exact fromBytes_nil _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact fromBytesD_canon (ih es hl)
    | _ => rw [hl] at h; cases h
  | case9 np st t n off dbs _ ih =>
    rename_i vs h
    exact ih vs (by unfold memory_bytes_to_dvalue.array_elts_to_dvalue at h; exact h)
  | case10 =>
    rename_i h; rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h; cases h
    exact fromBytes_nil _
  | case11 np st t ssz off dbs n ihe ihr =>
    rename_i vs h
    rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    refine fromBytesD_cons ?_ (fromBytes_mono (fun _ h => mem_of_mem_lu_drop h) (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.AidsDeep.deep_poison]; exact fromBytes_nil _
    · exact fromBytes_mono (fun _ h => mem_of_mem_lu_take h) (ihe f hf)


/-- **(3), deep**: every deep id of a deserialised value is carried by a byte read. -/
theorem deser_aidsDeep {dbs : List memory_byte} {dt : dtyp} {v : dvalue}
    (h : memory_bytes_to_dvalue dbs dt = raise_ret v) :
    ∀ k ∈ dvAidsDeep v, ∃ mb ∈ dbs, k ∈ mbAids mb :=
  deser_aidsD_gen dbs dt v h

/-! ## Rule 6 -/

/-- Instance: the value of `ser_aids_needs_noBV` (a `DVALUE_B 8` pointer chunk of aid 7). Aid 7 is a
deep id of the value, and its byte carries it, as `ser_aidsDeep` says. -/
theorem ser_aidsDeep_inst :
    ∃ (v : dvalue) (bs : List memory_byte), dvalue_to_memory_bytes (DTYPE_Base (DTYPE_B 8)) v none = raise_ret bs ∧
      N.ofNat 7 ∈ dvAidsDeep v ∧ ∃ mb ∈ bs, N.ofNat 7 ∈ mbAids mb := by
  obtain ⟨v, bs, h, -, mb, hmb, hk⟩ := ser_aids_needs_noBV
  exact ⟨v, bs, h, ser_aidsDeep h mb hmb _ hk, mb, hmb, hk⟩

/-- Mutation: the same statement over the shallow `RelF3.dvAids` is false, so `dvAidsDeep` is
needed without `noBV`. -/
theorem not_ser_aids_shallow :
    ¬ ∀ (dt : dtyp) (v : dvalue) (ta : Option N) (bs : List memory_byte),
      dvalue_to_memory_bytes dt v ta = raise_ret bs → ∀ mb ∈ bs, ∀ k ∈ mbAids mb, k ∈ Equiv.Whole.RelF3.dvAids v := by
  intro hall
  obtain ⟨v, bs, h, hnil, mb, hmb, hk⟩ := ser_aids_needs_noBV
  have := hall _ v none bs h mb hmb _ hk
  rw [hnil] at this; cases this

/-- Instance of `deser_aidsDeep`: reading back the byte of
`ser_aids_needs_noBV` at `DTYPE_B 8` gives the `DVALUE_B 8` pointer chunk of aid 7. The `DTYPE_B`
reader keeps the pointer, so 7 is a deep id of the value, carried by the byte read, and it is not a
shallow `RelF3.dvAids` id. -/
theorem deser_aidsDeep_inst :
    ∃ (mb : memory_byte) (v : dvalue), memory_bytes_to_dvalue [mb] (DTYPE_Base (DTYPE_B 8)) = raise_ret v ∧
      N.ofNat 7 ∈ dvAidsDeep v ∧ (∃ mb' ∈ [mb], N.ofNat 7 ∈ mbAids mb') ∧
      Equiv.Whole.RelF3.dvAids v = [] := by
  have hs : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base (DTYPE_B 8)) = 1 := by
    decide +kernel
  have hr : memory_bytes_to_dvalue
      [memory_byte_of_dvalue_bv (BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0 : dvalue_bv 8) 0]
      (DTYPE_Base (DTYPE_B 8)) =
      raise_ret (DVALUE_Base (DVALUE_B 8 (BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0))) := by
    simp only [memory_bytes_to_dvalue, memory_bytes_to_dvalue_base, hs]
    rfl
  have h7 : N.ofNat 7 ∈ dvAidsDeep (DVALUE_Base (DVALUE_B 8 (BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0))) := by
    simp [dvAidsDeep, bvAids, Equiv.Bridge.VPtr.aid?]
  exact ⟨_, _, hr, h7, deser_aidsDeep hr _ h7, rfl⟩

end Equiv.Whole.F6MemTyping

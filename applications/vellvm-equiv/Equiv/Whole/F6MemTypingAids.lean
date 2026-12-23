import Equiv.Ops.AccBytesInduct
import Equiv.Whole.F6MemTypingSer

/-!
# Allocation ids through Vellvm's serialiser and deserialiser

* `ser_aids`: every allocation id carried by a byte of `dvalue_to_memory_bytes dt v ta` is in
  `dvAids v`, if `v` has no `DVALUE_B` leaf (`F6Typing.noBV`). Without `noBV` it is false: a
  `DVALUE_B 64 (BYTE_Pointer p 0)` leaf has no `dvAids` but serialises to `BYTE_Pointer p _` bytes
  (`memory_byte_of_dvalue_bv`); `ser_aids_needs_noBV` is that control.
* `deser_aids`: every allocation id of `memory_bytes_to_dvalue dbs dt` is carried by a byte of `dbs`
  (`GlueF4.mbAids`). No premise: a `DVALUE_B` result has no `dvAids`, an address-built pointer has
  `nil_prov`, and any other pointer is the one of `dbs`'s first byte.
-/

namespace Equiv.Whole.F6MemTyping

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.GlueF4 (mbAids mbitAids)
open Equiv.Whole.RelF3 (dvAids)

/-! ## Serialisation -/

/-- Every aid carried by a byte of `bs` is in `S`. -/
def AidsIn (S : List N) (bs : List memory_byte) : Prop := ∀ b ∈ bs, ∀ k ∈ mbAids b, k ∈ S

/-- No `DVALUE_B` leaf, and every aid of `v` is in `S`. -/
def SerOk (S : List N) (v : dvalue) : Prop := F6Typing.noBV v = true ∧ ∀ k ∈ dvAids v, k ∈ S

/-- `SerOk`, for each element. -/
def SerOkL (S : List N) (vs : List dvalue) : Prop :=
  F6Typing.noBVL vs = true ∧ ∀ k ∈ dvAids.dvAidsL vs, k ∈ S

/-- No bit of `bits` is a pointer bit. -/
def NoPtrBits (bits : List memory_bit) : Prop := ∀ c ∈ bits, ∀ p i, c ≠ Bit_ptr p i

theorem serOkL_cons {S : List N} {v : dvalue} {vs : List dvalue} (h : SerOkL S (v :: vs)) :
    SerOk S v ∧ SerOkL S vs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBVL, Bool.and_eq_true] at h1
  simp only [dvAids.dvAidsL, List.mem_append] at h2
  exact ⟨⟨h1.1, fun k hk => h2 k (.inl hk)⟩, ⟨h1.2, fun k hk => h2 k (.inr hk)⟩⟩

theorem serOk_struct {S : List N} {p : Bool} {fs : List dvalue} (h : SerOk S (DVALUE_Struct p fs)) :
    SerOkL S fs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV] at h1
  exact ⟨h1, fun k hk => h2 k (by simpa [dvAids] using hk)⟩

theorem serOk_array {S : List N} {p : Bool} {es : List dvalue} (h : SerOk S (DVALUE_Array p es)) :
    SerOkL S es := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV] at h1
  exact ⟨h1, fun k hk => h2 k (by simpa [dvAids] using hk)⟩

theorem noBVL_mem {v : dvalue} : ∀ {vs : List dvalue}, F6Typing.noBVL vs = true → v ∈ vs →
    F6Typing.noBV v = true
  | [], _, h => by cases h
  | w :: ws, hn, hm => by
    simp only [F6Typing.noBVL, Bool.and_eq_true] at hn
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hn.1
    · exact noBVL_mem hn.2 hm

theorem aidsIn_append {S : List N} {a b : List memory_byte} (ha : AidsIn S a) (hb : AidsIn S b) :
    AidsIn S (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem mbAids_poison : mbAids poison_memory_byte = [] := by
  simp [poison_memory_byte, mbAids, List.replicate, mbitAids]

theorem aidsIn_poison {S : List N} (n : N) {acc : List memory_byte} (h : AidsIn S acc) :
    AidsIn S (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine aidsIn_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx, mbAids_poison]; intro k hk; cases hk

theorem aidsIn_padding {S : List N} (o : N) (a : Option N) {acc : List memory_byte} (h : AidsIn S acc) :
    AidsIn S (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact aidsIn_poison _ h

theorem aidsIn_padding_bytes {S : List N} (o n : N) {acc : List memory_byte} (h : AidsIn S acc) :
    AidsIn S (accumulate_padding_bytes o n acc).2 := aidsIn_poison _ h

theorem aidsIn_base {S : List N} (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : SerOk S (DVALUE_Base dv)) (h : AidsIn S acc) :
    AidsIn S (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, ∀ k ∈ mbAids (Equiv.Ops.baseGen dv j), k ∈ S := by
    intro j k hk
    obtain ⟨h1, h2⟩ := hc
    cases dv with
    | DVALUE_Pointer a => exact h2 k (by simpa [dvAids, Equiv.Ops.baseGen, mbAids] using hk)
    | DVALUE_B _ _ => simp [F6Typing.noBV] at h1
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

theorem mbAids_of_bits {bits : List memory_bit} (h : NoPtrBits bits) :
    mbAids (memory_byte_of_bits bits) = [] := by
  unfold memory_byte_of_bits
  split
  · rfl
  · exact Equiv.Whole.RelF4.mbitAids_nil bits h

theorem aidsIn_bits {S : List N} : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte},
    NoPtrBits bits → AidsIn S acc → AidsIn S (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, _, h => h
  | n + 1, bits, acc, hb, h => by
    unfold acc_bits_to_memory_bytes
    refine aidsIn_bits n _ (fun c hc => hb c ?_) (fun x hx => ?_)
    · rw [Equiv.Ops.lu_drop] at hc; exact List.mem_of_mem_drop hc
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [mbAids_of_bits (fun c hc => hb c (by rw [Equiv.Ops.lu_take] at hc; exact List.mem_of_mem_take hc))]
        intro k hk; cases hk
      · exact h x hx

theorem noPtrBits_from (f : N → memory_bit) (hf : ∀ j, ∀ p i, f j ≠ Bit_ptr p i) (n s : N) :
    NoPtrBits (memory_bits_from f n s) := by
  intro c hc
  unfold memory_bits_from at hc
  rw [List.reverseAux_eq, List.append_nil, Equiv.Ops.rev_loop_acc_eq, List.append_nil,
    List.reverse_reverse] at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact hf _

theorem noPtrBits_elt {m : positive} {e : dvalue} {bits : List memory_bit}
    (hn : F6Typing.noBV e = true) (h : packed_elt_bits m e = raise_ret bits) : NoPtrBits bits := by
  unfold packed_elt_bits at h
  split at h
  · cases h; exact noPtrBits_from _ (fun _ _ _ e => by cases e) _ _
  · simp [F6Typing.noBV] at hn
  · cases h; intro c hc; rw [List.eq_of_mem_replicate hc]; intro _ _ e; cases e
  · cases h

theorem aidsIn_bind {S : List N} {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → AidsIn S r.2)
    (h : (bind c k : EOU _) = raise_ret r) : AidsIn S r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

theorem noPtrBits_packed {m : positive} {es : List dvalue} {bss : List (List memory_bit)}
    (hn : F6Typing.noBVL es = true)
    (h : Vellvm.Utils.ListUtil.map_monad (packed_elt_bits m) es = raise_ret bss) (pad : List memory_bit)
    (hp : NoPtrBits pad) : NoPtrBits (List.flatten bss ++ pad) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨bits, hb, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨e, he, hbe⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ es bss h bits hb
    exact noPtrBits_elt (noBVL_mem hn he) hbe c hc
  · exact hp c hc

/-- **Serialising a value appends only bytes whose aids are the value's** (the accumulator form, by
the function's own induction principle; `acc_allNP`'s skeleton). -/
theorem acc_aidsIn (S : List N) : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    SerOk S dv → AidsIn S acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      AidsIn S r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => SerOkL S fs → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → AidsIn S r.2)
    (motive2 := fun dt dv o ta acc => SerOk S dv → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AidsIn S r.2)
    (motive3 := fun ta vec dt es o acc => SerOkL S es → AidsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → AidsIn S r.2)
    (motive4 := fun ta dt ep es o acc => SerOkL S es → AidsIn S acc → ∀ r,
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
    obtain ⟨hcf, hcs⟩ := serOkL_cons hc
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
    have := aidsIn_base dtb dv o hc ha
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
    exact ih (serOk_struct hc) ha r h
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
    refine aidsIn_padding _ _ (aidsIn_bits _ _ ?_ ha)
    refine noPtrBits_packed (serOk_array hc).1 hb _ ?_
    intro c hc' p i e
    rw [List.eq_of_mem_replicate hc'] at e; cases e
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (serOk_array hc) ha r h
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
    obtain ⟨hce, hcs⟩ := serOkL_cons hc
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

/-- **(2) The aids of a serialised value are the value's**: every allocation id carried by a byte of
Vellvm's serialisation of `v` (at any type, any tail alignment) is in `dvAids v`, when `v` has no
`DVALUE_B` leaf. -/
theorem ser_aids {dt : dtyp} {v : dvalue} {ta : Option N} {bs : List memory_byte}
    (hn : F6Typing.noBV v = true) (h : dvalue_to_memory_bytes dt v ta = raise_ret bs) :
    ∀ mb ∈ bs, ∀ k ∈ mbAids mb, k ∈ dvAids v := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 ta [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_aidsIn (dvAids v) dt v 0 ta [] ⟨hn, fun _ h => h⟩ (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

/-- **`noBV` is needed in `ser_aids`**: a `DVALUE_B` leaf holding a pointer chunk has no `dvAids`,
but its serialisation carries the pointer's aid. -/
theorem ser_aids_needs_noBV :
    ∃ (v : dvalue) (bs : List memory_byte), dvalue_to_memory_bytes (DTYPE_Base (DTYPE_B 8)) v none = raise_ret bs ∧
      dvAids v = [] ∧ ∃ mb ∈ bs, N.ofNat 7 ∈ mbAids mb := by
  let bv : dvalue_bv 8 := BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0
  have hs : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base (DTYPE_B 8)) = 1 := by decide +kernel
  refine ⟨DVALUE_Base (DVALUE_B 8 bv), [memory_byte_of_dvalue_bv bv 0], ?_, rfl, _,
    List.mem_singleton_self _, ?_⟩
  · simp only [dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h, acc_memory_bytes_of_dvalue_base,
      accumulate_padding, hs]
    rfl
  · simp [bv, memory_byte_of_dvalue_bv, mbAids, Equiv.Bridge.VPtr.aid?]

/-! ## Deserialisation -/

open Equiv.Whole.RelF4 (eou_bind_ret)

/-- An address-built pointer (`memory_bytes_to_address_ptr`) has `nil_prov`, so no aid. -/
theorem addr_ptr_aid {dbs : List memory_byte} {p : Equiv.Bridge.VPtr}
    (h : memory_bytes_to_address_ptr dbs = raise_ret (some p)) : Equiv.Bridge.VPtr.aid? p = none := by
  unfold memory_bytes_to_address_ptr at h
  simp only [bind] at h
  obtain ⟨y, -, h⟩ := eou_bind_ret h
  cases y with
  | none => cases h
  | some zs =>
    simp only at h
    simp [Functor.map] at h
    revert h
    cases hi : (Vellvm.Semantics.Interfaces.Pointer.int_to_ptr (concat_bytes_Z zs)
        Vellvm.Semantics.Interfaces.Provenance.nil_prov : EOU Equiv.Bridge.VPtr) with
    | raise_ret q =>
      intro h
      simp at h
      subst h
      simp only [Vellvm.Semantics.Interfaces.Pointer.int_to_ptr, bind] at hi
      revert hi
      cases Vellvm.Semantics.Interfaces.IPtr.from_Z (concat_bytes_Z zs) <;> intro hi <;> cases hi
      rfl
    | _ => intro h; simp at h

/-- The aid of a pointer read by `memory_bytes_to_pointer` is carried by the first byte. -/
theorem ptr_aid {dbs : List memory_byte} {p : Equiv.Bridge.VPtr}
    (h : memory_bytes_to_pointer dbs = raise_ret (some p)) :
    ∀ k ∈ (Equiv.Bridge.VPtr.aid? p).toList, ∃ mb ∈ dbs, k ∈ mbAids mb := by
  intro k hk
  have addr : memory_bytes_to_address_ptr dbs = raise_ret (some p) → False := fun h' => by
    rw [addr_ptr_aid h'] at hk; cases hk
  unfold memory_bytes_to_pointer at h
  split at h
  · rename_i q i rest
    simp only [bind] at h
    obtain ⟨y, -, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h
    | some v =>
      cases v with
      | true => cases h; exact ⟨_, List.mem_cons_self .., by simpa [mbAids] using hk⟩
      | false => exact (addr h).elim
  · rename_i q i bs rest
    simp only [bind] at h
    obtain ⟨y, -, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h
    | some v =>
      cases v with
      | true =>
        cases h
        exact ⟨_, List.mem_cons_self .., by simp [mbAids, mbitAids]; exact .inl (by simpa using hk)⟩
      | false => exact (addr h).elim
  · exact (addr h).elim

theorem eou_map_ret {A B : Type} {f : A → B} {c : EOU A} {y : B} (h : f <$> c = raise_ret y) :
    ∃ a, y = f a := by
  cases c <;> simp [Functor.map] at h
  · exact ⟨_, h.symm⟩

/-- Only `DTYPE_Pointer` deserialises to a pointer. -/
theorem base_not_ptr {dbs : List memory_byte} {b : dtyp_base} {x : dvalue_base}
    (hb : b ≠ DTYPE_Pointer) (h : memory_bytes_to_dvalue_base dbs b = raise_ret x) :
    ∀ p, x ≠ DVALUE_Pointer p := by
  intro p hp
  subst hp
  cases b with
  | DTYPE_Pointer => exact hb rfl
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
  | DTYPE_B sz =>
    simp only [memory_bytes_to_dvalue_base] at h
    split at h
    · cases h
    · obtain ⟨y, -, hy⟩ := eou_bind_ret h
      split at hy <;> cases hy
  | _ =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    first
    | cases h
    | (obtain ⟨y, -, hy⟩ := eou_bind_ret h; cases y <;> cases hy)

/-- Every aid in `ks` is carried by a byte of `dbs`. -/
def FromBytes (dbs : List memory_byte) (ks : List N) : Prop := ∀ k ∈ ks, ∃ mb ∈ dbs, k ∈ mbAids mb

theorem fromBytes_mono {dbs dbs' : List memory_byte} {ks : List N} (hs : ∀ mb ∈ dbs, mb ∈ dbs')
    (h : FromBytes dbs ks) : FromBytes dbs' ks := fun k hk => by
  obtain ⟨mb, hm, hk⟩ := h k hk; exact ⟨mb, hs mb hm, hk⟩

theorem mem_of_mem_lu_take {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.take n l) : a ∈ l := by
  rw [Equiv.Ops.lu_take] at h; exact List.mem_of_mem_take h

theorem mem_of_mem_lu_drop {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.drop n l) : a ∈ l := by
  rw [Equiv.Ops.lu_drop] at h; exact List.mem_of_mem_drop h

theorem fromBytes_nil (dbs : List memory_byte) : FromBytes dbs [] := fun _ h => by cases h

theorem fromBytes_canon {dbs : List memory_byte} {dt : dtyp} {vs : List dvalue}
    (h : FromBytes dbs (dvAids.dvAidsL vs)) : FromBytes dbs (dvAids (canonicalize_agg dt vs)) :=
  fun k hk => h k (Equiv.Whole.RelF4.mem_dvAidsL_iff.2 (Equiv.Whole.RelF4.aid_canon hk))

theorem fromBytes_cons {dbs : List memory_byte} {v : dvalue} {vs : List dvalue}
    (h1 : FromBytes dbs (dvAids v)) (h2 : FromBytes dbs (dvAids.dvAidsL vs)) :
    FromBytes dbs (dvAids.dvAidsL (v :: vs)) := fun k hk => by
  simp only [dvAids.dvAidsL, List.mem_append] at hk
  rcases hk with hk | hk
  · exact h1 k hk
  · exact h2 k hk

/-- **(3) The aids of a deserialised value come from its bytes**: every allocation id of
`memory_bytes_to_dvalue dbs dt` is carried by a byte of `dbs`. No premise: an address-built pointer
has `nil_prov`, a `DVALUE_B` result has no `dvAids`, and an aggregate's aids are its leaves'. -/
theorem deser_aids_gen : ∀ (dbs : List memory_byte) (dt : dtyp) (v : dvalue),
    memory_bytes_to_dvalue dbs dt = raise_ret v → FromBytes dbs (dvAids v) := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs →
        FromBytes dbs (dvAids.dvAidsL vs))
    (motive3 := fun np s t n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs →
        FromBytes dbs (dvAids.dvAidsL vs))
    (motive4 := fun np s t ssz n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs →
        FromBytes dbs (dvAids.dvAidsL vs))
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
    refine fromBytes_cons ?_ (fromBytes_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_drop h))
      (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.RelF4.dvAids_poison]; exact fromBytes_nil _
    · exact fromBytes_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_take h)) (ihf f hf)
  | case3 dbs b =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      cases b with
      | DTYPE_Pointer =>
        simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at hb
        obtain ⟨y, hy, hb⟩ := eou_bind_ret hb
        cases y with
        | none => cases hb; exact fromBytes_nil _
        | some p =>
          cases hb
          exact fromBytes_mono (fun _ h => mem_of_mem_lu_take h) (ptr_aid hy)
      | _ =>
        rw [Equiv.Whole.RelF4.dvAids_base (base_not_ptr (by simp) hb)]
        exact fromBytes_nil _
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.RelF4.dvAids_poison]; exact fromBytes_nil _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h
    rw [Equiv.Whole.RelF3.dvAids_nil_of_dvPtrs (by
      rw [Equiv.Whole.RelF4.dvPtrs_canon_nil (Equiv.Whole.RelF4.dvPtrs_packedL _ _ _ _)]; simp)]
    exact fromBytes_nil _
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact fromBytes_canon (ih es hes)
  | case7 dbs pk fs off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.RelF4.dvAids_poison]; exact fromBytes_nil _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact fromBytes_canon (ih es hl)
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
    refine fromBytes_cons ?_ (fromBytes_mono (fun _ h => mem_of_mem_lu_drop h) (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.RelF4.dvAids_poison]; exact fromBytes_nil _
    · exact fromBytes_mono (fun _ h => mem_of_mem_lu_take h) (ihe f hf)

/-- **(3)**, in the shape `argvSealed_step` consumes (`deser_aids_gen` unfolded). -/
theorem deser_aids {dbs : List memory_byte} {dt : dtyp} {v : dvalue}
    (h : memory_bytes_to_dvalue dbs dt = raise_ret v) : ∀ k ∈ dvAids v, ∃ mb ∈ dbs, k ∈ mbAids mb :=
  deser_aids_gen dbs dt v h

end Equiv.Whole.F6MemTyping

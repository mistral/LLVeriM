import Equiv.Ops.AccBytesInduct
import Equiv.Whole.F6MemTypingAids
import Equiv.Whole.MemPtrsF6Defs

/-!
# Pointers through Vellvm's serialiser (stored arm)

`ser_ptrs`: every pointer carried by a byte of `dvalue_to_memory_bytes dt v ta`
(`MemPtrsF6Defs.mbPtrs`) is a pointer leaf of `v` (`RelF3.dvPtrs`), if `v` has no `DVALUE_B` leaf.
The pointer analogue of `F6MemTypingAids.ser_aids`, by the same induction (`acc_ptrsIn` mirrors
`acc_aidsIn`).
-/

namespace Equiv.Whole.F6MemTyping

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs)
open Equiv.Whole.RelF3 (dvPtrs)


/-- Every aid carried by a byte of `bs` is in `S`. -/
def PtrsIn (S : List Equiv.Bridge.VPtr) (bs : List memory_byte) : Prop := ∀ b ∈ bs, ∀ k ∈ mbPtrs b, k ∈ S

/-- No `DVALUE_B` leaf, and every aid of `v` is in `S`. -/
def SerOkP (S : List Equiv.Bridge.VPtr) (v : dvalue) : Prop := F6Typing.noBV v = true ∧ ∀ k ∈ dvPtrs v, k ∈ S

/-- `SerOkP`, for each element. -/
def SerOkPL (S : List Equiv.Bridge.VPtr) (vs : List dvalue) : Prop :=
  F6Typing.noBVL vs = true ∧ ∀ k ∈ dvPtrs.dvPtrsL vs, k ∈ S

/-- No bit of `bits` is a pointer bit. -/


theorem serOkPL_cons {S : List Equiv.Bridge.VPtr} {v : dvalue} {vs : List dvalue} (h : SerOkPL S (v :: vs)) :
    SerOkP S v ∧ SerOkPL S vs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBVL, Bool.and_eq_true] at h1
  simp only [dvPtrs.dvPtrsL, List.mem_append] at h2
  exact ⟨⟨h1.1, fun k hk => h2 k (.inl hk)⟩, ⟨h1.2, fun k hk => h2 k (.inr hk)⟩⟩

theorem serOkP_struct {S : List Equiv.Bridge.VPtr} {p : Bool} {fs : List dvalue} (h : SerOkP S (DVALUE_Struct p fs)) :
    SerOkPL S fs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV] at h1
  exact ⟨h1, fun k hk => h2 k (by simpa [dvPtrs] using hk)⟩

theorem serOkP_array {S : List Equiv.Bridge.VPtr} {p : Bool} {es : List dvalue} (h : SerOkP S (DVALUE_Array p es)) :
    SerOkPL S es := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV] at h1
  exact ⟨h1, fun k hk => h2 k (by simpa [dvPtrs] using hk)⟩

theorem noBVL_memP {v : dvalue} : ∀ {vs : List dvalue}, F6Typing.noBVL vs = true → v ∈ vs →
    F6Typing.noBV v = true
  | [], _, h => by cases h
  | w :: ws, hn, hm => by
    simp only [F6Typing.noBVL, Bool.and_eq_true] at hn
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hn.1
    · exact noBVL_memP hn.2 hm

theorem ptrsIn_append {S : List Equiv.Bridge.VPtr} {a b : List memory_byte} (ha : PtrsIn S a) (hb : PtrsIn S b) :
    PtrsIn S (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem mbPtrs_poison : mbPtrs poison_memory_byte = [] := by
  simp [poison_memory_byte, mbPtrs, List.replicate, mbitPtrs]

theorem ptrsIn_poison {S : List Equiv.Bridge.VPtr} (n : N) {acc : List memory_byte} (h : PtrsIn S acc) :
    PtrsIn S (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine ptrsIn_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx, mbPtrs_poison]; intro k hk; cases hk

theorem ptrsIn_padding {S : List Equiv.Bridge.VPtr} (o : N) (a : Option N) {acc : List memory_byte} (h : PtrsIn S acc) :
    PtrsIn S (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact ptrsIn_poison _ h

theorem ptrsIn_padding_bytes {S : List Equiv.Bridge.VPtr} (o n : N) {acc : List memory_byte} (h : PtrsIn S acc) :
    PtrsIn S (accumulate_padding_bytes o n acc).2 := ptrsIn_poison _ h

theorem ptrsIn_base {S : List Equiv.Bridge.VPtr} (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : SerOkP S (DVALUE_Base dv)) (h : PtrsIn S acc) :
    PtrsIn S (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, ∀ k ∈ mbPtrs (Equiv.Ops.baseGen dv j), k ∈ S := by
    intro j k hk
    obtain ⟨h1, h2⟩ := hc
    cases dv with
    | DVALUE_Pointer a => exact h2 k (by simpa [dvPtrs, Equiv.Ops.baseGen, mbPtrs] using hk)
    | DVALUE_B _ _ => simp [F6Typing.noBV] at h1
    | DVALUE_Poison => rw [Equiv.Ops.baseGen, mbPtrs_poison] at hk; cases hk
    | DVALUE_None => rw [Equiv.Ops.baseGen, mbPtrs_poison] at hk; cases hk
    | _ => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv, mbPtrs] at hk
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine ptrsIn_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem mbitPtrs_nil : ∀ (bits : List memory_bit), NoPtrBits bits → mbitPtrs bits = []
  | [], _ => rfl
  | c :: cs, h => by
    have ih := mbitPtrs_nil cs (fun c' hc => h c' (List.mem_cons_of_mem _ hc))
    cases c with
    | Bit_ptr p i => exact absurd rfl (h _ List.mem_cons_self p i)
    | Bit_psn => simpa [mbitPtrs] using ih
    | Bit_bit _ => simpa [mbitPtrs] using ih

theorem mbPtrs_of_bits {bits : List memory_bit} (h : NoPtrBits bits) :
    mbPtrs (memory_byte_of_bits bits) = [] := by
  unfold memory_byte_of_bits
  split
  · rfl
  · exact mbitPtrs_nil bits h

theorem ptrsIn_bits {S : List Equiv.Bridge.VPtr} : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte},
    NoPtrBits bits → PtrsIn S acc → PtrsIn S (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, _, h => h
  | n + 1, bits, acc, hb, h => by
    unfold acc_bits_to_memory_bytes
    refine ptrsIn_bits n _ (fun c hc => hb c ?_) (fun x hx => ?_)
    · rw [Equiv.Ops.lu_drop] at hc; exact List.mem_of_mem_drop hc
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [mbPtrs_of_bits (fun c hc => hb c (by rw [Equiv.Ops.lu_take] at hc; exact List.mem_of_mem_take hc))]
        intro k hk; cases hk
      · exact h x hx

theorem noPtrBits_fromP (f : N → memory_bit) (hf : ∀ j, ∀ p i, f j ≠ Bit_ptr p i) (n s : N) :
    NoPtrBits (memory_bits_from f n s) := by
  intro c hc
  unfold memory_bits_from at hc
  rw [List.reverseAux_eq, List.append_nil, Equiv.Ops.rev_loop_acc_eq, List.append_nil,
    List.reverse_reverse] at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact hf _

theorem noPtrBits_eltP {m : positive} {e : dvalue} {bits : List memory_bit}
    (hn : F6Typing.noBV e = true) (h : packed_elt_bits m e = raise_ret bits) : NoPtrBits bits := by
  unfold packed_elt_bits at h
  split at h
  · cases h; exact noPtrBits_fromP _ (fun _ _ _ e => by cases e) _ _
  · simp [F6Typing.noBV] at hn
  · cases h; intro c hc; rw [List.eq_of_mem_replicate hc]; intro _ _ e; cases e
  · cases h

theorem ptrsIn_bind {S : List Equiv.Bridge.VPtr} {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → PtrsIn S r.2)
    (h : (bind c k : EOU _) = raise_ret r) : PtrsIn S r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

theorem noPtrBits_packedP {m : positive} {es : List dvalue} {bss : List (List memory_bit)}
    (hn : F6Typing.noBVL es = true)
    (h : Vellvm.Utils.ListUtil.map_monad (packed_elt_bits m) es = raise_ret bss) (pad : List memory_bit)
    (hp : NoPtrBits pad) : NoPtrBits (List.flatten bss ++ pad) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨bits, hb, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨e, he, hbe⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ es bss h bits hb
    exact noPtrBits_eltP (noBVL_memP hn he) hbe c hc
  · exact hp c hc

/-- **Serialising a value appends only bytes whose aids are the value's** (the accumulator form, by
the function's own induction principle; `acc_allNP`'s skeleton). -/
theorem acc_ptrsIn (S : List Equiv.Bridge.VPtr) : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    SerOkP S dv → PtrsIn S acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      PtrsIn S r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => SerOkPL S fs → PtrsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → PtrsIn S r.2)
    (motive2 := fun dt dv o ta acc => SerOkP S dv → PtrsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → PtrsIn S r.2)
    (motive3 := fun ta vec dt es o acc => SerOkPL S es → PtrsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → PtrsIn S r.2)
    (motive4 := fun ta dt ep es o acc => SerOkPL S es → PtrsIn S acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop ta dt ep es o acc = raise_ret r →
        PtrsIn S r.2)
    ?s0 ?s1 ?s2 ?b0 ?b1 ?st0 ?st1 ?st2 ?ar0 ?ar1 ?ar2 ?ar3 ?ex ?l0 ?l1 dt dv o ta acc
  case s0 =>
    intro ta pad o acc o1 acc1 hp _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1] at h
    simp only [hp] at h
    cases h
    exact ptrsIn_padding _ _ (by simpa [hp] using ptrsIn_padding o pad ha)
  case s1 =>
    intro ta pad o acc f fs dt dts a o1 acc1 hp ihf ihs hc ha r h
    obtain ⟨hcf, hcs⟩ := serOkPL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    simp only at h
    generalize hX : (accumulate_padding o _ acc) = X at h
    have hXa : PtrsIn S X.2 := by rw [← hX]; exact ptrsIn_padding _ _ ha
    have hX' : X = (o1, acc1) := hX.symm.trans hp
    subst hX'
    refine ptrsIn_bind (fun b hb r' h' => ?_) h
    have hb := ihf hcf hXa b hb
    exact ihs _ _ hcs (ptrsIn_padding_bytes _ _ hb) r' h'
  case b0 =>
    intro o ta acc dtb dv o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := ptrsIn_base dtb dv o hc ha
    rw [hb] at this
    exact ptrsIn_padding _ _ this
  case b1 =>
    intro dv o ta acc dtb hne hc ha r h
    cases dv with
    | DVALUE_Base b => exact (hne b rfl).elim
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case st0 =>
    intro o ta acc p dts p' fs pad ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only at h
    exact ih (serOkP_struct hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := ptrsIn_padding_bytes (S := S) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
    rw [hb] at this
    exact ptrsIn_padding _ _ this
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
    refine ptrsIn_bind (fun b hb r' h' => ?_) h
    cases h'
    refine ptrsIn_padding _ _ (ptrsIn_bits _ _ ?_ ha)
    refine noPtrBits_packedP (serOkP_array hc).1 hb _ ?_
    intro c hc' p i e
    rw [List.eq_of_mem_replicate hc'] at e; cases e
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (serOkP_array hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := ptrsIn_padding_bytes (S := S) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
    rw [hb] at this
    exact ptrsIn_padding _ _ this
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
    exact ptrsIn_padding _ _ ha
  case l1 =>
    intro ta dt ep o acc e es ihe ihs hc ha r h
    obtain ⟨hce, hcs⟩ := serOkPL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    simp only at h
    refine ptrsIn_bind (fun b hb r' h' => ?_) h
    exact ihs _ _ hcs (ptrsIn_padding_bytes _ _ (ihe hce ha b hb)) r' h'
  case s2 =>
    intro ta pad fs dts o acc h1 h2 hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    split at h
    · exact (h1 rfl rfl).elim
    · exact (h2 _ _ _ _ rfl rfl).elim
    · cases h

/-- **The pointers of a serialised value are the value's**: every pointer carried by a byte of
Vellvm's serialisation of `v` is a pointer leaf of `v`, when `v` has no `DVALUE_B` leaf. -/
theorem ser_ptrs {dt : dtyp} {v : dvalue} {ta : Option N} {bs : List memory_byte}
    (hn : F6Typing.noBV v = true) (h : dvalue_to_memory_bytes dt v ta = raise_ret bs) :
    ∀ mb ∈ bs, ∀ p ∈ mbPtrs mb, p ∈ dvPtrs v := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 ta [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_ptrsIn (dvPtrs v) dt v 0 ta [] ⟨hn, fun _ h => h⟩ (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

end Equiv.Whole.F6MemTyping

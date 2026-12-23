import Equiv.Ops.AccBytesInduct
import Equiv.Whole.F6Typing
import Equiv.Whole.WalkLibF4

/-!
# cov.typing (ii), helpers: Vellvm writes no new pointer byte

* `ser_noPtr`: Vellvm's serialisation (`dvalue_to_memory_bytes`) of a value with no pointer leaf and
  no `DVALUE_B` leaf (`F6Typing.noBV`) has no `BYTE_Pointer` byte. A `DVALUE_B` leaf holding a
  `BYTE_Pointer` would serialise to pointer bytes (`memory_byte_of_dvalue_bv`); packed vectors go
  through `memory_byte_of_bits`, which never builds one.
* `NoNewPtr M M'`: every `BYTE_Pointer` byte of `M'` is a byte of `M` (same pointer, same index),
  possibly at another address and in another block. It is what `PtrBytesAvoid` needs of a step.
-/

namespace Equiv.Whole.F6MemTyping

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Serialisation of a pointer-free value -/

/-- A memory byte that is not a pointer fragment. -/
def NotPtrB (b : memory_byte) : Prop := ∀ pp idx, b ≠ BYTE_Pointer pp idx

/-- Every byte of `bs` is not a pointer fragment. -/
def AllNP (bs : List memory_byte) : Prop := ∀ b ∈ bs, NotPtrB b

/-- No pointer leaf and no `DVALUE_B` leaf. -/
def Clean (v : dvalue) : Prop := F6Typing.noBV v = true ∧ F6.ptrLeaves v = []

/-- `Clean`, for each element. -/
def CleanL (vs : List dvalue) : Prop := F6Typing.noBVL vs = true ∧ F6.ptrLeaves.ptrLeavesL vs = []

theorem cleanL_cons {v : dvalue} {vs : List dvalue} (h : CleanL (v :: vs)) : Clean v ∧ CleanL vs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBVL, Bool.and_eq_true, F6.ptrLeaves.ptrLeavesL, List.append_eq_nil_iff] at h1 h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem clean_struct {p : Bool} {fs : List dvalue} (h : Clean (DVALUE_Struct p fs)) : CleanL fs := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV, F6.ptrLeaves] at h1 h2
  exact ⟨h1, h2⟩

theorem clean_array {p : Bool} {es : List dvalue} (h : Clean (DVALUE_Array p es)) : CleanL es := by
  obtain ⟨h1, h2⟩ := h
  simp only [F6Typing.noBV, F6.ptrLeaves] at h1 h2
  exact ⟨h1, h2⟩

theorem allNP_append {a b : List memory_byte} (ha : AllNP a) (hb : AllNP b) : AllNP (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem notPtrB_poison : NotPtrB poison_memory_byte := fun _ _ h => by
  simp [poison_memory_byte] at h

theorem allNP_poison (n : N) {acc : List memory_byte} (h : AllNP acc) :
    AllNP (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine allNP_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx]; exact notPtrB_poison

theorem allNP_padding (o : N) (a : Option N) {acc : List memory_byte} (h : AllNP acc) :
    AllNP (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact allNP_poison _ h

theorem allNP_padding_bytes (o n : N) {acc : List memory_byte} (h : AllNP acc) :
    AllNP (accumulate_padding_bytes o n acc).2 := allNP_poison _ h

theorem allNP_base (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : Clean (DVALUE_Base dv)) (h : AllNP acc) :
    AllNP (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, NotPtrB (Equiv.Ops.baseGen dv j) := by
    intro j pp idx he
    obtain ⟨h1, h2⟩ := hc
    cases dv <;> simp_all [Equiv.Ops.baseGen, F6Typing.noBV, F6.ptrLeaves, memory_byte_of_dvalue_bv,
      poison_memory_byte]
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine allNP_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem notPtrB_of_bits (bits : List memory_bit) : NotPtrB (memory_byte_of_bits bits) := by
  intro pp idx h
  unfold memory_byte_of_bits at h
  split at h <;> cases h

theorem allNP_bits : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte}, AllNP acc →
    AllNP (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, h => h
  | n + 1, bits, acc, h => by
    unfold acc_bits_to_memory_bytes
    refine allNP_bits n _ (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact notPtrB_of_bits _
    · exact h x hx

theorem allNP_bind {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → AllNP r.2)
    (h : (bind c k : EOU _) = raise_ret r) : AllNP r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

/-- **Serialising a clean value appends no pointer fragment** (the accumulator form, by the
function's own induction principle). -/
theorem acc_allNP : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    Clean dv → AllNP acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AllNP r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => CleanL fs → AllNP acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → AllNP r.2)
    (motive2 := fun dt dv o ta acc => Clean dv → AllNP acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AllNP r.2)
    (motive3 := fun ta vec dt es o acc => CleanL es → AllNP acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → AllNP r.2)
    (motive4 := fun ta dt ep es o acc => CleanL es → AllNP acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop ta dt ep es o acc = raise_ret r →
        AllNP r.2)
    ?s0 ?s1 ?s2 ?b0 ?b1 ?st0 ?st1 ?st2 ?ar0 ?ar1 ?ar2 ?ar3 ?ex ?l0 ?l1 dt dv o ta acc
  case s0 =>
    intro ta pad o acc o1 acc1 hp _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1] at h
    simp only [hp] at h
    cases h
    exact allNP_padding _ _ (by simpa [hp] using allNP_padding o pad ha)
  case s1 =>
    intro ta pad o acc f fs dt dts a o1 acc1 hp ihf ihs hc ha r h
    obtain ⟨hcf, hcs⟩ := cleanL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    simp only at h
    generalize hX : (accumulate_padding o _ acc) = X at h
    have hXa : AllNP X.2 := by rw [← hX]; exact allNP_padding _ _ ha
    have hX' : X = (o1, acc1) := hX.symm.trans hp
    subst hX'
    refine allNP_bind (fun b hb r' h' => ?_) h
    have hb := ihf hcf hXa b hb
    exact ihs _ _ hcs (allNP_padding_bytes _ _ hb) r' h'
  case b0 =>
    intro o ta acc dtb dv o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allNP_base dtb dv o hc ha
    rw [hb] at this
    exact allNP_padding _ _ this
  case b1 =>
    intro dv o ta acc dtb hne hc ha r h
    cases dv with
    | DVALUE_Base b => exact (hne b rfl).elim
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case st0 =>
    intro o ta acc p dts p' fs pad ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only at h
    exact ih (clean_struct hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allNP_padding_bytes o (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
    rw [hb] at this
    exact allNP_padding _ _ this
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
    refine allNP_bind (fun b _ r' h' => ?_) h
    cases h'
    exact allNP_padding _ _ (allNP_bits _ _ ha)
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (clean_array hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allNP_padding_bytes o (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
    rw [hb] at this
    exact allNP_padding _ _ this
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
    exact allNP_padding _ _ ha
  case l1 =>
    intro ta dt ep o acc e es ihe ihs hc ha r h
    obtain ⟨hce, hcs⟩ := cleanL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    simp only at h
    refine allNP_bind (fun b hb r' h' => ?_) h
    exact ihs _ _ hcs (allNP_padding_bytes _ _ (ihe hce ha b hb)) r' h'

  case s2 =>
    intro ta pad fs dts o acc h1 h2 hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    split at h
    · exact (h1 rfl rfl).elim
    · exact (h2 _ _ _ _ rfl rfl).elim
    · cases h

/-- **Vellvm's serialisation of a clean value has no pointer fragment.** -/
theorem ser_noPtr {dt : dtyp} {v : dvalue} {bs : List memory_byte} (hc : Clean v)
    (h : dvalue_to_memory_bytes dt v none = raise_ret bs) : AllNP bs := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 none [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_allNP dt v 0 none [] hc (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

/-! ## No new pointer byte -/

/-- **`M'` has no pointer byte that `M` lacks**: every `BYTE_Pointer pp idx` byte of `M'` is also
a byte of `M`, at some address. -/
def NoNewPtr (M M' : memory) : Prop :=
  ∀ (z : Z) (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) (o : Option N),
    read_byte_raw_mem M' z = some (BYTE_Pointer pp idx, o) →
      ∃ (z' : Z) (o' : Option N), read_byte_raw_mem M z' = some (BYTE_Pointer pp idx, o')

theorem NoNewPtr.refl (M : memory) : NoNewPtr M M := fun z _ _ o h => ⟨z, o, h⟩

theorem NoNewPtr.trans {M M' M'' : memory} (h1 : NoNewPtr M M') (h2 : NoNewPtr M' M'') :
    NoNewPtr M M'' := by
  intro z pp idx o h
  obtain ⟨z', o', h'⟩ := h2 z pp idx o h
  exact h1 z' pp idx o' h'

theorem NoNewPtr.of_eq {M M' : memory} (h : M' = M) : NoNewPtr M M' := h ▸ NoNewPtr.refl M

/-- A `ByteFrom` step that writes only non-pointer bytes. -/
theorem NoNewPtr.of_byteFrom {M M' : memory} {W : memory_byte → Prop}
    (h : Equiv.Whole.RelF4.LibInv.ByteFrom M M' W) (hW : ∀ b, W b → NotPtrB b) : NoNewPtr M M' := by
  intro z pp idx o hz
  rcases h z _ o hz with h | h
  · exact ⟨z, o, h⟩
  · exact (hW _ h pp idx rfl).elim

theorem notPtrB_fill {b : memory_byte} (h : Equiv.Whole.RelF4.LibInv.FillB b) : NotPtrB b := by
  rcases h with ⟨v, rfl⟩ | rfl
  · intro _ _ h; cases h
  · exact notPtrB_poison

/-- **A `store` of a clean value** writes no new pointer byte. -/
theorem noNewPtr_store (s : Equiv.Bridge.VState) (dt : dtyp) (a v : dvalue) {s' : Equiv.Bridge.VState}
    {u : Unit} (hc : Clean v)
    (h : Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt a v)) s =
      raise_ret (s', u)) :
    NoNewPtr (Equiv.Ops.memV s) (Equiv.Ops.memV s') := by
  obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept s dt a v h
  have hn := ser_noPtr hc hbs
  intro z pp idx o hz
  rcases hk z _ hz with h | h
  · exact ⟨z, o, h⟩
  · exact (hn _ h pp idx rfl).elim

end Equiv.Whole.F6MemTyping

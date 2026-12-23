import Equiv.Ops.AccBytesInduct
import Equiv.Whole.F6FullNoInbF6aFrames
import Equiv.Sim.LoadPtrsF6

/-!
# The stored-value and load/store arms of `NoWildProv6`'s induction

`.frames`
(`F6FullNoInbF6aFrames`) proves `memNW_step` (`MemNW` across every step, given `StoreNW F x`, the
stored-value case), `storeNW_nonstore`, `locals_alloca` and `locals_comment`. This file proves the
rest of the load/store arm:

* `ser_ptrsDeep`: every pointer carried by a byte of Vellvm's serialisation of `v` is a deep pointer
  of `v` (`dvPtrsDeep`, which counts the payload pointers of `DVALUE_B` leaves). No premise.
* `deser_ptrsDeep`: every deep pointer of a deserialised value is a pointer of a byte read, or has
  empty provenance (an address-built pointer). No premise. `LoadPtrsF6.deser_ptrs` is the shallow
  (`RelF3.dvPtrs`) form.
* `storeNW`: `StoreNW F x` at every position satisfying `NWHyps` (the stored value is an F5 atom's
  value, so `nw_eval` applies, and `ser_ptrsDeep` moves that to its bytes). With `.frames`'
  `memNW_step` this is the memory clause at every step.
* `locals_load`, `locals_store`: `LocalsNW` across `%id = load` (the bytes read are `x`'s, so
  `MemNW x` and `deser_ptrsDeep` apply) and across `store` (no local changes).
* Rule 6: `ser_ptrsDeep_inst` (a `DVALUE_B` pointer chunk's byte carries the pointer, which is a
  deep pointer of the chunk) and the mutation `not_ser_ptrs_shallow` (with the shallow
  `RelF3.dvPtrs` the conclusion fails there). `StoreNW` itself has its pair in
  `F6FullNoInbF6aFrames` (`storeNW_inst`/`storeNW_mut`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.MemoryBytes
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrWith lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo isCall)
open Equiv.Whole.GlueF4 (libIntr? libIO?)
open Equiv.Whole.F6 (Reach6 VStep6 InF6a vmem)
open Equiv.Bridge (VPtr)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullNoInbF6a

section Ser
open Vellvm.Semantics.EOU
open Equiv.Whole.F6MemTyping (mem_bits_from mem_of_mem_lu_take mem_of_mem_lu_drop)

/-! ## Serialisation -/

/-- Every pointer carried by a byte of `bs` is in `S`. -/
def PtrsIn (S : List VPtr) (bs : List memory_byte) : Prop := ∀ b ∈ bs, ∀ q ∈ mbPtrs b, q ∈ S

/-- Every deep pointer of `v` is in `S`. -/
def SerOkP (S : List VPtr) (v : dvalue) : Prop := ∀ q ∈ dvPtrsDeep v, q ∈ S

/-- `SerOkP`, for each element. -/
def SerOkPL (S : List VPtr) (vs : List dvalue) : Prop := ∀ q ∈ dvPtrsDeep.dvPtrsDeepL vs, q ∈ S

/-- Every pointer bit of `bits` points into `S`. -/
def BitsInP (S : List VPtr) (bits : List memory_bit) : Prop := ∀ p i, Bit_ptr p i ∈ bits → p ∈ S

theorem mem_mbitPtrs {q : VPtr} : ∀ {bits : List memory_bit}, q ∈ mbitPtrs bits ↔ ∃ i, Bit_ptr q i ∈ bits
  | [] => by simp [mbitPtrs]
  | c :: cs => by
    cases c with
    | Bit_ptr p i =>
      simp only [mbitPtrs, List.mem_cons, mem_mbitPtrs]
      constructor
      · rintro (rfl | ⟨j, hj⟩)
        · exact ⟨i, .inl rfl⟩
        · exact ⟨j, .inr hj⟩
      · rintro ⟨j, h | h⟩
        · cases h; exact .inl rfl
        · exact .inr ⟨j, h⟩
    | Bit_psn => simp [mbitPtrs, mem_mbitPtrs]
    | Bit_bit _ => simp [mbitPtrs, mem_mbitPtrs]

theorem serOkPL_cons {S : List VPtr} {v : dvalue} {vs : List dvalue} (h : SerOkPL S (v :: vs)) :
    SerOkP S v ∧ SerOkPL S vs := by
  simp only [SerOkPL, dvPtrsDeep.dvPtrsDeepL, List.mem_append] at h
  exact ⟨fun k hk => h k (.inl hk), fun k hk => h k (.inr hk)⟩

theorem serOkP_struct {S : List VPtr} {p : Bool} {fs : List dvalue} (h : SerOkP S (DVALUE_Struct p fs)) :
    SerOkPL S fs := fun k hk => h k (by simpa [dvPtrsDeep] using hk)

theorem serOkP_array {S : List VPtr} {p : Bool} {es : List dvalue} (h : SerOkP S (DVALUE_Array p es)) :
    SerOkPL S es := fun k hk => h k (by simpa [dvPtrsDeep] using hk)

theorem serOkPL_mem {S : List VPtr} {v : dvalue} {vs : List dvalue} (h : SerOkPL S vs) (hv : v ∈ vs) :
    SerOkP S v := fun k hk => h k (mem_dvPtrsDeepL_iff.2 ⟨v, hv, hk⟩)

theorem ptrsIn_append {S : List VPtr} {a b : List memory_byte} (ha : PtrsIn S a) (hb : PtrsIn S b) :
    PtrsIn S (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem mbPtrs_poison : mbPtrs poison_memory_byte = [] := by
  simp [poison_memory_byte, mbPtrs, List.replicate, mbitPtrs]

theorem ptrsIn_poison {S : List VPtr} (n : N) {acc : List memory_byte} (h : PtrsIn S acc) :
    PtrsIn S (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine ptrsIn_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx, mbPtrs_poison]; intro k hk; cases hk

theorem ptrsIn_padding {S : List VPtr} (o : N) (a : Option N) {acc : List memory_byte}
    (h : PtrsIn S acc) : PtrsIn S (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact ptrsIn_poison _ h

theorem ptrsIn_padding_bytes {S : List VPtr} (o n : N) {acc : List memory_byte} (h : PtrsIn S acc) :
    PtrsIn S (accumulate_padding_bytes o n acc).2 := ptrsIn_poison _ h

theorem ptrsIn_bind {S : List VPtr} {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → PtrsIn S r.2)
    (h : (bind c k : EOU _) = raise_ret r) : PtrsIn S r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

/-- The bytes `memory_byte_of_dvalue_bv bv j` carry only `bv`'s pointers. -/
theorem mbPtrs_of_bv {sz : positive} (bv : dvalue_bv sz) (j : N) :
    ∀ q ∈ mbPtrs (memory_byte_of_dvalue_bv bv j), q ∈ bvPtrs bv := by
  intro q hq
  cases bv with
  | BYTE_Pointer p _ => simpa [memory_byte_of_dvalue_bv, mbPtrs, bvPtrs] using hq
  | BYTE_I _ => simp [memory_byte_of_dvalue_bv, mbPtrs] at hq
  | BYTE_Mixed bits =>
    simp only [memory_byte_of_dvalue_bv, mbPtrs, bvPtrs] at hq ⊢
    obtain ⟨i, hm⟩ := mem_mbitPtrs.1 hq
    refine mem_mbitPtrs.2 ⟨i, ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact mem_of_mem_lu_drop (mem_of_mem_lu_take hm)
    · split at hm
      · have := List.eq_of_mem_replicate hm; cases this
      · cases hm

theorem ptrsIn_base {S : List VPtr} (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : SerOkP S (DVALUE_Base dv)) (h : PtrsIn S acc) :
    PtrsIn S (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, ∀ q ∈ mbPtrs (Equiv.Ops.baseGen dv j), q ∈ S := by
    intro j q hq
    cases dv with
    | DVALUE_Pointer a => exact hc q (by simpa [dvPtrsDeep, Equiv.Ops.baseGen, mbPtrs] using hq)
    | DVALUE_B _ bv => exact hc q (by simpa [dvPtrsDeep] using mbPtrs_of_bv bv j q hq)
    | DVALUE_Poison => rw [Equiv.Ops.baseGen, mbPtrs_poison] at hq; cases hq
    | DVALUE_None => rw [Equiv.Ops.baseGen, mbPtrs_poison] at hq; cases hq
    | _ => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv, mbPtrs] at hq
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine ptrsIn_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem mbPtrs_of_bitsD {S : List VPtr} {bits : List memory_bit} (h : BitsInP S bits) :
    ∀ q ∈ mbPtrs (memory_byte_of_bits bits), q ∈ S := by
  intro q hq
  unfold memory_byte_of_bits at hq
  split at hq
  · simp [mbPtrs] at hq
  · obtain ⟨i, hm⟩ := mem_mbitPtrs.1 (by simpa [mbPtrs] using hq)
    exact h q i hm

theorem ptrsIn_bitsD {S : List VPtr} : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte},
    BitsInP S bits → PtrsIn S acc → PtrsIn S (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, _, h => h
  | n + 1, bits, acc, hb, h => by
    unfold acc_bits_to_memory_bytes
    refine ptrsIn_bitsD n _ (fun p i hc => hb p i (mem_of_mem_lu_drop hc)) (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact mbPtrs_of_bitsD (fun p i hc => hb p i (mem_of_mem_lu_take hc))
    · exact h x hx

theorem bitsInP_elt {S : List VPtr} {m : positive} {e : dvalue} {bits : List memory_bit}
    (hn : SerOkP S e) (h : packed_elt_bits m e = raise_ret bits) : BitsInP S bits := by
  unfold packed_elt_bits at h
  split at h
  · cases h; intro p i hc
    obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
  · rename_i bv
    cases h; intro p i hc
    cases bv with
    | BYTE_I _ => obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
    | BYTE_Pointer q _ =>
      obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
      exact hn p (by simp [dvPtrsDeep, bvPtrs])
    | BYTE_Mixed bs =>
      exact hn p (by simpa [dvPtrsDeep, bvPtrs, dvalue_bv_to_memory_bits] using mem_mbitPtrs.2 ⟨i, hc⟩)
  · cases h; intro p i hc; cases List.eq_of_mem_replicate hc
  · cases h

theorem bitsInP_packed {S : List VPtr} {m : positive} {es : List dvalue} {bss : List (List memory_bit)}
    (hn : SerOkPL S es)
    (h : Vellvm.Utils.ListUtil.map_monad (packed_elt_bits m) es = raise_ret bss) (pad : List memory_bit)
    (hp : BitsInP S pad) : BitsInP S (List.flatten bss ++ pad) := by
  intro p i hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨bits, hb, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨e, he, hbe⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ es bss h bits hb
    exact bitsInP_elt (serOkPL_mem hn he) hbe p i hc
  · exact hp p i hc

theorem acc_ptrsInD (S : List VPtr) : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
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
    refine ptrsIn_padding _ _ (ptrsIn_bitsD _ _ ?_ ha)
    refine bitsInP_packed (serOkP_array hc) hb _ ?_
    intro p i hc'
    have := List.eq_of_mem_replicate hc'; cases this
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



/-- **Serialisation keeps pointers**: every pointer carried by a byte of Vellvm's serialisation of
`v` (at any type and tail alignment) is a deep pointer of `v`. No premise. -/
theorem ser_ptrsDeep {dt : dtyp} {v : dvalue} {ta : Option N} {bs : List memory_byte}
    (h : dvalue_to_memory_bytes dt v ta = raise_ret bs) :
    ∀ mb ∈ bs, ∀ q ∈ mbPtrs mb, q ∈ dvPtrsDeep v := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 ta [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_ptrsInD (dvPtrsDeep v) dt v 0 ta [] (fun _ h => h) (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

end Ser

section Deser
open Vellvm.Semantics.EOU
open Equiv.Whole.RelF4 (eou_bind_ret)
open Equiv.Whole.F6MemTyping (mem_rev_loop getBits_ptr base_not_B mem_of_mem_lu_take mem_of_mem_lu_drop)
open Equiv.Sim.LoadPtrsF6 (FromBytesP fromBytesP_mono fromBytesP_nil ptr_from base_not_ptr)

/-! ## Deserialisation -/

/-- A pointer bit of a byte's bits is a pointer of the byte. -/
theorem byteBits_ptrs {mb : memory_byte} {p : VPtr} {i : N}
    (h : Bit_ptr p i ∈ memory_byte_to_memory_bits mb) : p ∈ mbPtrs mb := by
  cases mb with
  | BYTE_Pointer q idx =>
    unfold memory_byte_to_memory_bits at h
    obtain ⟨j, hj⟩ := mem_rev_loop h
    cases hj; simp [mbPtrs]
  | BYTE_I x =>
    unfold memory_byte_to_memory_bits at h
    obtain ⟨j, hj⟩ := mem_rev_loop h
    cases hj
  | BYTE_Mixed bits => exact mem_mbitPtrs.2 ⟨i, h⟩

/-- The pointer of a pointer slice is its first byte's. -/
theorem slice_ptr {dbs : List memory_byte} {p : VPtr} {k' : N}
    (h : memory_bytes_to_pointer_slice dbs = some (p, k')) : ∃ mb ∈ dbs, p ∈ mbPtrs mb := by
  unfold memory_bytes_to_pointer_slice at h
  split at h
  · split at h
    · cases h; exact ⟨_, List.mem_cons_self .., by simp [mbPtrs]⟩
    · cases h
  · simp only at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self .., by simp [mbPtrs, mbitPtrs]⟩
    · cases h
  · cases h

/-- The bits value read from `dbs` carries only pointers of `dbs`. -/
theorem bitsValue_ptrs (sz : positive) (dbs : List memory_byte) :
    ∀ q ∈ bvPtrs (memory_bytes_to_bits_value sz dbs), ∃ mb ∈ dbs, q ∈ mbPtrs mb := by
  intro q hq
  unfold memory_bytes_to_bits_value at hq
  simp only at hq
  split at hq
  · obtain ⟨i, hm⟩ := mem_mbitPtrs.1 (by simpa [bvPtrs] using hq)
    rw [List.mem_reverse] at hm
    rcases getBits_ptr _ _ _ hm with hm | ⟨mb, hmb, hm⟩
    · cases hm
    · exact ⟨mb, hmb, byteBits_ptrs hm⟩
  · split at hq <;> simp [bvPtrs] at hq

theorem byteValue_ptrs {sz : positive} {dbs : List memory_byte} {bv : dvalue_bv sz}
    (h : memory_bytes_to_byte_value sz dbs = raise_ret bv) :
    ∀ q ∈ bvPtrs bv, ∃ mb ∈ dbs, q ∈ mbPtrs mb := by
  unfold memory_bytes_to_byte_value at h
  split at h
  · rename_i p k' hs
    split at h
    · cases h; intro q hq
      simp only [bvPtrs, List.mem_singleton] at hq
      subst hq; exact slice_ptr hs
    · cases h; exact bitsValue_ptrs sz dbs
  · cases h; exact bitsValue_ptrs sz dbs

theorem deepP_base_nil {x : dvalue_base} (h1 : ∀ p, x ≠ DVALUE_Pointer p)
    (h2 : ∀ sz bv, x ≠ DVALUE_B sz bv) : dvPtrsDeep (DVALUE_Base x) = [] := by
  cases x <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _)

/-- A base value read from `dbs` carries only pointers of `dbs`, or address-built ones. -/
theorem base_deepP {dbs : List memory_byte} {b : dtyp_base} {x : dvalue_base}
    (h : memory_bytes_to_dvalue_base dbs b = raise_ret x) : FromBytesP dbs (dvPtrsDeep (DVALUE_Base x)) := by
  cases b with
  | DTYPE_Pointer =>
    simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at h
    obtain ⟨y, hy, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h; exact fromBytesP_nil _
    | some p =>
      cases h
      intro q hq
      simp only [dvPtrsDeep, List.mem_singleton] at hq
      subst hq
      exact ptr_from hy
  | DTYPE_B sz =>
    simp only [memory_bytes_to_dvalue_base] at h
    split at h
    · cases h; exact fromBytesP_nil _
    · obtain ⟨bv, hbv, hy⟩ := eou_bind_ret h
      split at hy
      · cases hy; exact fromBytesP_nil _
      · cases hy; intro q hq; exact .inl (byteValue_ptrs hbv q hq)
  | _ =>
    rw [deepP_base_nil (base_not_ptr (by simp) h) (base_not_B (by simp) h)]
    exact fromBytesP_nil _

/-- The elements of an unpacked vector carry only pointers of its bits' pointer bits. -/
theorem packed_deepP {tb : dtyp_base} {m : positive} {e : dvalue} {q : VPtr} :
    ∀ (n : Nat) (bits : List memory_bit), e ∈ packed_bits_to_elts tb m n bits → q ∈ dvPtrsDeep e →
      ∃ i, Bit_ptr q i ∈ bits
  | 0, _, h, _ => by simp [packed_bits_to_elts] at h
  | n + 1, bits, h, hk => by
    rw [packed_bits_to_elts] at h
    rcases List.mem_cons.1 h with rfl | h
    · unfold packed_bits_to_dvalue at hk
      split at hk
      · split at hk
        · simp [dvPtrsDeep] at hk
        · split at hk
          · simp [dvPtrsDeep, bvPtrs] at hk
          · obtain ⟨i, hm⟩ := mem_mbitPtrs.1 (by simpa [dvPtrsDeep, bvPtrs] using hk)
            exact ⟨i, mem_of_mem_lu_take hm⟩
      · split at hk <;> simp [dvPtrsDeep] at hk
    · obtain ⟨i, hm⟩ := packed_deepP n _ h hk
      exact ⟨i, mem_of_mem_lu_drop hm⟩

theorem fromBytesDP_canon {dbs : List memory_byte} {dt : dtyp} {vs : List dvalue}
    (h : FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL vs)) : FromBytesP dbs (dvPtrsDeep (canonicalize_agg dt vs)) :=
  fun q hq => by
    obtain ⟨v, hv, hq⟩ := ptrs_canon hq
    exact h q (mem_dvPtrsDeepL_iff.2 ⟨v, hv, hq⟩)

theorem fromBytesDP_cons {dbs : List memory_byte} {v : dvalue} {vs : List dvalue}
    (h1 : FromBytesP dbs (dvPtrsDeep v)) (h2 : FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL vs)) :
    FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL (v :: vs)) := fun q hq => by
  simp only [dvPtrsDeep.dvPtrsDeepL, List.mem_append] at hq
  rcases hq with hq | hq
  · exact h1 q hq
  · exact h2 q hq

theorem deser_ptrsD_gen : ∀ (dbs : List memory_byte) (dt : dtyp) (v : dvalue),
    memory_bytes_to_dvalue dbs dt = raise_ret v → FromBytesP dbs (dvPtrsDeep v) := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs →
        FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL vs))
    (motive3 := fun np s t n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs →
        FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL vs))
    (motive4 := fun np s t ssz n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs →
        FromBytesP dbs (dvPtrsDeep.dvPtrsDeepL vs))
  with
  | case1 =>
    rename_i h; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h; cases h
    exact fromBytesP_nil _
  | case2 np pad off dbs dt dts _ _ _ _ _ _ ihf ihr =>
    rename_i vs h
    rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    refine fromBytesDP_cons ?_ (fromBytesP_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_drop h))
      (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [ptrs_poison]; exact fromBytesP_nil _
    · exact fromBytesP_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_take h)) (ihf f hf)
  | case3 dbs b =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      exact fromBytesP_mono (fun _ h => mem_of_mem_lu_take h) (base_deepP hb)
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [ptrs_poison]; exact fromBytesP_nil _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h
    intro q hq
    obtain ⟨e, he, hq⟩ := ptrs_canon hq
    obtain ⟨i, hm⟩ := packed_deepP _ _ he hq
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hm
    rcases getBits_ptr _ _ _ hm with hm | ⟨mb, hmb, hm⟩
    · cases hm
    · exact .inl ⟨mb, hmb, byteBits_ptrs hm⟩
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact fromBytesDP_canon (ih es hes)
  | case7 dbs pk fs off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [ptrs_poison]; exact fromBytesP_nil _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact fromBytesDP_canon (ih es hl)
    | _ => rw [hl] at h; cases h
  | case9 np st t n off dbs _ ih =>
    rename_i vs h
    exact ih vs (by unfold memory_bytes_to_dvalue.array_elts_to_dvalue at h; exact h)
  | case10 =>
    rename_i h; rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h; cases h
    exact fromBytesP_nil _
  | case11 np st t ssz off dbs n ihe ihr =>
    rename_i vs h
    rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    refine fromBytesDP_cons ?_ (fromBytesP_mono (fun _ h => mem_of_mem_lu_drop h) (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [ptrs_poison]; exact fromBytesP_nil _
    · exact fromBytesP_mono (fun _ h => mem_of_mem_lu_take h) (ihe f hf)

/-- **Deserialisation takes its pointers from the bytes**: every deep pointer of
`memory_bytes_to_dvalue dbs dt` is a pointer of a byte of `dbs`, or has empty provenance (an
address-built pointer). No premise. -/
theorem deser_ptrsDeep {dbs : List memory_byte} {dt : dtyp} {v : dvalue}
    (h : memory_bytes_to_dvalue dbs dt = raise_ret v) :
    ∀ q ∈ dvPtrsDeep v, (∃ mb ∈ dbs, q ∈ mbPtrs mb) ∨ q.2 = some [] :=
  deser_ptrsD_gen dbs dt v h

end Deser

/-! ## The arms -/

section Arms
open Equiv.Sim.VInstr Equiv.Whole.RelF4 Vellvm.Semantics.EOU
variable {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}

/-- **The stored-value case at every arm position**: `StoreNW F x` whenever `NWHyps p F x`. -/
def storeNW_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x : VPos), NWHyps p F x → StoreNW F x

/-- **`%id = load t, pa`** keeps the locals clause: the bytes read are `x`'s, so `MemNW x` and
`deser_ptrsDeep` apply to the result. -/
def locals_load_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (id : raw_id) (t : dtyp)
    (pa : dtyp × exp dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
    (c : code dtyp), NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = ((.IId id, INSTR_Load t pa anns), md) :: c → LocalsNW y

/-- **`store`** keeps the locals clause: it binds no local. -/
def locals_store_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (F : FTab) (x y : VPos) (iid : instr_id) (v pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
    NWHyps p F x → VStep6 (lower p) F x y →
    x.top.code = ((iid, INSTR_Store v pa anns), md) :: c → LocalsNW y

/-- **`StoreNW` at every arm position**: the stored operand is an F5 atom
(`ArgvSealedStepF6.opd_atom_mentions`), so its value has no provenance-`none` pointer at any depth
(`nw_eval`), and `ser_ptrsDeep` carries that to every byte of its serialisation. -/
theorem storeNW (hH : NWHyps p F x) : StoreNW F x := by
  intro t ev v bs ⟨id, pa, anns, md, c, hcode, he⟩ hb mb hm q hq
  have ho : (t, ev) ∈ Equiv.Corr.instrOpdsD (INSTR_Store (t, ev) pa anns) := by
    simp [Equiv.Corr.instrOpdsD]
  have hat := (Equiv.Whole.ArgvSealedStepF6.opd_atom_mentions hH.inF6 hH.reach hcode ho).1
  exact nw_eval hH.inv hat he q (ser_ptrsDeep hb mb hm q hq)

theorem storeNW_proof : storeNW_stmt := fun _ _ _ hH => storeNW hH

/-- **`%id = load t, pa`**: the load keeps memory and returns `memory_bytes_to_dvalue bs t` for
bytes `bs` read from `x`'s memory (`LoadPtrsF6.load_bytes`); each deep pointer of the result is a
pointer of such a byte (`MemNW x`) or has provenance `some []` (`deser_ptrsDeep`). -/
theorem locals_load (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {t : dtyp} {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hcode : x.top.code = ((.IId id, INSTR_Load t pa anns), md) :: c) :
    LocalsNW y := by
  obtain ⟨hrun, htop, hcal⟩ := Equiv.Whole.ArgvSealedF6.vstep6_load hxy hcode
  obtain ⟨pt, e⟩ := pa
  have hx4 := Equiv.Whole.F6.reach4_of_reach6 hH.reach
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    Equiv.Whole.PrefixLockDefBmap.Reach4.head_in_def hx4 hcode
  have hi0 : ((IId id, INSTR_Load t (pt, e) anns), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  have hvb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0
  have hmd := Equiv.Whole.UBFreeF4VecPadOnly.MemStep.loadMdNone_of_posOnly md
    (Equiv.Whole.ArgvSealedF6.instrMd_of_inF6 hH.inF6 hd0 hvb hi0)
  have ho : (pt, e) ∈ Equiv.Corr.instrOpdsD (INSTR_Load t (pt, e) anns) := by
    simp [Equiv.Corr.instrOpdsD]
  have hat := Equiv.Whole.ArgvSealedF6.atomD5_of_opd hH.inF6 hd0 hvb hi0 ho
  obtain ⟨a, σ', v, -, hR, hy⟩ :=
    Equiv.Whole.ArgvSealedF6.load_run5 F _ id t pt e anns md x.top.va x.st y.st hmd hat hrun
  -- the loaded value's deep pointers come from `x`'s bytes, or have provenance `some []`
  have hv : ∀ r ∈ dvPtrsDeep v, r.2 ≠ none := by
    have hR' := hR
    simp only [handle_memoryM] at hR'
    split at hR'
    · rename_i pa'
      obtain ⟨bs, hm, hsrc⟩ := Equiv.Sim.LoadPtrsF6.load_bytes (p := pa') hR
      intro r hr
      rcases deser_ptrsDeep hm r hr with ⟨mb, hmb, hr'⟩ | hr'
      · obtain ⟨z, o, hz, -⟩ := hsrc mb hmb
        exact hH.inv.2.1 z mb o hz r hr'
      · rw [hr']; simp
    · cases hR'
  refine localsNW_top (by simp [htop]) hcal (fun z w hz => ?_) hH.inv.1
  rw [hy, Equiv.Sim.VInstr.locals_withLocals] at hz
  by_cases hj : id = z
  · subst hj
    rw [Equiv.Sim.RMLaw.lookup_add_eq] at hz
    cases hz
    exact .inl hv
  · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hj] at hz
    exact .inr hz

theorem locals_load_proof : locals_load_stmt :=
  fun _ _ _ _ _ _ _ _ _ _ hH hxy hcode => locals_load hH hxy hcode

/-- **`store`** (`ArgvSealedStepF6.locals_store`'s route): `store_run5` keeps the locals. -/
theorem locals_store (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) {iid : instr_id}
    {v pa : dtyp × exp dtyp} {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp} (hcode : x.top.code = ((iid, INSTR_Store v pa anns), md) :: c) :
    LocalsNW y := by
  obtain ⟨hb, hcs, hrun⟩ := Equiv.Whole.ArgvSealedStepF6.instr_step_of hxy hcode rfl rfl rfl
  have hl : locals y.st = locals x.st := by
    obtain ⟨d, hd, b, hbk, hi⟩ :=
      Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hH.reach) hcode
    obtain ⟨env, G, C, envX, ha, id, ins, hi1, hX⟩ :=
      Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hbk hi
    simp only [Prod.mk.injEq] at hi1
    obtain ⟨hid, hins⟩ := hi1
    simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
    cases ins <;> simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap,
      reduceCtorEq] at hins
    rename_i v0 pa0 anns0
    rcases v0 with ⟨t0, e0⟩
    rcases pa0 with ⟨pt0, pe0⟩
    injection hins with h1 h2 h3
    subst hid h1 h2 h3
    cases iid with
    | IId _ =>
      rcases hX with (h | h) | ⟨-, h⟩ <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
    | IVoid n =>
      rcases hX with (h | h) | ⟨-, h⟩
      · simp [Equiv.Fragment.instrOk] at h
      · simp at h
      simp only [Equiv.FragX.instrF3, Bool.and_eq_true] at h
      have hpt := Equiv.Corr.LowerF3.ptrD_ft env pt0 h.1.1.2
      have hv := Equiv.Corr.LowerF5.atomD5_ft env envX.gl e0
        (Equiv.Whole.F6MemTyping.atomX6_5 _ _ h.1.1.1.2)
      have hpe := Equiv.Corr.LowerF5.atomD5_ft env envX.gl pe0
        (Equiv.Whole.F6MemTyping.atomX6_5 _ _ h.1.2)
      generalize Vellvm.Syntax.TypToDtyp.typ_to_dtyp env pt0 = pt' at hpt hrun
      have hpt' : pt' = .DTYPE_Base .DTYPE_Pointer := by
        cases pt' <;> simp [Equiv.Corr.ptrD] at hpt
        rename_i b; cases b <;> simp at hpt ⊢
      subst hpt'
      obtain ⟨w, a, σ', -, -, hs⟩ :=
        Equiv.Whole.F6MemTyping.store_run5 F envX.gl n _ _ _ _ md x.top.va x.st y.st hv hpe hrun
      rw [hs]; rfl
  exact localsNW_top hb hcs (fun _ _ hz => .inr (hl ▸ hz)) hH.inv.1

theorem locals_store_proof : locals_store_stmt :=
  fun _ _ _ _ _ _ _ _ _ _ hH hxy hcode => locals_store hH hxy hcode

end Arms

/-! ## Rule 6 -/

section Examples
open Vellvm.Semantics.EOU

/-- The pointer chunk of `F6MemTyping.ser_aids_needs_noBV`: a `DVALUE_B 8` leaf holding byte 0 of
the pointer `(0, some [7])`. -/
def bChunk : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0))

theorem ser_bChunk :
    dvalue_to_memory_bytes (DTYPE_Base (DTYPE_B 8)) bChunk none =
      raise_ret [memory_byte_of_dvalue_bv
        (BYTE_Pointer (bit_sz := 8) (Z.ofInt 0, some [N.ofNat 7]) 0) 0] := by
  have hs : Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base (DTYPE_B 8)) = 1 := by
    decide +kernel
  simp only [bChunk, dvalue_to_memory_bytes, acc_dvalue_to_memory_bytes_h,
    acc_memory_bytes_of_dvalue_base, accumulate_padding, hs]
  rfl

/-- The chunk's byte. -/
def bByte : memory_byte :=
  memory_byte_of_dvalue_bv (BYTE_Pointer (bit_sz := 8) (Z.ofInt 0, some [N.ofNat 7]) 0) 0

/-- **`ser_ptrsDeep` instance**: the serialised chunk's byte carries `(0, some [7])`, and the
lemma places it among `bChunk`'s deep pointers. -/
theorem ser_ptrsDeep_inst :
    (Z.ofInt 0, some [N.ofNat 7]) ∈ mbPtrs (BYTE_Pointer (Z.ofInt 0, some [N.ofNat 7]) 0) ∧
      (Z.ofInt 0, some [N.ofNat 7]) ∈ dvPtrsDeep bChunk :=
  ⟨by simp [mbPtrs],
    ser_ptrsDeep ser_bChunk bByte (List.mem_singleton_self _) _ (by simp [bByte, memory_byte_of_dvalue_bv, mbPtrs])⟩

/-- **Mutation: the shallow form fails.** With `RelF3.dvPtrs` (which skips `DVALUE_B` leaves) in
place of `dvPtrsDeep`, `ser_ptrsDeep`'s conclusion is false at `bChunk`. -/
theorem not_ser_ptrs_shallow :
    ¬ ∀ (dt : dtyp) (v : dvalue) (bs : List memory_byte),
      dvalue_to_memory_bytes dt v none = raise_ret bs →
      ∀ mb ∈ bs, ∀ q ∈ mbPtrs mb, q ∈ Equiv.Whole.RelF3.dvPtrs v := by
  intro h
  have := h _ _ _ ser_bChunk bByte (List.mem_singleton_self _) (Z.ofInt 0, some [N.ofNat 7])
    (by simp [bByte, memory_byte_of_dvalue_bv, mbPtrs])
  simp [bChunk, Equiv.Whole.RelF3.dvPtrs] at this

end Examples

end Equiv.Whole.F6FullNoInbF6a

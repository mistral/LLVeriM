import Equiv.Ops.AccBytesInduct
import Equiv.Whole.RelF6
import Equiv.Ops.MemInvInitF4V

/-!
# `PtrBytesOk` at F6's entry

`MemF6.lock` is `LockF6 μ σ m = PtrBytesOk μ σ ∧ FragsIn m` (`RelF6.lean`). `FragsIn` holds at every
well-formed memory (`FragsIn.of_wf`). This file proves the Vellvm half, `PtrBytesOk`, at `@main`'s
entry: every pointer byte of Vellvm's memory holds an in-range pointer with a provenance.

The proof is an invariant on Vellvm's bytes, independent of LLVM2Lean:

* **`PtrBytesP P M`**: every `BYTE_Pointer p i` byte of the memory `M` has `P p`.
* **Serialisation** (`ser_leafP`): `dvalue_to_memory_bytes dt v` writes a pointer byte only for a
  pointer leaf of `v` (`DVALUE_Pointer p`, or a byte-type leaf `DVALUE_B (BYTE_Pointer p _)`); packed
  vectors and padding write none. So if every pointer leaf of `v` has `P` (`LeafP P v`), every byte
  of the serialisation has it (by `acc_dvalue_to_memory_bytes_h`'s own induction principle, as
  `F6MemTyping.acc_allNP`, of which this is the generalisation from
  "no pointer" to "pointers satisfying `P`").
* **Steps**: a `store` of a `LeafP P` value (`ptrBytesP_store`, through `RelF4.store_kept`), and
  allocations, which write poison (`ptrBytesP_allocs`), keep `PtrBytesP P`.
* **The entry run** (`ptrBytesP_vsplit`): along `VSplit` (`build_main_args`' state `a4`, the
  allocations, then one store per global initialiser) `PtrBytesP P` holds at `s0` for every `P`
  that holds of `argv`'s string pointer `(16, some [2])` and of every stored initialiser's leaves.
* **`ptrBytesOk_of_P`**: `PtrBytesP P` with `P p → InRange64 p ∧ p.2 ≠ none` gives `PtrBytesOk`.

For F6 initialisers the leaves are `null = (0, some [])` (`EXP_Null`, `zeroinitializer` at `ptr`)
and `@g`, bound in the global environment at an address that `GlobalsLow` bounds
(`GInitLeaves6`). `argv`'s pointers are `(8, some [1])` and `(16, some [2])`.
-/

namespace Equiv.Whole.PtrBytesInitF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU
open Equiv.Bridge (VPtr VState MemMap)
open Equiv.Ops (memV PtrBytesOk)
open Equiv.Bridge (InRange64)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Pointer leaves -/

/-- A scalar's pointer leaves have `P`: a pointer, or a byte-type value holding a pointer chunk. -/
def BaseP (P : VPtr → Prop) : dvalue_base → Prop
  | DVALUE_Pointer p => P p
  | DVALUE_B _ (BYTE_Pointer p _) => P p
  | _ => True

mutual
/-- **Every pointer leaf of `v` has `P`.** -/
def LeafP (P : VPtr → Prop) : dvalue → Prop
  | DVALUE_Base b => BaseP P b
  | DVALUE_Struct _ fs => LeafPL P fs
  | DVALUE_Array _ es => LeafPL P es
/-- `LeafP`, for each element. -/
def LeafPL (P : VPtr → Prop) : List dvalue → Prop
  | [] => True
  | v :: vs => LeafP P v ∧ LeafPL P vs
end

mutual
/-- `LeafP` is monotone in its pointer predicate. -/
theorem leafP_mono {P Q : VPtr → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ v : dvalue, LeafP P v → LeafP Q v
  | .DVALUE_Base b, h => by
    cases b with
    | DVALUE_Pointer a => exact hPQ a h
    | DVALUE_B n x =>
      cases x with
      | BYTE_Pointer a i => exact hPQ a h
      | _ => trivial
    | _ => trivial
  | .DVALUE_Struct _ fs, h => leafPL_mono hPQ fs h
  | .DVALUE_Array _ es, h => leafPL_mono hPQ es h
/-- `leafP_mono`, for each element. -/
theorem leafPL_mono {P Q : VPtr → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ vs : List dvalue, LeafPL P vs → LeafPL Q vs
  | [], _ => trivial
  | v :: vs, h => ⟨leafP_mono hPQ v h.1, leafPL_mono hPQ vs h.2⟩
end

/-- A memory byte that is a pointer chunk only of a pointer with `P`. -/
def PB (P : VPtr → Prop) (b : memory_byte) : Prop := ∀ p i, b = BYTE_Pointer p i → P p

/-- Every byte of `bs` has `PB P`. -/
def AllPB (P : VPtr → Prop) (bs : List memory_byte) : Prop := ∀ b ∈ bs, PB P b

section Ser
variable {P : VPtr → Prop}

theorem allPB_append {a b : List memory_byte} (ha : AllPB P a) (hb : AllPB P b) : AllPB P (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem pb_poison : PB P poison_memory_byte := fun _ _ h => by
  simp [poison_memory_byte] at h

theorem allPB_poison (n : N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine allPB_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx]; exact pb_poison

theorem allPB_padding (o : N) (a : Option N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact allPB_poison _ h

theorem allPB_padding_bytes (o n : N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_padding_bytes o n acc).2 := allPB_poison _ h

theorem pb_baseGen {dv : dvalue_base} (hc : BaseP P dv) (j : N) : PB P (Equiv.Ops.baseGen dv j) := by
  intro p i he
  cases dv with
  | DVALUE_Pointer q =>
    simp only [Equiv.Ops.baseGen] at he
    cases he; exact hc
  | DVALUE_B sz bv =>
    cases bv with
    | BYTE_Pointer q k =>
      simp only [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv] at he
      cases he; exact hc
    | BYTE_I x => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv] at he
    | BYTE_Mixed bits => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv] at he
  | DVALUE_I sz x => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv] at he
  | _ => simp [Equiv.Ops.baseGen, poison_memory_byte] at he

theorem allPB_base (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : BaseP P dv) (h : AllPB P acc) :
    AllPB P (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine allPB_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := pb_baseGen hc (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem pb_of_bits (bits : List memory_bit) : PB P (memory_byte_of_bits bits) := by
  intro pp idx h
  unfold memory_byte_of_bits at h
  split at h <;> cases h

theorem allPB_bits : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte}, AllPB P acc →
    AllPB P (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, h => h
  | n + 1, bits, acc, h => by
    unfold acc_bits_to_memory_bytes
    refine allPB_bits n _ (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact pb_of_bits _
    · exact h x hx

theorem allPB_bind {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → AllPB P r.2)
    (h : (bind c k : EOU _) = raise_ret r) : AllPB P r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

theorem leafPL_cons {v : dvalue} {vs : List dvalue} (h : LeafPL P (v :: vs)) : LeafP P v ∧ LeafPL P vs := by
  simpa [LeafPL] using h

/-- **Serialising a value whose pointer leaves have `P` appends only pointer bytes with `P`** (the
accumulator form, by the function's own induction principle). -/
theorem acc_allPB : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    LeafP P dv → AllPB P acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      AllPB P r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => LeafPL P fs → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → AllPB P r.2)
    (motive2 := fun dt dv o ta acc => LeafP P dv → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AllPB P r.2)
    (motive3 := fun ta vec dt es o acc => LeafPL P es → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → AllPB P r.2)
    (motive4 := fun ta dt ep es o acc => LeafPL P es → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop ta dt ep es o acc = raise_ret r →
        AllPB P r.2)
    ?s0 ?s1 ?s2 ?b0 ?b1 ?st0 ?st1 ?st2 ?ar0 ?ar1 ?ar2 ?ar3 ?ex ?l0 ?l1 dt dv o ta acc
  case s0 =>
    intro ta pad o acc o1 acc1 hp _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1] at h
    simp only [hp] at h
    cases h
    exact allPB_padding _ _ (by simpa [hp] using allPB_padding o pad ha)
  case s1 =>
    intro ta pad o acc f fs dt dts a o1 acc1 hp ihf ihs hc ha r h
    obtain ⟨hcf, hcs⟩ := leafPL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    simp only at h
    generalize hX : (accumulate_padding o _ acc) = X at h
    have hXa : AllPB P X.2 := by rw [← hX]; exact allPB_padding _ _ ha
    have hX' : X = (o1, acc1) := hX.symm.trans hp
    subst hX'
    refine allPB_bind (fun b hb r' h' => ?_) h
    have hb := ihf hcf hXa b hb
    exact ihs _ _ hcs (allPB_padding_bytes _ _ hb) r' h'
  case b0 =>
    intro o ta acc dtb dv o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allPB_base dtb dv o (by simpa [LeafP] using hc) ha
    rw [hb] at this
    exact allPB_padding _ _ this
  case b1 =>
    intro dv o ta acc dtb hne hc ha r h
    cases dv with
    | DVALUE_Base b => exact (hne b rfl).elim
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case st0 =>
    intro o ta acc p dts p' fs pad ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only at h
    exact ih (by simpa [LeafP] using hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allPB_padding_bytes o (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
    rw [hb] at this
    exact allPB_padding _ _ this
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
    refine allPB_bind (fun b _ r' h' => ?_) h
    cases h'
    exact allPB_padding _ _ (allPB_bits _ _ ha)
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (by simpa [LeafP] using hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allPB_padding_bytes o (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
    rw [hb] at this
    exact allPB_padding _ _ this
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
    exact allPB_padding _ _ ha
  case l1 =>
    intro ta dt ep o acc e es ihe ihs hc ha r h
    obtain ⟨hce, hcs⟩ := leafPL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    simp only at h
    refine allPB_bind (fun b hb r' h' => ?_) h
    exact ihs _ _ hcs (allPB_padding_bytes _ _ (ihe hce ha b hb)) r' h'
  case s2 =>
    intro ta pad fs dts o acc h1 h2 hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    split at h
    · exact (h1 rfl rfl).elim
    · exact (h2 _ _ _ _ rfl rfl).elim
    · cases h

/-- **Vellvm's serialisation writes only pointer bytes of the value's pointer leaves.** -/
theorem ser_leafP {dt : dtyp} {v : dvalue} {bs : List memory_byte} (hc : LeafP P v)
    (h : dvalue_to_memory_bytes dt v none = raise_ret bs) : AllPB P bs := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 none [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_allPB dt v 0 none [] hc (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

end Ser

/-! ## The memory invariant and its steps -/

/-- **Every pointer byte of `M` holds a pointer with `P`.** -/
def PtrBytesP (P : VPtr → Prop) (M : memory) : Prop :=
  ∀ (z : Z) (p : VPtr) (i : N) (o : Option N), read_byte_raw_mem M z = some (BYTE_Pointer p i, o) → P p

theorem PtrBytesP.mono {P Q : VPtr → Prop} {M : memory} (h : PtrBytesP P M) (hPQ : ∀ p, P p → Q p) :
    PtrBytesP Q M := fun z p i o hz => hPQ p (h z p i o hz)

/-- **A `store` of a value whose pointer leaves have `P`** keeps `PtrBytesP P`. -/
theorem ptrBytesP_store {P : VPtr → Prop} (s : VState) (dt : dtyp) (a v : dvalue) {s' : VState}
    {u : Unit} (hc : LeafP P v)
    (h : Equiv.Ops.runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt a v)) s =
      raise_ret (s', u))
    (hP : PtrBytesP P (memV s)) : PtrBytesP P (memV s') := by
  obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept s dt a v h
  have hn := ser_leafP hc hbs
  intro z p i o hz
  rcases hk z (BYTE_Pointer p i, o) hz with h | h
  · exact hP z p i o h
  · exact hn _ h p i rfl

/-- **Initialiser stores** whose values' pointer leaves have `P` keep `PtrBytesP P`. -/
theorem ptrBytesP_stores {P : VPtr → Prop} {σ σ' : VState} {ws}
    (h : Equiv.Ops.MainEntryF4.VStores σ ws σ') (hc : ∀ w ∈ ws, LeafP P w.2.2)
    (hP : PtrBytesP P (memV σ)) : PtrBytesP P (memV σ') := by
  induction h with
  | nil => exact hP
  | cons dt a aid v hrun _ ih =>
    exact ih (fun w hw => hc w (List.mem_cons_of_mem _ hw))
      (ptrBytesP_store _ dt _ v (hc _ List.mem_cons_self) hrun hP)

/-- Allocations of poison bytes keep `PtrBytesP P`. -/
theorem ptrBytesP_allocStacks {P : VPtr → Prop} :
    ∀ (s : VState) (ys : List Equiv.Ops.AllocE), PtrBytesP P (memV s) →
      PtrBytesP P (memV (s.allocStacks ys))
  | s, [], h => h
  | s, x :: ys, h => by
    refine ptrBytesP_allocStacks _ ys ?_
    intro z p i o hz
    rcases Equiv.Ops.read_allocStack_poison s x z with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hz
      simp [poison_memory_byte] at hz
    · rw [e] at hz; exact h z p i o hz

end Equiv.Whole.PtrBytesInitF6

namespace Equiv.Whole.PtrBytesInitF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (VPtr VState MemMap InRange64)
open Equiv.Ops (memV PtrBytesOk)
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The entry run -/

theorem ptrBytesP_vallocs {P : VPtr → Prop} {s s' : VState} {ys} (h : Equiv.Ops.VAllocs s ys s')
    (hP : PtrBytesP P (memV s)) : PtrBytesP P (memV s') := by
  have he := (Equiv.Ops.VAllocs.spec h).2.2.2.2.2
  have : memV s' = memV (s.allocStacks ys) := by simp only [memV, he]
  rw [this]; exact ptrBytesP_allocStacks s ys hP

/-- `build_main_args`' state `a4`: its only pointer bytes are `argv`'s, pointing at the string. -/
theorem ptrBytesP_a4 {P : VPtr → Prop} (hargv : P (Z.ofInt 16, some [N.ofNat 2])) :
    PtrBytesP P (memV Equiv.Ops.MemInvVOnlyExamples.a4) := by
  intro z p i o hz
  rw [Equiv.Ops.MemInvInitMain.a4_ptr hz]; exact hargv

/-- **`PtrBytesP` along Vellvm's run to `@main`**: it holds at `s0` if it holds of `argv`'s string
pointer and of every stored initialiser's pointer leaves. -/
theorem ptrBytesP_vsplit {q : Vellvm.Syntax.CFG.mcfg dtyp} {s0 : FusedS} {sD sA : VState}
    {ysD ysG ws} (h : Equiv.Ops.MemInvInitF4.VSplit q s0 sD sA ysD ysG ws) {P : VPtr → Prop}
    (hargv : P (Z.ofInt 16, some [N.ofNat 2])) (hini : ∀ w ∈ ws, LeafP P w.2.2) :
    PtrBytesP P (memV s0.1) :=
  ptrBytesP_stores h.stores hini
    (ptrBytesP_vallocs h.allocsG (ptrBytesP_vallocs h.allocsD (ptrBytesP_a4 hargv)))

/-- The same, with the initialisers stated per global (`ws_eq`). -/
theorem ptrBytesP_vsplit_globals {q : Vellvm.Syntax.CFG.mcfg dtyp} {s0 : FusedS}
    {sD sA : VState} {ysD ysG ws} (h : Equiv.Ops.MemInvInitF4.VSplit q s0 sD sA ysD ysG ws)
    {P : VPtr → Prop} (hargv : P (Z.ofInt 16, some [N.ofNat 2]))
    (hini : ∀ g ∈ q.m_globals, LeafP P (Equiv.Ops.GInitF4.iniOf g).1) :
    PtrBytesP P (memV s0.1) := by
  refine ptrBytesP_vsplit h hargv fun w hw => ?_
  rw [h.ws_eq] at hw
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
  exact hini _ (List.of_mem_zip hgy).1

/-- **`PtrBytesOk` from `PtrBytesP`** at a predicate that gives range and provenance. -/
theorem ptrBytesOk_of_P {P : VPtr → Prop} (hP : ∀ p, P p → InRange64 p ∧ p.2 ≠ none) (μ : MemMap)
    {s : VState} (h : PtrBytesP P (memV s)) : PtrBytesOk μ s :=
  fun x p i _ _ hx _ => hP p (h x p i _ hx)

end Equiv.Whole.PtrBytesInitF6

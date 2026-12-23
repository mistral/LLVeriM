import Equiv.Ops.AccBytesInduct
import Equiv.Sim.MemIntrF6Set

/-!
# `store` at F6, the memory step

The `store` part of `StoreStep6`. At F6 a `store` may write pointers
(`memTyOk` admits `ptr` from level 6), so `MemF6`'s lock is no longer kept by "no pointer byte is
written" (`MemIntrF6Set.MemF6.fill`). It is kept by a per-leaf fact on the stored value:

* `ser_ptrs`: Vellvm's serialisation (`dvalue_to_memory_bytes`) of a value with no `DVALUE_B` leaf
  (`noBV`) writes only pointer bytes `BYTE_Pointer a i` with `a` a pointer leaf of the value
  (`F6.ptrLeaves`). Generalising `F6MemTypingSer.ser_noPtr` from "no pointer byte" to "every
  pointer byte satisfies `P`".
* `noBV_of_valRel`: a value related by `ValRel` has no `DVALUE_B` leaf.
* `MemF6.write`: `MemF6` after a write of bytes on both sides of `MemF6.fill`'s shape, every new
  Vellvm pointer byte holding an in-range pointer with a provenance (`PtrBytesOk`'s condition).
* `copyL_store`: LLVM2Lean's successful `Mem.store` is a write inside one block (`CopyL`).
* `MemF6.store`: `MemF6` after a successful `store` on both sides, given that every pointer leaf
  of the stored value is in range with a provenance (`hleaf`).
* `store_step6`: the per-instruction memory step: UB or oom on both sides, or `MemF6`,
  `LocalsLive4` and `GlobalsLive4` at the new states (as `MemIntrF6Set.memset_step6`).

`hleaf` is where the run hypotheses enter: `InRange64` is `RunHypF6`'s `StoreInRange` (no
`BadStoreRange` at a reachable store) and `a.2 ≠ none` comes, at `InF6`, from `Mid6`'s
`LocalsLiveF6` (L0): no `noprov` value is stored, so no wildcard provenance (`RelF6`'s open
point 2). For a store of a pointer-free type it is vacuous (`hleaf_of_nil`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.InstrF6Store
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU
open LLVM2Lean.IR (Mem BlockId)
open Equiv.Whole.RelF6 (MemF6 LockF6 AdCarry)
open Equiv.Sim.MemIntrF6Copy (CopyL write_shape none_setRange vlive_setRange vcover_setRange)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## 1. Vellvm's serialisation: every pointer byte is a pointer leaf's -/

mutual
/-- **No `DVALUE_B` leaf** (the byte type's carrier), through structs and arrays as `ptrLeaves`
(as in `F6Typing.noBV`). -/
def noBV : dvalue → Bool
  | DVALUE_Base (DVALUE_B _ _) => false
  | DVALUE_Base _ => true
  | DVALUE_Struct _ fs => noBVL fs
  | DVALUE_Array _ es => noBVL es
def noBVL : List dvalue → Bool
  | [] => true
  | v :: vs => noBV v && noBVL vs
end

variable (P : VPtr → Prop)

/-- Every pointer byte of `bs` holds a pointer satisfying `P`. -/
def AllPB (bs : List memory_byte) : Prop := ∀ b ∈ bs, ∀ pp idx, b = BYTE_Pointer pp idx → P pp

/-- No `DVALUE_B` leaf, and every pointer leaf satisfies `P`. -/
def CleanP (v : dvalue) : Prop := noBV v = true ∧ ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, P a

/-- `CleanP`, for each element. -/
def CleanPL (vs : List dvalue) : Prop :=
  noBVL vs = true ∧ ∀ a ∈ Equiv.Whole.F6.ptrLeaves.ptrLeavesL vs, P a

variable {P}

theorem cleanPL_cons {v : dvalue} {vs : List dvalue} (h : CleanPL P (v :: vs)) :
    CleanP P v ∧ CleanPL P vs := by
  obtain ⟨h1, h2⟩ := h
  simp only [noBVL, Bool.and_eq_true, Equiv.Whole.F6.ptrLeaves.ptrLeavesL, List.mem_append] at h1 h2
  exact ⟨⟨h1.1, fun a ha => h2 a (.inl ha)⟩, ⟨h1.2, fun a ha => h2 a (.inr ha)⟩⟩

theorem cleanP_struct {p : Bool} {fs : List dvalue} (h : CleanP P (DVALUE_Struct p fs)) :
    CleanPL P fs := by
  obtain ⟨h1, h2⟩ := h
  simp only [noBV, Equiv.Whole.F6.ptrLeaves] at h1 h2
  exact ⟨h1, h2⟩

theorem cleanP_array {p : Bool} {es : List dvalue} (h : CleanP P (DVALUE_Array p es)) :
    CleanPL P es := by
  obtain ⟨h1, h2⟩ := h
  simp only [noBV, Equiv.Whole.F6.ptrLeaves] at h1 h2
  exact ⟨h1, h2⟩

theorem allPB_append {a b : List memory_byte} (ha : AllPB P a) (hb : AllPB P b) :
    AllPB P (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem allPB_poison (n : N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine allPB_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx]
  intro pp idx he; simp [poison_memory_byte] at he

theorem allPB_padding (o : N) (a : Option N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact allPB_poison _ h

theorem allPB_padding_bytes (o n : N) {acc : List memory_byte} (h : AllPB P acc) :
    AllPB P (accumulate_padding_bytes o n acc).2 := allPB_poison _ h

theorem allPB_base (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : CleanP P (DVALUE_Base dv)) (h : AllPB P acc) :
    AllPB P (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j pp idx, Equiv.Ops.baseGen dv j = BYTE_Pointer pp idx → P pp := by
    intro j pp idx he
    obtain ⟨h1, h2⟩ := hc
    cases dv <;> simp_all [Equiv.Ops.baseGen, noBV, Equiv.Whole.F6.ptrLeaves, memory_byte_of_dvalue_bv,
      poison_memory_byte]
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine allPB_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem allPB_bits : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte}, AllPB P acc →
    AllPB P (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, h => h
  | n + 1, bits, acc, h => by
    unfold acc_bits_to_memory_bytes
    refine allPB_bits n _ (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · intro pp idx he
      unfold memory_byte_of_bits at he
      split at he <;> cases he
    · exact h x hx

theorem allPB_bind {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → AllPB P r.2)
    (h : (bind c k : EOU _) = raise_ret r) : AllPB P r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

/-- **Serialising a value appends only pointer bytes of its pointer leaves** (the accumulator form,
by the function's own induction principle; `F6MemTypingSer.acc_allNP` with `P`). -/
theorem acc_allPB : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    CleanP P dv → AllPB P acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      AllPB P r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => CleanPL P fs → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r →
        AllPB P r.2)
    (motive2 := fun dt dv o ta acc => CleanP P dv → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AllPB P r.2)
    (motive3 := fun ta vec dt es o acc => CleanPL P es → AllPB P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r →
        AllPB P r.2)
    (motive4 := fun ta dt ep es o acc => CleanPL P es → AllPB P acc → ∀ r,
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
    obtain ⟨hcf, hcs⟩ := cleanPL_cons hc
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
    have := allPB_base dtb dv o hc ha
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
    exact ih (cleanP_struct hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allPB_padding_bytes o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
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
    exact ih (cleanP_array hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allPB_padding_bytes o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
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
    obtain ⟨hce, hcs⟩ := cleanPL_cons hc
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
theorem ser_ptrs {dt : dtyp} {v : dvalue} {bs : List memory_byte} (hc : CleanP P v)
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

mutual
/-- **A `ValRel`-related value has no `DVALUE_B` leaf** (`ValRel` has no byte-type case). -/
theorem noBV_of_valRel {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val},
    ValRel ι dt v w → noBV v = true
  | _, _, _, .int .. | _, _, _, .float .. | _, _, _, .double .. | _, _, _, .ptr .. | _, _, _, .none
  | _, _, _, .poison .. => rfl
  | _, _, _, .struct _ _ _ _ hf => by simp only [noBV]; exact noBVL_of_fields hf
  | _, _, _, .arr _ _ _ _ _ _ _ he => by simp only [noBV]; exact noBVL_of_elts he
  | _, _, _, .vec _ _ _ _ _ _ _ he => by simp only [noBV]; exact noBVL_of_elts he
theorem noBVL_of_fields {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val}, ValRelFields ι dts vs ws → noBVL vs = true
  | _, _, _, .nil => rfl
  | _, _, _, .cons hv hr => by simp only [noBVL, noBV_of_valRel hv, noBVL_of_fields hr, Bool.and_self]
theorem noBVL_of_elts {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List LLVM2Lean.IR.Val},
    ValRelElts ι dt vs ws → noBVL vs = true
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons hv hr => by simp only [noBVL, noBV_of_valRel hv, noBVL_of_elts hr, Bool.and_self]
end

/-! ## 2. `MemF6` after a write whose pointer bytes are in range with a provenance -/

/-- **`MemF6` after a write of bytes** on both sides (`MemF6.fill`'s shape), every Vellvm pointer
byte written holding an in-range pointer with a provenance (`hbs`, `PtrBytesOk`'s condition). -/
theorem MemF6.write {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m false Ad)
    (hI : MemInv μ σ' m') (a : Z) (aid : N) (bs : List memory_byte)
    (hbs : AllPB (fun p => InRange64 p ∧ p.2 ≠ none) bs) {u : Unit}
    (hw : runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u))
    (hL : CopyL m m') (hPF : PtrBytesFrag μ σ' m') : MemF6 μ σ' m' false Ad := by
  obtain ⟨hown, hσ⟩ := write_shape hM.inv.rel a aid bs hw
  have hms := hL.metaSame
  have hfr := hL.frames
  have hback : ∀ b k, m'.meta? b = some k → m.meta? b = some k := fun b k hk => by
    rw [← hms b]; exact hk
  have hP : PtrBytesOk μ σ' := by
    intro x p i aid' e hx he
    subst hσ
    change read_byte_raw_mem (setRange (memV σ) aid a.toInt bs) x = _ at hx
    rw [find_setRange] at hx
    split at hx
    · exact hbs _ (List.getElem_mem _) p i (Prod.mk.inj (Option.some.inj hx)).1
    · exact hM.lock.1 x p i aid' e hx he
  refine
    { inv := hI
      sb := hM.sb.of_metaSame hms
      nc := hM.nc.of_metaSame hms
      lock := ⟨hP, hL.fragsIn hM.lock.2.1, hPF⟩
      vab := ⟨fun aid' b base k hb hk => hM.vab.base aid' b base k hb (hback b k hk), ?_⟩
      padG := fun b o hp => by
        obtain ⟨k, hk, hs⟩ := hM.padG b o hp
        exact ⟨k, by rw [hms b]; exact hk, hs⟩
      addr := AdCarry.of_addr hM.addr fun b k' hk' => ⟨k', hback b k' hk', rfl, rfl⟩
      live := ?_
      owned := fun b k hk hs hl => by
        obtain ⟨fr, hf, hb⟩ := hM.owned b k (hback b k hk) hs hl
        exact ⟨fr, by rw [hfr]; exact hf, hb⟩
      vcover := ?_
      place := hM.place.of_fixed fun b k' hk' => ⟨k', (hms b) ▸ hk', rfl, id⟩
      glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_of_meta hM.glue.1 (hms 0),
        hM.glue.2.fixedKept hM.inv.rel.mapped fun b k hk => ⟨k, (hms b).trans hk, rfl⟩⟩
      heap := hM.heap.congr hms
      stackSz := hM.stackSz.congr hms }
  · subst hσ
    exact none_setRange hown _ hM.vab.zero
  · intro aid' b base hb
    subst hσ
    rw [vlive_setRange hown aid', hM.live aid' b base hb, hms b]
  · subst hσ
    exact vcover_setRange hM.vcover hown

/-! ## 3. `store` -/

section Store
open Vellvm.Semantics.LLVMEvents (Store)
open LLVM2Lean.IR (Ty Val encode)

/-- **LLVM2Lean's successful `store` is a write inside one block** (`CopyL`). -/
theorem copyL_store {m m' : Mem} {t : Ty} {p : LLVM2Lean.IR.PPtr} {w : Val} {al : Nat}
    (h : Mem.store m t p w al = .ok m') : CopyL m m' := by
  obtain ⟨q, k, -, -, -, hc, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok h
  obtain ⟨-, hk, -, -, -, hsz, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hc
  exact .inr ⟨_, _, _, k, hk, by rw [LLVM2Lean.IR.length_encode]; exact hsz, rfl⟩

/-- Vellvm's successful `store` is the `write_bytes` of the value's serialisation
(`runMemE_store_write` with the bytes named). -/
theorem runMemE_store_ser (s : VState) (dt : dtyp) (a : Z) (aid : N) (v : dvalue) {s' : VState}
    {u : Unit}
    (h : runMemE (handle_memoryM (Store dt (vptr (a, some [aid])) v)) s = .raise_ret (s', u)) :
    ∃ bs, dvalue_to_memory_bytes dt v none = .raise_ret bs ∧
      runMemE (write_bytes (a, some [aid]) bs) s = .raise_ret (s', u) := by
  simp only [handle_memoryM, write_dvalue, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift] at h
  revert h
  cases hb : dvalue_to_memory_bytes dt v none with
  | raise_ret bs => intro h; exact ⟨bs, rfl, h⟩
  | _ => intro h; cases h

/-- **The bytes a `store` writes put a fragment wherever Vellvm writes a pointer byte**
(`PtrBytesFragStep.FragFacing` on Vellvm's `dvalue_to_memory_bytes dt v none` and LLVM2Lean's
`encode t w`): `PtrBytesFrag.store`'s `hfr`, the third conjunct of `MemF6`'s lock after a store. -/
def StoreFragFacing (dt : dtyp) (v : dvalue) (t : Ty) (w : Val) : Prop :=
  ∀ vbs, dvalue_to_memory_bytes dt v none = .raise_ret vbs → FragFacing vbs (encode t w)

/-- **Named premise: serialisation puts a fragment wherever Vellvm writes a pointer byte**, for a
stored value whose LLVM2Lean side has no provenance-free pointer (`valNoprov w = false`, F6's
`NoNoprov`/(L4)). A closed statement about `ser_ok`'s two serialisations, taken as a premise of
`InstrF6Mem.storeStep6`. It is true: under
`ValRel`, a Vellvm pointer byte faces `ByteRel.frag` or `ByteRel.noprov`, and the latter needs an
LLVM2Lean `.noprov` leaf, which `valNoprov w = false` excludes. Its proof is `ser_ok`'s mutual
induction with that fact carried to the leaves. -/
def SerFragFacing : Prop :=
  ∀ (ι : PtrMap) (dt : dtyp) (v : dvalue) (t : Ty) (w : Val), ValRel ι dt v w → LayoutAgree dt t →
    ByteVecs t → t.storable = true → Equiv.Whole.RelF3.valNoprov w = false → StoreFragFacing dt v t w

/-- **`MemF6` after a successful `store`** on both sides, every pointer leaf of the stored value
being in range with a provenance (`hleaf`), and a fragment written wherever Vellvm writes a
pointer byte (`hfr`, for `PtrBytesFrag`). -/
theorem MemF6.store {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m (Ad := Ad))
    (hI : MemInv μ σ' m') (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t)
    (hst : t.storable = true) (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hleaf : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, InRange64 a ∧ a.2 ≠ none)
    (hfr : StoreFragFacing dt v t w)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64) (al : Nat) {u : Unit}
    (hr : runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) σ = .raise_ret (σ', u))
    (hL : Mem.store m t (.val (blockPtr b addr base)) w al = .ok m') : MemF6 μ σ' m' (Ad := Ad) := by
  obtain ⟨bs, hser, hw⟩ := runMemE_store_ser σ dt addr aid v hr
  exact MemF6.write hM hI addr aid bs (ser_ptrs ⟨noBV_of_valRel hv, hleaf⟩ hser) hw (copyL_store hL)
    (PtrBytesFrag.store μ σ m hM.inv.rel hM.lock.2.2 dt t hlay hbv hst v w hv addr aid b base hι hoff
      hfr hr hL)

/-- `hfr` for a scalar `ptr` store of a pointer with a block (`PPtr.val`): every byte LLVM2Lean
writes is a fragment. -/
theorem storeFragFacing_ptr (p : VPtr) (q : LLVM2Lean.IR.Ptr) :
    StoreFragFacing (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer p)) (.ptr 0)
      (.ptr (.val q)) := by
  intro vbs _
  refine fragFacing_of_allFrag ?_
  intro x hx
  simp only [encode, LLVM2Lean.IR.PPtr.encode, LLVM2Lean.IR.Ptr.frags_eq] at hx
  simp at hx
  rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
    exact ⟨_, _, _, rfl⟩

/-- `hleaf` is vacuous for a value with no pointer leaf (a store of a pointer-free type). -/
theorem hleaf_of_nil {v : dvalue} (h : Equiv.Whole.F6.ptrLeaves v = []) :
    ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, InRange64 a ∧ a.2 ≠ none := by
  rw [h]; intro a ha; cases ha

end Store

/-! ## 4. The per-instruction memory step -/

section Step
open Vellvm.Semantics.LLVMEvents (Store)
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (local_id)

/-- **F6's `store` memory step** (`MemInv.store` with `MemF6` for `MemInv`): UB or oom on both
sides, or `MemF6`, `LocalsLive4` and `GlobalsLive4` at the new states. Premises beyond
`MemInv.store`'s: `MemF6`, the liveness facts, and `hleaf` (module docstring). -/
theorem store_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (s : St)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (dt : dtyp) (t : Ty) (hlay : LayoutAgree dt t) (hbv : ByteVecs t) (hst : t.storable = true)
    (hpos : 0 < t.storeSize) (v : dvalue) (w : Val) (hv : ValRel μ.ι dt v w)
    (hadm : t.admits w = true)
    (hleaf : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, InRange64 a ∧ a.2 ≠ none)
    (hfr : StoreFragFacing dt v t w)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (al : Nat) (hacc : AccessOk s.mem (blockPtr b addr base) t.storeSize al (μ.size aid) true) :
    MemResultRel.Strict (fun (σ', _) (_, m') =>
        MemF6 μ σ' m' (Ad := Ad) ∧ LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m'))
      (runMemE (handle_memoryM (Store dt (vptr (addr, some [aid])) v)) σ)
      ((Mem.store s.mem t (.val (blockPtr b addr base)) w al).map ((), ·)) :=
  (MemInv.store μ σ s.mem hM.inv dt t hlay hbv hst hpos v w hv hadm addr aid b base hι hoff al
    hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL' hI => by
      obtain ⟨_, hL'', he⟩ := except_map_ok hL'; cases he
      exact ⟨MemF6.store hM hI dt t hlay hbv hst v w hv hleaf hfr addr aid b base hι hoff al hr hL'',
        Equiv.Sim.MemIntrF6Copy.keep_copy hL hG (copyL_store hL'')⟩

end Step

end Equiv.Sim.InstrF6Store

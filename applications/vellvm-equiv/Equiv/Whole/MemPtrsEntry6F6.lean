import Equiv.Ops.AccBytesInduct
import Equiv.Whole.MemPtrsEntryF6
import Equiv.Whole.EntryF6PtrLow
import Equiv.Ops.MemF3InitF4Live
import Equiv.Whole.EntryF6Examples
import Equiv.Ops.MemInvInitF4ModExamples

/-!
# `MemPtrsLive6` at `@main`'s entry without `NoPtrGlob6`

`MemPtrsEntryF6.memPtrsLive6_entry_va`/`_argc` read `ModF4`, which an F6 program has only under the
scope premise `NoPtrGlob6` (no global's initialiser holds a pointer). Here the same two entry
lemmas hold for every `InF6` program, given only the initialiser premise `GlobInitPtr6 (lower p)`
and the map fact `GlobsLive6` below.

The invariant of Vellvm's entry memory is `OwnPtr8 P`, `MemPtrsEntryF6.OwnClean8` generalised:
every byte has an owner, and every pointer of a byte not owned by `argv` (allocations 1 and 2) has
`P`. `OwnClean8` is `OwnPtr8 (fun _ => False)` (plus the allocation ids, which follow from the
pointers: `mbAids_sub_ptrs`). At `P := InitPtr6 (lower p) s0.2.2` a pointer is `null` or a
global's pointer in `s0`'s global environment (`EntryF6Ptr.InitPtr6`), and `GlobsLive6` makes a
global's pointer a `GlobalPtrE`: a mapped, alive, visible, unpadded global/const block. That is
`MemPtrsByte6`'s (L0), its `AdmAid6` by `GlobalConstAid`, and its block facts.

* `ownPtr8_s0`: `OwnPtr8 (InitPtr6 (lower p) s0.2.2)` at `VPre`'s state, through `vpre_split6'`:
  `build_main_args`' bytes are `argv`'s, allocations write owned poison, and an initialiser store
  writes the serialisation of `iniOf6 s0.2.2 g`, whose every pointer (including those inside a
  `DVALUE_B`'s bits) is `InitPtr6` (the F5 atom walk of `EntryF6PtrLeaves.atomLeaf6`, deep).
* `memPtrsLive6_entry_va6` / `memPtrsLive6_entry_argc6`: the two entry lemmas, at `lower p`.
* Rule 6: `ownPtr8_byteH` and its mutations (hand memories), and the corpus instance `ownPtr8_PB`
  (`entry_f4_ptrinit.ll`, where `ModF4` fails).

`GlobsLive6`'s discharge (`EntryF6Init.memF6InitMain0_of_F6` and
`memF6InitArgc_of_F6` without `NoPtrGlob6`, from `MemF6InitMain0`'s `GlobalsLiveE` and `CorrP`) is
independent of `NoPtrGlob6`; `hgi` for every `InF6` program (`globInitPtr6_of_F6`) uses the
initialiser premise.
-/

namespace Equiv.Whole.MemPtrsEntry6F6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6 (vmem)
open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6 MemPtrsByte6 mbPtrs mbitPtrs memPtrsByte6_int)
open Equiv.Whole.EntryF6Ptr (InitPtr6)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6)
open Equiv.Ops.MemF3InitF4Live (GlobalPtrE)
open Equiv.Corr (lower)
open Equiv.Fragment (InF6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. Definitions -/

/-- **Vellvm's entry memory, pointer form** (`MemPtrsEntryF6.OwnClean8` generalised): every byte
has an owner, and every pointer of a byte not owned by `argv` (allocations 1 and 2) has `P`. -/
def OwnPtr8 (P : Equiv.Bridge.VPtr → Prop) (M : memory) : Prop :=
  ∀ (z : Z) (b : memory_byte × Option N), read_byte_raw_mem M z = some b →
    ∃ w, b.2 = some w ∧ (¬ (w = N.ofNat 1 ∨ w = N.ofNat 2) → ∀ a ∈ mbPtrs b.1, P a)

/-- **The globals' pointers are live global pointers**: each global of `q` bound to a pointer in
the global environment `genv` names a mapped, alive, visible, unpadded global/const block
(`GlobalPtrE`). `MemF6InitMain0`'s `GlobalsLiveE` at `CorrP`'s global names. -/
def GlobsLive6 (q : mcfg dtyp) (genv : rmap dvalue) (μ : Equiv.Bridge.MemMap)
    (mem : LLVM2Lean.IR.Mem) : Prop :=
  ∀ g ∈ q.m_globals, ∀ a, Maps.lookup g.g_ident genv = some (Equiv.Ops.vptr a) → GlobalPtrE μ mem a

/-- A byte's allocation ids are its pointers' (`mbAids` through `mbPtrs`). -/
theorem mbitAids_sub_ptrs : ∀ (bits : List memory_bit) (k : N), k ∈ Equiv.Whole.GlueF4.mbitAids bits →
    ∃ a ∈ mbitPtrs bits, Equiv.Bridge.VPtr.aid? a = some k
  | [], _, h => by cases h
  | c :: cs, k, h => by
    cases c with
    | Bit_ptr p i =>
      simp only [Equiv.Whole.GlueF4.mbitAids, List.mem_append, Option.mem_toList] at h
      rcases h with h | h
      · exact ⟨p, List.mem_cons_self, h⟩
      · obtain ⟨a, ha, he⟩ := mbitAids_sub_ptrs cs k h
        exact ⟨a, List.mem_cons_of_mem _ ha, he⟩
    | Bit_psn => exact mbitAids_sub_ptrs cs k h
    | Bit_bit _ => exact mbitAids_sub_ptrs cs k h

theorem mbAids_sub_ptrs (mb : memory_byte) (k : N) (h : k ∈ Equiv.Whole.GlueF4.mbAids mb) :
    ∃ a ∈ mbPtrs mb, Equiv.Bridge.VPtr.aid? a = some k := by
  cases mb with
  | BYTE_Pointer p i =>
    simp only [Equiv.Whole.GlueF4.mbAids, Option.mem_toList] at h
    exact ⟨p, List.mem_singleton_self _, h⟩
  | BYTE_I _ => cases h
  | BYTE_Mixed bits => exact mbitAids_sub_ptrs bits k h

/-- **The byte step**: a byte whose every pointer is an `InitPtr6` meets `MemPtrsByte6` when the
globals' pointers are live global pointers. -/
theorem memPtrsByte6_of_initPtr6 {q : mcfg dtyp} {genv : rmap dvalue} {μ : Equiv.Bridge.MemMap}
    {mem : LLVM2Lean.IR.Mem} (x : VPos) (hG : GlobsLive6 q genv μ mem) (mb : memory_byte)
    (hP : ∀ a ∈ mbPtrs mb, InitPtr6 q genv a) : MemPtrsByte6 μ x mem mb := by
  have hL : ∀ a ∈ mbPtrs mb, a = (Z.ofInt 0, some []) ∨ GlobalPtrE μ mem a := by
    intro a ha
    rcases (hP a ha).2.2 with h | ⟨g, hg, hl⟩
    · exact .inl h
    · exact .inr (hG g hg a hl)
  refine ⟨fun a ha => ?_, fun aid haid => ?_⟩
  · rcases hL a ha with rfl | ⟨addr, aid, b, base, k, rfl, -⟩
    · exact .inr rfl
    · exact .inl ⟨aid, rfl⟩
  · obtain ⟨a, ha, hk⟩ := mbAids_sub_ptrs mb aid haid
    rcases hL a ha with rfl | ⟨addr, aid', b, base, k, rfl, hb, hk', hkd, hlv, hhd, hpd⟩
    · cases hk
    · cases hk
      exact ⟨.inl ⟨b, base, k, hb, hk', hkd⟩, fun _ => ⟨b, base, k, hb, hk', hlv, hhd, hpd⟩⟩

/-! ## 2. Rule 6 -/

section Rule6

open Equiv.Whole.MemPtrsF6Defs (μH byteH memB read_memB not_admAid6_unmapped)

/-- **Instance**: one pointer byte to allocation 3, owned by allocation 3, meets `OwnPtr8 P` when
its pointer has `P`. -/
theorem ownPtr8_byteH (P : Equiv.Bridge.VPtr → Prop) (hP : P (Z.ofInt 0, some [3])) :
    OwnPtr8 P (memB byteH (some 3)) := by
  intro z b hz
  obtain ⟨mb, o⟩ := b
  obtain ⟨rfl, rfl⟩ := read_memB _ _ _ _ _ hz
  refine ⟨3, rfl, fun _ a ha => ?_⟩
  simp only [byteH, mbPtrs, List.mem_singleton] at ha
  subst ha
  exact hP

/-- **Mutation** (`InitPtr6` is needed): in a module with no globals, the pointer to allocation 3 is
neither `null` nor a global's pointer, so the same memory fails `OwnPtr8 (InitPtr6 q genv)`. -/
theorem not_ownPtr8_initPtr6_byteH (q : mcfg dtyp) (hq : q.m_globals = []) (genv : rmap dvalue) :
    ¬ OwnPtr8 (InitPtr6 q genv) (memB byteH (some 3)) := by
  intro h
  obtain ⟨w, hw, hP⟩ := h (Z.ofInt 4096) _ (Equiv.Whole.MemPtrsF6Defs.read_memB_self _ _)
  cases hw
  rcases (hP (by decide) _ (List.mem_singleton_self _)).2.2 with he | ⟨g, hg, -⟩
  · cases he
  · rw [hq] at hg; cases hg

/-- **Mutation** (`GlobsLive6` is needed): the same pointer byte fails `MemPtrsByte6` when `μ`
does not map allocation 3, whatever its pointer's origin. -/
theorem not_memPtrsByte6_byteH_unmapped (x : VPos) (mem : LLVM2Lean.IR.Mem)
    {μ : Equiv.Bridge.MemMap} (h : μ.ι.blockOf 3 = none) : ¬ MemPtrsByte6 μ x mem byteH :=
  fun hb => not_admAid6_unmapped h (hb.2 3 (List.mem_singleton_self _)).1

end Rule6

/-! ## 3. Deep pointer leaves through Vellvm's serialiser -/

section Ser

open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU

/-- The pointers of a bit list have `P`. -/
def BitsP (P : Equiv.Bridge.VPtr → Prop) (bits : List memory_bit) : Prop :=
  ∀ a i, Bit_ptr a i ∈ bits → P a

/-- A scalar's pointer leaves have `P`, including the pointer bits of a byte-type payload
(`PtrBytesInitF6.BaseP`, deep). -/
def DBase (P : Equiv.Bridge.VPtr → Prop) : dvalue_base → Prop
  | DVALUE_Pointer a => P a
  | DVALUE_B _ (BYTE_Pointer a _) => P a
  | DVALUE_B _ (BYTE_Mixed bits) => BitsP P bits
  | _ => True

mutual
/-- **Every pointer leaf of `v` has `P`**, including those inside a `DVALUE_B` payload's bits. -/
def DLeaf (P : Equiv.Bridge.VPtr → Prop) : dvalue → Prop
  | DVALUE_Base b => DBase P b
  | DVALUE_Struct _ fs => DLeafL P fs
  | DVALUE_Array _ es => DLeafL P es
/-- `DLeaf`, for each element. -/
def DLeafL (P : Equiv.Bridge.VPtr → Prop) : List dvalue → Prop
  | [] => True
  | v :: vs => DLeaf P v ∧ DLeafL P vs
end

variable {P : Equiv.Bridge.VPtr → Prop}

/-- Every pointer of every byte of `bs` has `P`. -/
def AllP (P : Equiv.Bridge.VPtr → Prop) (bs : List memory_byte) : Prop :=
  ∀ b ∈ bs, ∀ a ∈ mbPtrs b, P a

theorem mem_mbitPtrs {a : Equiv.Bridge.VPtr} :
    ∀ {bits : List memory_bit}, a ∈ mbitPtrs bits → ∃ i, Bit_ptr a i ∈ bits
  | [], h => by cases h
  | c :: cs, h => by
    cases c with
    | Bit_ptr p i =>
      simp only [mbitPtrs, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨i, List.mem_cons_self⟩
      · obtain ⟨j, hj⟩ := mem_mbitPtrs h; exact ⟨j, List.mem_cons_of_mem _ hj⟩
    | Bit_psn => obtain ⟨j, hj⟩ := mem_mbitPtrs (bits := cs) h; exact ⟨j, List.mem_cons_of_mem _ hj⟩
    | Bit_bit _ => obtain ⟨j, hj⟩ := mem_mbitPtrs (bits := cs) h; exact ⟨j, List.mem_cons_of_mem _ hj⟩

theorem allP_append {a b : List memory_byte} (ha : AllP P a) (hb : AllP P b) : AllP P (a ++ b) := by
  intro x hx; rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

theorem mbPtrs_poison : mbPtrs poison_memory_byte = [] := by
  simp [poison_memory_byte, mbPtrs, List.replicate, mbitPtrs]

theorem allP_poison (n : N) {acc : List memory_byte} (h : AllP P acc) :
    AllP P (accumulate_poison_bytes n acc) := by
  rw [Equiv.Ops.acc_poison]
  refine allP_append (fun x hx => ?_) h
  rw [List.eq_of_mem_replicate hx, mbPtrs_poison]; intro k hk; cases hk

theorem allP_padding (o : N) (a : Option N) {acc : List memory_byte} (h : AllP P acc) :
    AllP P (accumulate_padding o a acc).2 := by
  cases a with
  | none => exact h
  | some _ => exact allP_poison _ h

theorem allP_padding_bytes (o n : N) {acc : List memory_byte} (h : AllP P acc) :
    AllP P (accumulate_padding_bytes o n acc).2 := allP_poison _ h

theorem allP_bind {A : Type} {c : EOU A} {k : A → EOU (N × List memory_byte)}
    {r : N × List memory_byte}
    (hk : ∀ a, c = raise_ret a → ∀ r, k a = raise_ret r → AllP P r.2)
    (h : (bind c k : EOU _) = raise_ret r) : AllP P r.2 := by
  cases c with
  | raise_ret a => exact hk a rfl r h
  | _ => cases h

theorem mem_lu_take {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.take n l) : a ∈ l := by
  rw [Equiv.Ops.lu_take] at h; exact List.mem_of_mem_take h

theorem mem_lu_drop {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.drop n l) : a ∈ l := by
  rw [Equiv.Ops.lu_drop] at h; exact List.mem_of_mem_drop h

theorem mem_bits_from {f : N → memory_bit} {n s : N} {c : memory_bit}
    (hc : c ∈ memory_bits_from f n s) : ∃ j, c = f j := by
  unfold memory_bits_from at hc
  rw [List.reverseAux_eq, List.append_nil, Equiv.Ops.rev_loop_acc_eq, List.append_nil,
    List.reverse_reverse] at hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc
  exact ⟨_, rfl⟩

/-- The bytes `memory_byte_of_dvalue_bv bv j` carry only `bv`'s pointers. -/
theorem ptrs_of_bv {sz : positive} (bv : dvalue_bv sz) (hc : DBase P (DVALUE_B sz bv)) (j : N) :
    ∀ a ∈ mbPtrs (memory_byte_of_dvalue_bv bv j), P a := by
  intro a ha
  cases bv with
  | BYTE_Pointer p _ =>
    simp only [memory_byte_of_dvalue_bv, mbPtrs, List.mem_singleton] at ha
    subst ha; exact hc
  | BYTE_I _ => simp [memory_byte_of_dvalue_bv, mbPtrs] at ha
  | BYTE_Mixed bits =>
    simp only [memory_byte_of_dvalue_bv, mbPtrs] at ha
    obtain ⟨i, hi⟩ := mem_mbitPtrs ha
    rcases List.mem_append.1 hi with hm | hm
    · exact hc a i (mem_lu_drop (mem_lu_take hm))
    · split at hm
      · have := List.eq_of_mem_replicate hm; cases this
      · cases hm

theorem allP_base (dtb : dtyp_base) (dv : dvalue_base) (o : N) {acc : List memory_byte}
    (hc : DBase P dv) (h : AllP P acc) :
    AllP P (acc_memory_bytes_of_dvalue_base dtb dv o acc).2 := by
  have hg : ∀ j, ∀ a ∈ mbPtrs (Equiv.Ops.baseGen dv j), P a := by
    intro j a ha
    cases dv with
    | DVALUE_Pointer q =>
      simp only [Equiv.Ops.baseGen, mbPtrs, List.mem_singleton] at ha
      subst ha; exact hc
    | DVALUE_B _ bv => exact ptrs_of_bv bv hc j a ha
    | DVALUE_Poison => rw [Equiv.Ops.baseGen, mbPtrs_poison] at ha; cases ha
    | DVALUE_None => rw [Equiv.Ops.baseGen, mbPtrs_poison] at ha; cases ha
    | _ => simp [Equiv.Ops.baseGen, memory_byte_of_dvalue_bv, mbPtrs] at ha
  unfold acc_memory_bytes_of_dvalue_base
  simp only
  rw [Equiv.Ops.rev_loop_acc_eq]
  refine allP_append (fun x hx => ?_) h
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨j, -, rfl⟩ := hx
  have := hg (N.ofNat (N.toNat 0 + j))
  cases dv <;> exact this

theorem ptrs_of_bits {bits : List memory_bit} (h : BitsP P bits) :
    ∀ a ∈ mbPtrs (memory_byte_of_bits bits), P a := by
  intro a ha
  unfold memory_byte_of_bits at ha
  split at ha
  · simp [mbPtrs] at ha
  · obtain ⟨i, hi⟩ := mem_mbitPtrs (by simpa [mbPtrs] using ha)
    exact h a i hi

theorem allP_bits : ∀ (n : Nat) (bits : List memory_bit) {acc : List memory_byte},
    BitsP P bits → AllP P acc → AllP P (acc_bits_to_memory_bytes n bits acc)
  | 0, _, _, _, h => h
  | n + 1, bits, acc, hb, h => by
    unfold acc_bits_to_memory_bytes
    refine allP_bits n _ (fun a i hc => hb a i (mem_lu_drop hc)) (fun x hx => ?_)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ptrs_of_bits (fun a i hc => hb a i (mem_lu_take hc))
    · exact h x hx

theorem bitsP_elt {m : positive} {e : dvalue} {bits : List memory_bit}
    (hn : DLeaf P e) (h : packed_elt_bits m e = raise_ret bits) : BitsP P bits := by
  unfold packed_elt_bits at h
  split at h
  · cases h; intro a i hc
    obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
  · rename_i bv
    cases h; intro a i hc
    cases bv with
    | BYTE_I _ => obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
    | BYTE_Pointer q _ =>
      obtain ⟨j, hj⟩ := mem_bits_from hc; cases hj
      exact hn
    | BYTE_Mixed bs => exact hn a i hc
  · cases h; intro a i hc; cases List.eq_of_mem_replicate hc
  · cases h

theorem dleafL_mem {v : dvalue} : ∀ {vs : List dvalue}, DLeafL P vs → v ∈ vs → DLeaf P v
  | [], _, h => by cases h
  | w :: ws, h, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact dleafL_mem h.2 hv

theorem bitsP_packed {m : positive} {es : List dvalue} {bss : List (List memory_bit)}
    (hn : DLeafL P es)
    (h : Vellvm.Utils.ListUtil.map_monad (packed_elt_bits m) es = raise_ret bss) (pad : List memory_bit)
    (hp : BitsP P pad) : BitsP P (List.flatten bss ++ pad) := by
  intro a i hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨bits, hb, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨e, he, hbe⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ es bss h bits hb
    exact bitsP_elt (dleafL_mem hn he) hbe a i hc
  · exact hp a i hc

theorem dleafL_cons {v : dvalue} {vs : List dvalue} (h : DLeafL P (v :: vs)) : DLeaf P v ∧ DLeafL P vs := h

/-- **Serialising a value whose deep pointer leaves have `P` appends only bytes whose pointers
have `P`** (`PtrBytesInitF6.acc_allPB`'s skeleton, over every pointer of a byte). -/
theorem acc_allP : ∀ (dt : dtyp) (dv : dvalue) (o : N) (ta : Option N) (acc : List memory_byte),
    DLeaf P dv → AllP P acc → ∀ r, acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r →
      AllP P r.2 := by
  intro dt dv o ta acc
  refine acc_dvalue_to_memory_bytes_h.induct
    (motive1 := fun ta pad fs dts o acc => DLeafL P fs → AllP P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes ta pad fs dts o acc = raise_ret r → AllP P r.2)
    (motive2 := fun dt dv o ta acc => DLeaf P dv → AllP P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h dt dv o ta acc = raise_ret r → AllP P r.2)
    (motive3 := fun ta vec dt es o acc => DLeafL P es → AllP P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes ta vec dt es o acc = raise_ret r → AllP P r.2)
    (motive4 := fun ta dt ep es o acc => DLeafL P es → AllP P acc → ∀ r,
      acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop ta dt ep es o acc = raise_ret r →
        AllP P r.2)
    ?s0 ?s1 ?s2 ?b0 ?b1 ?st0 ?st1 ?st2 ?ar0 ?ar1 ?ar2 ?ar3 ?ex ?l0 ?l1 dt dv o ta acc
  case s0 =>
    intro ta pad o acc o1 acc1 hp _ ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_1] at h
    simp only [hp] at h
    cases h
    exact allP_padding _ _ (by simpa [hp] using allP_padding o pad ha)
  case s1 =>
    intro ta pad o acc f fs dt dts a o1 acc1 hp ihf ihs hc ha r h
    obtain ⟨hcf, hcs⟩ := dleafL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    simp only at h
    generalize hX : (accumulate_padding o _ acc) = X at h
    have hXa : AllP P X.2 := by rw [← hX]; exact allP_padding _ _ ha
    have hX' : X = (o1, acc1) := hX.symm.trans hp
    subst hX'
    refine allP_bind (fun b hb r' h' => ?_) h
    have hb := ihf hcf hXa b hb
    exact ihs _ _ hcs (allP_padding_bytes _ _ hb) r' h'
  case b0 =>
    intro o ta acc dtb dv o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allP_base dtb dv o (by simpa [DLeaf] using hc) ha
    rw [hb] at this
    exact allP_padding _ _ this
  case b1 =>
    intro dv o ta acc dtb hne hc ha r h
    cases dv with
    | DVALUE_Base b => exact (hne b rfl).elim
    | _ => rw [acc_dvalue_to_memory_bytes_h.eq_def] at h; cases h
  case st0 =>
    intro o ta acc p dts p' fs pad ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only at h
    exact ih (by simpa [DLeaf] using hc) ha r h
  case st1 =>
    intro o ta acc p dts o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allP_padding_bytes (P := P) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Struct p dts)) ha
    rw [hb] at this
    exact allP_padding _ _ this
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
    refine allP_bind (fun b hb r' h' => ?_) h
    cases h'
    refine allP_padding _ _ (allP_bits _ _ ?_ ha)
    refine bitsP_packed (by simpa [DLeaf] using hc) hb _ ?_
    intro a i hc'
    have := List.eq_of_mem_replicate hc'; cases this
  case ar1 =>
    intro o ta acc vec sz et v es hpk ih hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hpk] at h
    exact ih (by simpa [DLeaf] using hc) ha r h
  case ar2 =>
    intro o ta acc vec sz et o1 acc1 hb hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.eq_def] at h
    simp only [hb] at h
    cases h
    have := allP_padding_bytes (P := P) o
      (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Array vec sz et)) ha
    rw [hb] at this
    exact allP_padding _ _ this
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
    exact allP_padding _ _ ha
  case l1 =>
    intro ta dt ep o acc e es ihe ihs hc ha r h
    obtain ⟨hce, hcs⟩ := dleafL_cons hc
    rw [acc_dvalue_to_memory_bytes_h.dvalue_extract_array_bytes_loop.eq_def] at h
    simp only at h
    refine allP_bind (fun b hb r' h' => ?_) h
    exact ihs _ _ hcs (allP_padding_bytes _ _ (ihe hce ha b hb)) r' h'
  case s2 =>
    intro ta pad fs dts o acc h1 h2 hc ha r h
    rw [acc_dvalue_to_memory_bytes_h.accumulate_struct_bytes.eq_def] at h
    split at h
    · exact (h1 rfl rfl).elim
    · exact (h2 _ _ _ _ rfl rfl).elim
    · cases h

/-- **Vellvm's serialisation of a `DLeaf P` value writes only bytes whose pointers have `P`.** -/
theorem ser_dleaf {dt : dtyp} {v : dvalue} {bs : List memory_byte} (hc : DLeaf P v)
    (h : dvalue_to_memory_bytes dt v none = raise_ret bs) : AllP P bs := by
  unfold dvalue_to_memory_bytes at h
  cases h1 : acc_dvalue_to_memory_bytes_h dt v 0 none [] with
  | raise_ret r =>
    rw [h1] at h
    obtain ⟨o, bytes⟩ := r
    cases h
    have := acc_allP dt v 0 none [] hc (fun _ h => by cases h) _ h1
    intro x hx
    rw [List.reverseAux_eq, List.append_nil, List.mem_reverse] at hx
    exact this x hx
  | _ => rw [h1] at h; cases h

end Ser

/-! ## 4. Deep pointer leaves of an F5 atom at the top level (`EntryF6PtrLeaves.atomLeaf6`, deep) -/

section Walk

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps
open Vellvm.Semantics.Handlers.Global Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Equiv.Ops.MainEntryF4 Vellvm.Utils.ListUtil
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Whole.EntryF6PtrLeaves (topRet_ret_inv topRet_bind_inv topRet_eou_inv topRet_gread_inv
  topRet_lread_none lookup_empty_none null_eq)
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem dleafL_iff (P : Equiv.Bridge.VPtr → Prop) :
    ∀ vs : List dvalue, DLeafL P vs ↔ ∀ v ∈ vs, DLeaf P v
  | [] => by simp [DLeafL]
  | v :: vs => by simp [DLeafL, dleafL_iff P vs]

theorem dleaf_empty (P : Equiv.Bridge.VPtr → Prop) (dt : dtyp) : DLeaf P (empty_dvalue_of_dtyp dt) := by
  induction dt using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; simp [DLeaf, DBase]
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]; simp only [DLeaf]
    exact (dleafL_iff P _).2 fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact ih x hx
  | case3 vc sz t ih =>
    rw [empty_dvalue_of_dtyp]; simp only [DLeaf]
    exact (dleafL_iff P _).2 fun v hv => by rw [List.eq_of_mem_replicate hv]; exact ih

theorem dleaf_poison (P : Equiv.Bridge.VPtr → Prop) (dt : dtyp) : DLeaf P (poison_of_dtyp dt) := by
  unfold poison_of_dtyp; split
  · exact dleaf_empty P dt
  · simp [DLeaf, DBase]

theorem dleaf_canon {P : Equiv.Bridge.VPtr → Prop} {dt : dtyp} {vs : List dvalue}
    (h : ∀ v ∈ vs, DLeaf P v) : DLeaf P (canonicalize_agg dt vs) := by
  unfold canonicalize_agg
  split
  · simp [DLeaf, DBase]
  · split <;> simp only [DLeaf, DBase] <;> first | trivial | exact (dleafL_iff P _).2 h

theorem dleaf_default {P : Equiv.Bridge.VPtr → Prop} (hP : P (Z.ofInt 0, some [])) (dt : dtyp) :
    ∀ v, default_dvalue_of_dtyp dt = raise_ret v → DLeaf P v := by
  induction dt using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_Pointer => cases hv; exact hP
    | DTYPE_FP fp => cases fp <;> (cases hv <;> simp [DLeaf, DBase])
    | DTYPE_B sz => cases hv; simp [DLeaf, DBase]
    | _ => (cases hv <;> simp [DLeaf, DBase, default_dvalue_of_dtyp_i])
  | case2 pk fs ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : map_monad default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      simp only [DLeaf]
      exact (dleafL_iff P _).2 fun w hw => by
        obtain ⟨x, hx, hxw⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ fs vs hm w hw
        exact ih x hx w hxw
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      simp only [DLeaf]
      exact (dleafL_iff P _).2 fun u hu => by
        rw [Equiv.Sim.InstrF2.repeat_acc_eq] at hu
        rw [List.eq_of_mem_replicate hu]; exact ih w hm
    | _ => rw [hm] at hv; cases hv

theorem dleaf_int {P : Equiv.Bridge.VPtr → Prop} (dt : dtyp) (n : int_syntax) (v : dvalue)
    (h : denote_int_syntax_as_int dt n = raise_ret v) : DLeaf P v := by
  unfold denote_int_syntax_as_int at h
  split at h
  · obtain ⟨b, hb, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h; simp only [coerce_integer_to_int] at hb; cases hb; simp [DLeaf, DBase]
  · obtain ⟨b, hb, h⟩ := Equiv.Whole.RelF4.eou_bind_ret h
    cases h; simp only [coerce_integer_to_int] at hb
    obtain ⟨i, -, hb⟩ := Equiv.Whole.RelF4.eou_bind_ret hb
    cases hb; simp [DLeaf, DBase]
  · cases h; simp [DLeaf, DBase]
  · cases h

theorem dleaf_float {P : Equiv.Bridge.VPtr → Prop} (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : DLeaf P v := by
  unfold denote_float_syntax_as_float at h
  open Equiv.Whole.RelF4 in eou_peel <;> subst h <;> simp [DLeaf, DBase]

mutual
/-- **The value of an F5 atom at the top level, from a state with no locals**: the state is kept,
and every pointer leaf is `null` or a global's value. -/
theorem atomDLeaf {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id} (hnull : P (Z.ofInt 0, some []))
    {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → DLeaf P v)
    (dt : dtyp) (e : exp dtyp) (ha : Equiv.Corr.atomD5 gl e = true) (s s' : FusedS) (v : dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (denote_exp (some dt) e) s s' v) : s' = s ∧ DLeaf P v := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      simp only [denote_exp, lookup_id] at hev
      obtain ⟨rfl, hlk⟩ := topRet_gread_inv hev
      exact ⟨rfl, hglob g (by simpa [Equiv.Corr.atomD5] using ha) v (hs ▸ hlk)⟩
    | ID_Local x =>
      simp only [denote_exp, lookup_id] at hev
      exact (topRet_lread_none hev (hl x)).elim
  | EXP_Integer n =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, dleaf_int _ _ _ hr⟩
  | EXP_Float f =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, dleaf_float _ _ _ hr⟩
  | EXP_Bool b =>
    cases b <;> simp only [denote_exp, ITree.pure_eq] at hev <;>
      obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev <;> exact ⟨rfl, by simp [DLeaf, DBase]⟩
  | EXP_Null =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, hnull⟩
  | EXP_Zero_initializer =>
    simp only [denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, dleaf_default hnull _ _ hr⟩
  | EXP_Undef =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, dleaf_poison P dt⟩
  | EXP_Poison =>
    simp only [denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, dleaf_poison P dt⟩
  | EXP_Struct es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDLeafL hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, dleaf_canon hvs⟩
  | EXP_Array es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDLeafL hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, dleaf_canon hvs⟩
  | EXP_Vector es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDLeafL hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, dleaf_canon hvs⟩
  | EXP_Cstring es =>
    simp only [denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDLeafL hnull hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    exact ⟨rfl, (dleafL_iff P _).2 hvs⟩
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atomDLeaf` over a list. -/
theorem atomDLeafL {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id} (hnull : P (Z.ofInt 0, some []))
    {genv : global_env}
    (hglob : ∀ h, gl.contains h = true → ∀ v, Maps.lookup h genv = some v → DLeaf P v)
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L gl es = true) (s s' : FusedS) (vs : List dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (map_monad (fun te => denote_exp (some te.1) te.2) es) s s' vs) :
    s' = s ∧ ∀ v ∈ vs, DLeaf P v := by
  match es, ha with
  | [], _ =>
    simp only [map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by simp⟩
  | (t, e) :: es, ha =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s1, a, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, ha1⟩ := atomDLeaf hnull hglob t e ha.1.2 s s1 a hl hs h1
    obtain ⟨s2, as, h3, h4⟩ := topRet_bind_inv h2
    obtain ⟨rfl, has⟩ := atomDLeafL hnull hglob es ha.2 s1 s2 as hl hs h3
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h4
    refine ⟨rfl, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ha1
    · exact has w hw
end

end Walk

/-! ## 5. The entry invariant and the two entry lemmas

`OwnPtr8 P` through `vpre_split6'`'s three phases (`MemPtrsEntryF6.ownClean8_s0`'s route):
`build_main_args`' bytes are owned by `argv`, an allocation writes owned poison, and an initialiser
store keeps the owners and writes bytes whose pointers have `P` (`ser_dleaf` at `atomDLeaf`). -/

section Entry

theorem ownPtr8_a4 (P : Equiv.Bridge.VPtr → Prop) :
    OwnPtr8 P (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) := by
  intro z b h
  have := List.all_eq_true.1 Equiv.Whole.MemPtrsEntryF6.a4_owners _ (Equiv.Bridge.IM_mem_elements h)
  obtain ⟨mb, o⟩ := b
  cases o with
  | none => simp [Equiv.Whole.MemPtrsEntryF6.argvO] at this
  | some w =>
    refine ⟨w, rfl, fun hn => absurd ?_ hn⟩
    simpa only [Equiv.Whole.MemPtrsEntryF6.argvO, Bool.or_eq_true, beq_iff_eq] using this

theorem ownPtr8_allocs {P : Equiv.Bridge.VPtr → Prop} {s s' : Equiv.Bridge.VState}
    {ys : List Equiv.Ops.AllocE} (h : Equiv.Ops.VAllocs s ys s') (hO : OwnPtr8 P (Equiv.Ops.memV s)) :
    OwnPtr8 P (Equiv.Ops.memV s') := by
  induction h with
  | nil => exact hO
  | cons dt n align hv hrun _ ih =>
    refine ih ?_
    obtain ⟨a, w, -, hrd⟩ := Equiv.Whole.MemPtrsEntryF6.alloca_read dt n align hv hrun
    intro z b hz
    rcases hrd z b hz with h | rfl
    · exact hO z b h
    · exact ⟨w, rfl, fun _ a ha => by rw [mbPtrs_poison] at ha; cases ha⟩

theorem ownPtr8_stores {P : Equiv.Bridge.VPtr → Prop} {σ σ' : Equiv.Bridge.VState}
    {ws : List (dtyp × (Z × N) × dvalue)} (h : Equiv.Ops.MainEntryF4.VStores σ ws σ')
    (hw : ∀ w ∈ ws, ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes w.1 w.2.2 none =
      .raise_ret bs → AllP P bs) :
    OwnPtr8 P (Equiv.Ops.memV σ) → OwnPtr8 P (Equiv.Ops.memV σ') := by
  induction h with
  | nil => exact id
  | cons dt a aid v hrun _ ih =>
    intro hO
    refine ih (fun w hm => hw w (List.mem_cons_of_mem _ hm)) ?_
    obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept _ dt _ v hrun
    have hp := Equiv.Ops.MemInvInitF4.store_pres _ dt a aid v hrun
    intro z b hb
    have e := (hp z).1
    rw [hb] at e
    cases hr : read_byte_raw_mem (Equiv.Ops.memV _) z with
    | none => rw [hr] at e; cases e
    | some b0 =>
      rw [hr] at e
      obtain ⟨w, hw0, hcl⟩ := hO z b0 hr
      have e' : b.2 = b0.2 := Option.some.inj e
      refine ⟨w, e'.trans hw0, fun hn => ?_⟩
      rcases hk z b hb with h1 | h1
      · rw [hr] at h1; cases h1; exact hcl hn
      · exact hw _ List.mem_cons_self bs hbs _ h1

/-- **`OwnPtr8` at `VPre`'s state, for every `InF6` program**: every pointer of a non-`argv` byte
of Vellvm's memory at `@main`'s entry is `null` or a global's pointer. -/
theorem ownPtr8_s0 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) :
    OwnPtr8 (InitPtr6 (lower p) s0.2.2) (Equiv.Ops.memV s0.1) := by
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 hp
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp
  have hvd : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp g hg).2
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Whole.EntryF6PtrA.vpre_split6' hnd hal hvd hgi hba hV
  refine ownPtr8_stores hS.stores ?_
    (ownPtr8_allocs hS.allocsG (ownPtr8_allocs hS.allocsD (ownPtr8_a4 _)))
  have hglob : ∀ h, ((lower p).m_globals.map (·.g_ident)).contains h = true → ∀ v,
      Maps.lookup h s0.2.2 = some v → DLeaf (InitPtr6 (lower p) s0.2.2) v := by
    intro h hc v hv
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ (lower p).m_globals, g.g_ident = h := by
      simpa using hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨y, -, hy, -, hpos⟩ := hS.glob j hj
    rw [hy] at hv
    cases hv
    have hlo := Equiv.Whole.EntryF6PtrLow.globalsLow_of_small6 hnd hal hvd hgi hba hV
      (Equiv.Whole.EntryF6PtrLow.globalsSmall_of_F6 hp (List.ne_nil_of_mem hg))
    have hb := hlo _ (List.getElem_mem hj) _ _ hy
    show InitPtr6 (lower p) s0.2.2 (y.2.1, some [y.1])
    refine ⟨⟨Int.le_of_lt hpos, ?_⟩, by simp, .inr ⟨_, List.getElem_mem hj, hy⟩⟩
    show y.2.1.toInt < 2 ^ 64
    omega
  intro w hw bs hbs
  rw [hS.ws_eq] at hw
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw
  have hg := (List.of_mem_zip hgy).1
  obtain ⟨e, he, hr, -, -⟩ := hS.ginit gy.1 hg
  let s : FusedS :=
    (s0.1, ((Vellvm.Semantics.Handlers.Stack.stack_frame.Build_stack_frame Maps.empty none none, []), s0.2.2))
  have hd := (atomDLeaf (Equiv.Whole.EntryF6PtrLeaves.initPtr6_null _ _) hglob gy.1.g_typ e
    ((Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp _ hg).1 e he) s s _
    (fun x => Equiv.Whole.EntryF6PtrLeaves.lookup_empty_none x) rfl (hr s rfl)).2
  exact ser_dleaf hd hbs

/-- **`MemPtrsLive6` at a `VMainEntry` of an `InF6` program, any arity**
(`MemPtrsEntryF6.memPtrsLive6_entry_va` without `ModF4`). -/
theorem memPtrsLive6_entry_va6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    (F : FTab) (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos)
    (μ0 : Equiv.Bridge.MemMap) (mem : LLVM2Lean.IR.Mem) (hG : GlobsLive6 (lower p) s0.2.2 μ0 mem)
    (he : Equiv.Whole.RunHypF3.VMainEntry (lower p) F fv a s0 x0)
    (h4 : Equiv.Whole.GlueF4.PinF4 (lower p) F s0 a)
    (hv1 : Equiv.Bridge.VOnly μ0.ι μ0.vo 1) (hv2 : Equiv.Bridge.VOnly μ0.ι μ0.vo 2)
    (hva : ∀ va aid, x0.top.va = some va → Equiv.Bridge.VPtr.aid? va = some aid →
      Equiv.Bridge.VOnly μ0.ι μ0.vo aid) :
    MemPtrsLive6 μ0 x0 mem := by
  obtain ⟨hV, -, -, -⟩ := h4
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := he
  have hO := ownPtr8_s0 hp hgi hV
  have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
    cases vs <;> rfl
  obtain ⟨a', w, hv, hrd⟩ := Equiv.Whole.MemPtrsEntryF6.alloca_read _ 1 none hnv
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)
  cases hv
  have hw : Equiv.Bridge.VOnly μ0.ι μ0.vo w := hva _ w rfl rfl
  have hp := Equiv.Ops.MemInvInitF4.store_pres _ _ a' w _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS)
  intro z mb o hr hn
  have e := (hp z).1
  change read_byte_raw_mem (Equiv.Ops.memV σ2) z = _ at hr
  rw [hr] at e
  cases h1 : read_byte_raw_mem (Equiv.Ops.memV σ1) z with
  | none => rw [h1] at e; cases e
  | some b1 =>
    rw [h1] at e
    have eo : b1.2 = o := (Option.some.inj e).symm
    rcases hrd z b1 h1 with h0 | rfl
    · obtain ⟨w', hw', hcl⟩ := hO z b1 h0
      have hnw' := hn w' (eo ▸ hw')
      have hne : ¬ w' = w := fun h => hnw' (h ▸ hw)
      have e2 := (hp z).2 w' (by rw [h1]; exact congrArg some hw') hne
      rw [hr, h1] at e2
      cases e2
      refine memPtrsByte6_of_initPtr6 _ hG _ (hcl ?_)
      rintro (rfl | rfl) <;> first | exact hnw' hv1 | exact hnw' hv2
    · exact (hn w eo.symm hw).elim

/-- **`MemPtrsLive6` at the entry of `i32 @main(i32, ptr)` of an `InF6` program**
(`MemPtrsEntryF6.memPtrsLive6_entry_argc` without `ModF4`). -/
theorem memPtrsLive6_entry_argc6 {p : Equiv.Fragment.Prog} (hp : InF6 p)
    (hgi : GlobInitPtr6 (lower p)) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (pv : ptr) (μ0 : Equiv.Bridge.MemMap)
    (mem : LLVM2Lean.IR.Mem) (hG : GlobsLive6 (lower p) s0.2.2 μ0 mem)
    (hA : ∃ b r k, μ0.ι.blockOf (N.ofNat 2) = some (b, r) ∧ mem.meta? b = some k ∧
      (k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false ∧
      ∀ o, μ0.pad b o = false) :
    MemPtrsLive6 μ0 (Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv) mem := by
  have hO := ownPtr8_s0 hp hgi hV
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := Equiv.Whole.EntryF6PtrA.vpre_split6'
    (Equiv.Whole.EntryF6.nodup_of_F6 hp) (Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp)
    (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp g hg).2) hgi (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) hV
  intro z mb o hr _
  change read_byte_raw_mem (Equiv.Ops.memV s0.1) z = _ at hr
  obtain ⟨w, hw, hcl⟩ := hO z _ hr
  simp only at hw
  subst hw
  by_cases ha : w = N.ofNat 1 ∨ w = N.ofNat 2
  · have h4 := (hS.args z mb w ha).1 hr
    obtain ⟨hp', hk⟩ := Equiv.Whole.MemPtrsEntryF6.a4Ok_read h4
    obtain ⟨b, r, k, hb, hk', hkd, hlv, hhd, hpd⟩ := hA
    refine ⟨fun q hpm => .inl ⟨_, hp' q hpm⟩, fun aid haid => ?_⟩
    obtain rfl := hk aid haid
    exact ⟨.inl ⟨b, r, k, hb, hk', hkd⟩, fun _ => ⟨b, r, k, hb, hk', hlv, hhd, hpd⟩⟩
  · exact memPtrsByte6_of_initPtr6 _ hG mb (hcl ha)

/-- **Instance** (corpus, rule 6): `entry_f4_ptrinit.ll` (`@g = global i32 7`,
`@p = global ptr @g`) is `InF6` and fails `ModF4` (`not_modF4_PB`), so `MemPtrsEntryF6`'s
`ownClean8_s0` route does not apply; `ownPtr8_s0` does, under `GlobInitPtr6`, at every `VPre`
state. -/
theorem ownPtr8_PB (hgi : GlobInitPtr6 (lower Equiv.Ops.MemInvInitF4ModExamples.PB)) :
    (∀ s0 : FusedS, Equiv.Ops.MemInvInitF4.VPre (lower Equiv.Ops.MemInvInitF4ModExamples.PB) s0 →
      OwnPtr8 (InitPtr6 (lower Equiv.Ops.MemInvInitF4ModExamples.PB) s0.2.2) (Equiv.Ops.memV s0.1)) ∧
    ¬ Equiv.Ops.MemInvInitF4.ModF4 (lower Equiv.Ops.MemInvInitF4ModExamples.PB)
      Equiv.Ops.MemInvInitF4ModExamples.mB :=
  ⟨fun _ hV => ownPtr8_s0 Equiv.Whole.EntryF6Examples.inF6_PB hgi hV,
    Equiv.Ops.MemInvInitF4ModExamples.not_modF4_PB⟩

end Entry

end Equiv.Whole.MemPtrsEntry6F6

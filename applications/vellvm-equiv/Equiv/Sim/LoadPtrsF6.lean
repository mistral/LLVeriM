import Equiv.Whole.RelF4Walk
import Equiv.Whole.MemPtrsF6Defs
import Equiv.Sim.MemTransferKept

/-!
# the pointers of a deserialised value come from its bytes

`deser_ptrs`: every pointer leaf (`RelF3.dvPtrs`) of `memory_bytes_to_dvalue dbs dt` is a pointer of
a byte of `dbs` (`MemPtrsF6Defs.mbPtrs`), or has empty provenance (an address-built pointer,
`memory_bytes_to_address_ptr`, gets `nil_prov`). No premise.

It is the pointer-level sibling of the aid-level `F6MemTyping.deser_aids`/`deser_aidsDeep`,
with the same induction (`memory_bytes_to_dvalue.induct`). The pointer
level is what `loadSim6` needs: with `MemPtrsByte6`'s (L0) over `mbPtrs` it excludes wildcard and
multi-aid leaves of a loaded value, which the aid level cannot.
-/

namespace Equiv.Sim.LoadPtrsF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.EOU

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs)
open Equiv.Whole.RelF3 (dvPtrs)
open Equiv.Whole.RelF4 (eou_bind_ret)

/-- Every pointer in `ps` is a pointer of a byte of `dbs`, or has empty provenance. -/
def FromBytesP (dbs : List memory_byte) (ps : List Equiv.Bridge.VPtr) : Prop :=
  ∀ p ∈ ps, (∃ mb ∈ dbs, p ∈ mbPtrs mb) ∨ p.2 = some []

theorem fromBytesP_mono {dbs dbs' : List memory_byte} {ps : List Equiv.Bridge.VPtr}
    (hs : ∀ mb ∈ dbs, mb ∈ dbs') (h : FromBytesP dbs ps) : FromBytesP dbs' ps := fun p hp => by
  rcases h p hp with ⟨mb, hm, hk⟩ | h
  · exact .inl ⟨mb, hs mb hm, hk⟩
  · exact .inr h

theorem fromBytesP_nil (dbs : List memory_byte) : FromBytesP dbs [] := fun _ h => by cases h

theorem fromBytesP_canon {dbs : List memory_byte} {dt : dtyp} {vs : List dvalue}
    (h : FromBytesP dbs (dvPtrs.dvPtrsL vs)) : FromBytesP dbs (dvPtrs (canonicalize_agg dt vs)) :=
  fun p hp => h p (Equiv.Whole.RelF3.dvPtrs_canon hp)

theorem fromBytesP_cons {dbs : List memory_byte} {v : dvalue} {vs : List dvalue}
    (h1 : FromBytesP dbs (dvPtrs v)) (h2 : FromBytesP dbs (dvPtrs.dvPtrsL vs)) :
    FromBytesP dbs (dvPtrs.dvPtrsL (v :: vs)) := fun p hp => by
  simp only [dvPtrs.dvPtrsL, List.mem_append] at hp
  rcases hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem mem_of_mem_lu_take {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.take n l) : a ∈ l := by
  rw [Equiv.Ops.lu_take] at h; exact List.mem_of_mem_take h

theorem mem_of_mem_lu_drop {A : Type} {n : N} {l : List A} {a : A}
    (h : a ∈ Vellvm.Utils.ListUtil.drop n l) : a ∈ l := by
  rw [Equiv.Ops.lu_drop] at h; exact List.mem_of_mem_drop h

theorem eou_map_ret {A B : Type} {f : A → B} {c : EOU A} {y : B} (h : f <$> c = raise_ret y) :
    ∃ a, y = f a := by
  cases c <;> simp [Functor.map] at h
  · exact ⟨_, h.symm⟩

/-- An address-built pointer (`memory_bytes_to_address_ptr`) has `nil_prov`. -/
theorem addr_ptr_nil {dbs : List memory_byte} {p : Equiv.Bridge.VPtr}
    (h : memory_bytes_to_address_ptr dbs = raise_ret (some p)) : p.2 = some [] := by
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

/-- A pointer read by `memory_bytes_to_pointer` is the first byte's, or address-built. -/
theorem ptr_from {dbs : List memory_byte} {p : Equiv.Bridge.VPtr}
    (h : memory_bytes_to_pointer dbs = raise_ret (some p)) :
    (∃ mb ∈ dbs, p ∈ mbPtrs mb) ∨ p.2 = some [] := by
  unfold memory_bytes_to_pointer at h
  split at h
  · simp only [bind] at h
    obtain ⟨y, -, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h
    | some v =>
      cases v with
      | true => cases h; exact .inl ⟨_, List.mem_cons_self .., by simp [mbPtrs]⟩
      | false => exact .inr (addr_ptr_nil h)
  · simp only [bind] at h
    obtain ⟨y, -, h⟩ := eou_bind_ret h
    cases y with
    | none => cases h
    | some v =>
      cases v with
      | true => cases h; exact .inl ⟨_, List.mem_cons_self .., by simp [mbPtrs, mbitPtrs]⟩
      | false => exact .inr (addr_ptr_nil h)
  · exact .inr (addr_ptr_nil h)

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

theorem dvPtrs_base_nil {x : dvalue_base} (h : ∀ p, x ≠ DVALUE_Pointer p) :
    dvPtrs (DVALUE_Base x) = [] := by
  cases x <;> first | rfl | exact absurd rfl (h _)

/-- **The pointers of a deserialised value come from its bytes**: every pointer leaf of
`memory_bytes_to_dvalue dbs dt` is a pointer of a byte of `dbs`, or has empty provenance. -/
theorem deser_ptrs_gen : ∀ (dbs : List memory_byte) (dt : dtyp) (v : dvalue),
    memory_bytes_to_dvalue dbs dt = raise_ret v → FromBytesP dbs (dvPtrs v) := by
  intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs →
        FromBytesP dbs (dvPtrs.dvPtrsL vs))
    (motive3 := fun np s t n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs →
        FromBytesP dbs (dvPtrs.dvPtrsL vs))
    (motive4 := fun np s t ssz n off dbs => ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs →
        FromBytesP dbs (dvPtrs.dvPtrsL vs))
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
    refine fromBytesP_cons ?_ (fromBytesP_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_drop h))
      (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.RelF3.dvPtrs_poison]; exact fromBytesP_nil _
    · exact fromBytesP_mono (fun _ h => mem_of_mem_lu_drop (mem_of_mem_lu_take h)) (ihf f hf)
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
        | none => cases hb; exact fromBytesP_nil _
        | some p =>
          cases hb
          intro q hq
          simp only [dvPtrs, List.mem_singleton] at hq
          subst hq
          rcases ptr_from hy with ⟨mb, hm, hp⟩ | h
          · exact .inl ⟨mb, mem_of_mem_lu_take hm, hp⟩
          · exact .inr h
      | _ =>
        rw [dvPtrs_base_nil (base_not_ptr (by simp) hb)]
        exact fromBytesP_nil _
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.RelF3.dvPtrs_poison]; exact fromBytesP_nil _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h
    rw [Equiv.Whole.RelF4.dvPtrs_canon_nil (Equiv.Whole.RelF4.dvPtrs_packedL _ _ _ _)]
    exact fromBytesP_nil _
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact fromBytesP_canon (ih es hes)
  | case7 dbs pk fs off hps =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; rw [Equiv.Whole.RelF3.dvPtrs_poison]; exact fromBytesP_nil _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact fromBytesP_canon (ih es hl)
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
    refine fromBytesP_cons ?_ (fromBytesP_mono (fun _ h => mem_of_mem_lu_drop h) (ihr r hr))
    rcases Equiv.Whole.RelF4.ite_ret hf with rfl | hf
    · rw [Equiv.Whole.RelF3.dvPtrs_poison]; exact fromBytesP_nil _
    · exact fromBytesP_mono (fun _ h => mem_of_mem_lu_take h) (ihe f hf)

/-- `deser_ptrs_gen`, unfolded. -/
theorem deser_ptrs {dbs : List memory_byte} {dt : dtyp} {v : dvalue}
    (h : memory_bytes_to_dvalue dbs dt = raise_ret v) :
    ∀ p ∈ dvPtrs v, (∃ mb ∈ dbs, p ∈ mbPtrs mb) ∨ p.2 = some [] :=
  deser_ptrs_gen dbs dt v h

end Equiv.Sim.LoadPtrsF6

namespace Equiv.Sim.LoadPtrsF6
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.EOU
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
open Equiv.Whole.RelF4 (eou_bind_ret)

/-- **A returning `load` reads old bytes**: its value is deserialised from bytes of Vellvm's memory
that the pointer's provenance may access (`MemTransferKept.read_bytes_src`). -/
theorem load_bytes {dt : dtyp} {p : Equiv.Bridge.VPtr} {σ σ' : Equiv.Bridge.VState} {v : dvalue}
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr p))) σ = .raise_ret (σ', v)) :
    ∃ bs, memory_bytes_to_dvalue bs dt = raise_ret v ∧ ∀ mb ∈ bs, ∃ z o,
      read_byte_raw_mem (Equiv.Ops.memV σ) z = some (mb, o) ∧
      Vellvm.Semantics.Interfaces.Provenance.access_allowed p.2 o = true := by
  simp only [handle_memoryM] at h
  simp only [read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift] at h
  obtain ⟨⟨σ1, bs⟩, hb, h2⟩ := eou_bind_ret h
  obtain ⟨-, hsrc⟩ := Equiv.Sim.MemTransferKept.read_bytes_src σ p.1 p.2 _ hb
  simp only at h2
  cases hm : memory_bytes_to_dvalue bs dt with
  | raise_ret w =>
    rw [hm] at h2; simp [Functor.map] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ⟨bs, hm, hsrc⟩
  | _ => rw [hm] at h2; simp [Functor.map] at h2

end Equiv.Sim.LoadPtrsF6

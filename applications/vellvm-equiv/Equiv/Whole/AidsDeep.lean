import Equiv.Whole.GlueF4
import Equiv.Whole.RelF3Lock

/-!
# Deep allocation ids of a Vellvm value

`RelF3.dvAids` reads only `DVALUE_Pointer` leaves. A `DVALUE_B` leaf (Vellvm's byte type) can also
carry a pointer: `BYTE_Pointer p i` is chunk `i` of `p`, and `BYTE_Mixed` bits can be `Bit_ptr p i`.
Serialising such a leaf emits bytes that carry `p`'s allocation id (`F6MemTyping.ser_aids_needs_noBV`).
`dvAidsDeep` counts those payload ids too, so that "the bytes a value serialises to carry only the
value's ids" holds with no typing premise (`ser_aidsDeep`/`deser_aidsDeep`).

* `bvAids`: the ids of a `dvalue_bv` payload; at `8` bits it is `GlueF4.mbAids` (`bvAids_eight`).
* `dvAidsDeep`: `dvAids` plus `bvAids` at each `DVALUE_B` leaf.
* `dvAids_sub_deep`: every `dvAids` id is a `dvAidsDeep` id.
-/

namespace Equiv.Whole.AidsDeep

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The allocation ids of a `dvalue_bv` payload: the pointer of a `BYTE_Pointer` chunk, and the
pointers of a `BYTE_Mixed`'s `Bit_ptr` bits. -/
def bvAids {sz} : dvalue_bv sz → List N
  | BYTE_Pointer p _ => (Equiv.Bridge.VPtr.aid? p).toList
  | BYTE_I _ => []
  | BYTE_Mixed bits => Equiv.Whole.GlueF4.mbitAids bits

theorem bvAids_eight (b : dvalue_bv 8) : bvAids b = Equiv.Whole.GlueF4.mbAids b := by
  cases b <;> rfl

/-- **The deep allocation ids of a Vellvm value**: `RelF3.dvAids`, and also the ids carried by the
payload of each `DVALUE_B` leaf (`bvAids`). -/
def dvAidsDeep : dvalue → List N
  | DVALUE_Base (DVALUE_Pointer a) => (Equiv.Bridge.VPtr.aid? a).toList
  | DVALUE_Base (DVALUE_B _ bv) => bvAids bv
  | DVALUE_Base _ => []
  | DVALUE_Struct _ fs => dvAidsDeepL fs
  | DVALUE_Array _ es => dvAidsDeepL es
where
  dvAidsDeepL : List dvalue → List N
    | [] => []
    | v :: vs => dvAidsDeep v ++ dvAidsDeepL vs

mutual
/-- **Every `dvAids` id is a deep id.** -/
theorem dvAids_sub_deep : ∀ (v : dvalue), ∀ k ∈ Equiv.Whole.RelF3.dvAids v, k ∈ dvAidsDeep v
  | DVALUE_Base b, k, hk => by
    cases b <;> simp_all [Equiv.Whole.RelF3.dvAids, dvAidsDeep]
  | DVALUE_Struct _ fs, k, hk => by
    simp only [Equiv.Whole.RelF3.dvAids, dvAidsDeep] at hk ⊢
    exact dvAidsL_sub_deep fs k hk
  | DVALUE_Array _ es, k, hk => by
    simp only [Equiv.Whole.RelF3.dvAids, dvAidsDeep] at hk ⊢
    exact dvAidsL_sub_deep es k hk
theorem dvAidsL_sub_deep : ∀ (vs : List dvalue), ∀ k ∈ Equiv.Whole.RelF3.dvAids.dvAidsL vs,
    k ∈ dvAidsDeep.dvAidsDeepL vs
  | [], k, hk => by simp [Equiv.Whole.RelF3.dvAids.dvAidsL] at hk
  | v :: vs, k, hk => by
    simp only [Equiv.Whole.RelF3.dvAids.dvAidsL, dvAidsDeep.dvAidsDeepL, List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact .inl (dvAids_sub_deep v k hk)
    · exact .inr (dvAidsL_sub_deep vs k hk)
end

theorem mem_dvAidsDeepL_iff {k : N} : ∀ {vs : List dvalue},
    k ∈ dvAidsDeep.dvAidsDeepL vs ↔ ∃ v ∈ vs, k ∈ dvAidsDeep v
  | [] => by simp [dvAidsDeep.dvAidsDeepL]
  | v :: vs => by simp [dvAidsDeep.dvAidsDeepL, mem_dvAidsDeepL_iff]

/-! ## Constants carry no deep id -/

theorem deep_canon {dt : dtyp} {vs : List dvalue} {k : N} (h : k ∈ dvAidsDeep (canonicalize_agg dt vs)) :
    ∃ v ∈ vs, k ∈ dvAidsDeep v := by
  unfold canonicalize_agg at h
  split at h
  · simp [dvAidsDeep] at h
  · split at h <;> simp_all [dvAidsDeep, mem_dvAidsDeepL_iff]

theorem deepL_nil {vs : List dvalue} (h : ∀ v ∈ vs, dvAidsDeep v = []) : dvAidsDeep.dvAidsDeepL vs = [] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [dvAidsDeep.dvAidsDeepL, List.append_eq_nil_iff]
    exact ⟨h v List.mem_cons_self, ih fun w hw => h w (List.mem_cons_of_mem _ hw)⟩

theorem deep_empty (dt : dtyp) : dvAidsDeep (empty_dvalue_of_dtyp dt) = [] := by
  induction dt using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; rfl
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvAidsDeep]
    exact deepL_nil fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact ih x hx
  | case3 vc sz t ih =>
    rw [empty_dvalue_of_dtyp]; simp only [dvAidsDeep]
    exact deepL_nil fun v hv => by rw [List.eq_of_mem_replicate hv]; exact ih

theorem deep_poison (dt : dtyp) : dvAidsDeep (poison_of_dtyp dt) = [] := by
  unfold poison_of_dtyp; split
  · exact deep_empty dt
  · rfl

theorem deep_default (dt : dtyp) : ∀ v, default_dvalue_of_dtyp dt = raise_ret v → dvAidsDeep v = [] := by
  induction dt using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_FP fp => cases fp <;> (cases hv <;> rfl)
    | _ => (cases hv <;> rfl)
  | case2 pk fs ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      simp only [dvAidsDeep]
      exact deepL_nil fun w hw => by
        obtain ⟨x, hx, hxw⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ fs vs hm w hw
        exact ih x hx w hxw
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      simp only [dvAidsDeep]
      exact deepL_nil fun u hu => by
        rw [Equiv.Sim.InstrF2.repeat_acc_eq] at hu
        rw [List.eq_of_mem_replicate hu]; exact ih w hm
    | _ => rw [hm] at hv; cases hv

end Equiv.Whole.AidsDeep

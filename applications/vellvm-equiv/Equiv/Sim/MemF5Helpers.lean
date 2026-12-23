import Equiv.Sim.NoFrag4Code
import Equiv.Corr.FragmentF5
import Equiv.Ops.LayoutMemTyF5

/-!
# F5's memory-type helpers

The F3/F4 `load`, `store` and `alloca` simulations (`InstrF3`, `InstrF3LoadGep`, `InstrF4Mem`,
`NoFrag4Code`, `RelF3Excused`, `RelF4Walk`) use a family of helpers about an F3 memory type
(`Corr.memTyD`: whole-byte integers, integer vectors, arrays and non-packed structs of them; no
`ptr`, no floating point). F5's memory types (`Corr.memTyD5`, `FragmentX.memTyOk 5`) add `float`
and `double` leaves, also inside arrays and structs, and no floating-point vector. This file
restates each helper at `memTyD5`, for `load_sim5A`/`store_sim5A`/`alloca_sim5`.
Each statement is the F3/F4 one with `Corr.memTyD` replaced by `Corr.memTyD5`:

* `memTyD_memTyD5`: F3/F4's memory types are F5's (where a helper reduces to the old one).
* the type side of `load`: `loadLeaves_of_memTyD5` (`LoadLeaves`: Vellvm reads `float`/`double`
  leaves without an error) and `psnTy_of_memTyD5` (`PsnTy` of the `TyRel` image: no byte type).
* the value side of `load`: a value at an F5 memory type has no pointer leaf (`noPtrIn_of5`), no
  pointer at its top or in a vector lane (`noPtrTop_of5`), and no provenance-free pointer
  (`valNoprov_of_memTyD5`).
* the layout: `byteTy5_of` (an F5 memory type that LLVM2Lean accepts is `LayoutMemTyF5.byteTy5`),
  `layEq_of5`, `layAgree_ofS5`, `layAgree_of5`.
* the bytes of `store`: `bitsTy_of_memTyD5` (`InstrF3.BitsTy`: no `ptr`, no byte type),
  `encode_noFrag_of_memTyD5` (the encoding has no pointer fragment) and `noFrag4_store5`
  (`NoFrag4Code.noFrag4_store`).
* the stored operand: `memTyD5_tyD5` (an F5 memory type is an F5 register type; replaces
  `InstrF3.memTyD_tyD2`, because F5's operand lemma `OpdF5.opd_sim5` takes `tatomD5`).
* `alloca` and the walk: `memTyD5_storeSize_pos` (`RelF3Excused.memTyD_storeSize_pos`),
  `memTyD5_arr` (`RelF4Walk.memTyD_arr`) and `dtyp_eqb_void_of_memTyD5`
  (`RelF4Walk.dtyp_eqb_void_of_memTyD`).

`RelF4Walk.atomD3_of_atomD4_memTy` has no F5 version: `instrOkD5` gives `atomD5` for a stored
value directly.

**Status:** proved. Each proof follows
its F3/F4 original, with the `float`/`double` cases added; the auxiliary lemmas (`memTyD5L_mem`,
`byteTy5_of_memTyD5`, `memTyL5_bits_pos`, the list companions) are the originals' at F5.
The instances and mutations are in `MemF5HelpersExamples.lean`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap TyRel ValRel MemMap)
open Equiv.Sim.InstrF4Mem (NoFrag4)
open LLVM2Lean.IR (Val St Mem)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Sim.MemF5Helpers

/-! ## F3/F4's memory types are F5's -/

mutual
/-- **An F3/F4 memory type is an F5 one** (`memTyD5` adds `float`/`double` leaves only). -/
theorem memTyD_memTyD5 : ∀ {dt : dtyp}, Equiv.Corr.memTyD dt = true → Equiv.Corr.memTyD5 dt = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [Equiv.Corr.memTyD, Equiv.Corr.memTyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [Equiv.Corr.memTyD, Equiv.Corr.memTyD5]
    | _ => simp [Equiv.Corr.memTyD] at h
  | .DTYPE_Array false _ t, h => by
    simp only [Equiv.Corr.memTyD, Equiv.Corr.memTyD5, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, memTyD_memTyD5 h.2⟩
  | .DTYPE_Struct false ts, h => by
    simp only [Equiv.Corr.memTyD, Equiv.Corr.memTyD5, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, memTyDL_memTyD5L h.2⟩
  | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD] at h
/-- `memTyD_memTyD5` on every field. -/
theorem memTyDL_memTyD5L : ∀ {dts : List dtyp}, Equiv.Corr.memTyDL dts = true →
    Equiv.Corr.memTyD5L dts = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [Equiv.Corr.memTyDL, Equiv.Corr.memTyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD_memTyD5 h.1, memTyDL_memTyD5L h.2⟩
end

/-! ## `load`: the type side -/

mutual
/-- **An F5 memory type's leaves are whole-byte integers, `float` or `double`**
(`InstrF3.loadLeaves_of_memTyD`): Vellvm's reader decodes them without an error. -/
theorem loadLeaves_of_memTyD5 : ∀ {dt : dtyp}, Equiv.Corr.memTyD5 dt = true → Equiv.Ops.LoadLeaves dt
  | .DTYPE_Base (.DTYPE_I sz), h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simpa only [Equiv.Corr.memTyD5] using h)
      simp only [Equiv.Ops.LoadLeaves]; omega
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ | .DTYPE_Base (.DTYPE_FP .FP_double), _ => trivial
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I sz)), h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases
        (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
      simp only [Equiv.Ops.LoadLeaves]; omega
  | .DTYPE_Array false _ t, h => by
      simp only [Equiv.Ops.LoadLeaves]
      exact loadLeaves_of_memTyD5 (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Ops.LoadLeaves]
      exact loadLeavesL_of_memTyD5L (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP .FP_half), h | .DTYPE_Base (.DTYPE_FP .FP_bfloat), h
  | .DTYPE_Base (.DTYPE_FP .FP_x86_fp80), h | .DTYPE_Base (.DTYPE_FP .FP_fp128), h
  | .DTYPE_Base (.DTYPE_FP .FP_ppc_fp128), h
  | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD5] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [Equiv.Corr.memTyD5] at h
/-- `loadLeaves_of_memTyD5` on every field. -/
theorem loadLeavesL_of_memTyD5L : ∀ {dts : List dtyp}, Equiv.Corr.memTyD5L dts = true →
    Equiv.Ops.LoadLeavesList dts
  | [], _ => trivial
  | _ :: _, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      exact ⟨loadLeaves_of_memTyD5 h.1, loadLeavesL_of_memTyD5L h.2⟩
end

mutual
/-- **An F5 memory type's `TyRel` image has no byte type** and only byte-sized vector elements
(`InstrF3.psnTy_of_memTyD`): its all-poison decode is `poisonOf`. -/
theorem psnTy_of_memTyD5 : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
    Equiv.Corr.memTyD5 dt = true → Equiv.Ops.PsnTy t
  | _, _, .int sz, h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simpa only [Equiv.Corr.memTyD5] using h)
      simp only [Equiv.Ops.PsnTy]; omega
  | _, _, .fp _ _ _, _ => trivial
  | _, _, .vec _ _ _ he, h => by
      cases he with
      | int sz =>
        have := Equiv.Ops.LayoutMemTy.bw_cases
          (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
        simp only [Equiv.Ops.PsnTy, LLVM2Lean.IR.Ty.bits, LLVM2Lean.IR.Ty.layout]; omega
      | _ => simp [Equiv.Corr.memTyD5] at h
  | _, _, .arr _ _ _ he, h => by
      simp only [Equiv.Ops.PsnTy]
      exact psnTy_of_memTyD5 he (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
  | _, _, .struct p _ _ hs, h => by
      cases p
      · simp only [Equiv.Ops.PsnTy]
        exact psnTyL_of_memTyD5L hs (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2)
      · simp [Equiv.Corr.memTyD5] at h
  | _, _, .byte _, h | _, _, .ptr, h | _, _, .void, h => by simp [Equiv.Corr.memTyD5] at h
/-- `psnTy_of_memTyD5` on every field. -/
theorem psnTyL_of_memTyD5L : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, Equiv.Bridge.TyRelList dts ts →
    Equiv.Corr.memTyD5L dts = true → Equiv.Ops.PsnTyList ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at hd
      exact ⟨psnTy_of_memTyD5 h hd.1, psnTyL_of_memTyD5L hs hd.2⟩
end

/-! ## `load`: the value side -/

mutual
/-- **A value at an F5 memory type has no provenance-free pointer** (`memTyD5` has no `ptr`;
`InstrF3.valNoprov_of_memTyD`): the loaded value keeps `LocalsLive.NoNoprov`. -/
theorem valNoprov_of_memTyD5 {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val}, ValRel ι dt v w →
    Equiv.Corr.memTyD5 dt = true → Equiv.Whole.RelF3.valNoprov w = false
  | _, _, _, .int .., _ => rfl
  | _, _, _, .float .., _ => rfl
  | _, _, _, .double .., _ => rfl
  | _, _, _, .ptr .., hd => by simp [Equiv.Corr.memTyD5] at hd
  | _, _, _, .none, _ => rfl
  | _, _, _, .poison _ t _, _ => Equiv.Sim.InstrF3.fill_noprov _ t
  | _, _, _, .struct pk _ _ _ hf, hd => by
    cases pk
    · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at hd
      simp only [Equiv.Whole.RelF3.valNoprov]; exact valNoprovL_of_fields5 hf hd.2
    · simp [Equiv.Corr.memTyD5] at hd
  | _, _, _, .arr _ _ _ _ _ _ _ he, hd => by
    simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at hd
    simp only [Equiv.Whole.RelF3.valNoprov]; exact valNoprovL_of_elts5 he hd.2
  | _, _, _, .vec _ dt _ _ _ _ _ he, hd => by
    simp only [Equiv.Whole.RelF3.valNoprov]
    refine valNoprovL_of_elts5 he ?_
    match dt, hd with
    | .DTYPE_Base (.DTYPE_I sz), hd => simp [Equiv.Corr.memTyD5] at hd ⊢; exact hd.2
/-- `valNoprov_of_memTyD5` on the fields of a struct. -/
theorem valNoprovL_of_fields5 {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → Equiv.Corr.memTyD5L dts = true →
    Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons hv hr, hd => by
    simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at hd
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, valNoprov_of_memTyD5 hv hd.1,
      valNoprovL_of_fields5 hr hd.2, Bool.false_or]
/-- `valNoprov_of_memTyD5` on the elements of an array or vector. -/
theorem valNoprovL_of_elts5 {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → Equiv.Corr.memTyD5 dt = true →
    Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons hv hr, hd => by
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, valNoprov_of_memTyD5 hv hd,
      valNoprovL_of_elts5 hr hd, Bool.false_or]
end

/-- **A value at an F5 memory type has no pointer at its top or in a vector lane**
(`InstrF3.noPtrTop_of`): `ValMd.apply {}` is the identity on it. -/
theorem noPtrTop_of5 {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (hv : ValRel ι dt v w)
    (hd : Equiv.Corr.memTyD5 dt = true) : Equiv.Sim.InstrF3.NoPtrTop w := by
  cases hv with
  | int => trivial
  | float => trivial
  | double => trivial
  | ptr => simp [Equiv.Corr.memTyD5] at hd
  | none => simp [Equiv.Corr.memTyD5] at hd
  | struct => trivial
  | arr => trivial
  | poison dt t htt =>
    match dt, hd, htt with
    | .DTYPE_Base (.DTYPE_I _), _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htt; subst htt; trivial
    | .DTYPE_Base (.DTYPE_FP .FP_float), _, htt | .DTYPE_Base (.DTYPE_FP .FP_double), _, htt =>
      simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at htt
      subst htt; trivial
    | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at htt; subst htt
      simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill, Equiv.Sim.InstrF3.NoPtrTop]
    | .DTYPE_Array false n dt', _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
      obtain ⟨t', -, rfl⟩ := htt; trivial
    | .DTYPE_Struct false ts, _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
      obtain ⟨t', -, rfl⟩ := htt; trivial
  | vec n dt t vs ws ht hl he =>
    cases dt with
    | DTYPE_Base b =>
      cases b <;> simp [Equiv.Corr.memTyD5] at hd
      exact Equiv.Sim.InstrF3.not_ptr_elts he
    | _ => simp [Equiv.Corr.memTyD5] at hd

/-- A field of an F5 memory struct type is an F5 memory type (`InstrF3.memTyDL_mem`). -/
theorem memTyD5L_mem {ts : List dtyp} {t : dtyp} (h : Equiv.Corr.memTyD5L ts = true) (ht : t ∈ ts) :
    Equiv.Corr.memTyD5 t = true := by
  induction ts with
  | nil => cases ht
  | cons t0 ts ih =>
    simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact ih h.2 ht

/-- **A value at an F5 memory type has no pointer leaf** (`InstrF3.noPtrIn_of`): the loaded value
keeps `LocalsLive`. -/
theorem noPtrIn_of5 {ι : PtrMap} {p : Equiv.Bridge.VPtr} {v : dvalue} (hp : Equiv.Sim.InstrF3.PtrIn p v) :
    ∀ {dt : dtyp} {w : Val}, ValRel ι dt v w → Equiv.Corr.memTyD5 dt = true → False := by
  induction hp with
  | base => intro dt w hv hd; cases hv; simp [Equiv.Corr.memTyD5] at hd
  | @struct pk fs v0 hm _ ih =>
    intro dt w hv hd
    cases hv with
    | struct _ dts vs ws hf =>
      revert hd; cases pk <;> intro hd
      · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at hd
        obtain ⟨dt', w', hd', hv'⟩ := Equiv.Sim.InstrF3.fields_mem hf hm
        exact ih hv' (memTyD5L_mem hd.2 hd')
      · simp [Equiv.Corr.memTyD5] at hd
  | array hm _ ih =>
    intro dt w hv hd
    cases hv with
    | arr n dt' t vs ws _ _ he =>
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at hd
      obtain ⟨w', hv'⟩ := Equiv.Sim.InstrF3.elts_mem he hm
      exact ih hv' hd.2
    | vec n dt' t vs ws _ _ he =>
      obtain ⟨w', hv'⟩ := Equiv.Sim.InstrF3.elts_mem he hm
      match dt', hd, hv' with
      | .DTYPE_Base (.DTYPE_I sz), hd, hv' =>
        exact ih hv' (by simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at hd ⊢; exact hd.2)

/-! ## Layout -/

mutual
/-- **An F5 memory type that LLVM2Lean accepts (`sized`) is one of `LayoutMemTyF5`'s**
(`InstrF3.byteTy_of`). -/
theorem byteTy5_of : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → Equiv.Corr.memTyD5 dt = true →
    t.sized = true → Equiv.Ops.LayoutMemTyF5.byteTy5 dt = true
  | _, _, .int _, hd, _ => by simpa [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5] using hd
  | _, _, .fp v _ _, hd, _ => by
      cases v <;> simp [Equiv.Corr.memTyD5] at hd <;> rfl
  | _, _, .vec _ _ _ h, hd, hs => by
      cases h <;> simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5, LLVM2Lean.IR.Ty.sized]
  | _, _, .arr _ _ _ h, hd, hs => by
      simp only [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5, LLVM2Lean.IR.Ty.sized] at hd hs ⊢
      exact byteTy5_of h (Bool.and_eq_true _ _ ▸ hd).2 hs
  | _, _, .struct p _ _ h, hd, hs => by
      cases p
      · simp only [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5, LLVM2Lean.IR.Ty.sized] at hd hs ⊢
        exact byteTyL5_of h (Bool.and_eq_true _ _ ▸ hd).2 hs
      · simp [Equiv.Corr.memTyD5] at hd
  | _, _, .byte _, hd, _ | _, _, .ptr, hd, _ | _, _, .void, hd, _ => by
      simp [Equiv.Corr.memTyD5] at hd
/-- `byteTy5_of` on every field. -/
theorem byteTyL5_of : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, Equiv.Bridge.TyRelList dts ts →
    Equiv.Corr.memTyD5L dts = true → LLVM2Lean.IR.Ty.allSized ts = true →
    Equiv.Ops.LayoutMemTyF5.byteTyL5 dts = true
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h hs, hd, hz => by
      simp only [Equiv.Corr.memTyD5L, Equiv.Ops.LayoutMemTyF5.byteTyL5, LLVM2Lean.IR.Ty.allSized,
        Bool.and_eq_true] at hd hz ⊢
      exact ⟨byteTy5_of h hd.1 hz.1, byteTyL5_of hs hd.2 hz.2⟩
end

/-- **The two layouts of an F5 memory type agree** (`InstrF3.layEq_of`): store size and
alignment (`LayEq`), and LLVM2Lean can store it. -/
theorem layEq_of5 {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : Equiv.Corr.memTyD5 dt = true)
    (hs : t.sized = true) : Equiv.Ops.LayoutMemTy.LayEq dt t ∧ t.storable = true := by
  obtain ⟨t', h1, h2, -, -, h5⟩ := Equiv.Ops.LayoutMemTyF5.good5 dt (byteTy5_of ht hd hs)
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h1)
  exact ⟨h2, h5⟩

/-- **`LayoutAgree` and `ByteVecs` of an F5 memory type** (`InstrF3.layAgree_ofS`). -/
theorem layAgree_ofS5 {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t)
    (hd : Equiv.Corr.memTyD5 dt = true) (hs : t.sized = true) :
    Equiv.Ops.LayoutAgree dt t ∧ Equiv.Ops.ByteVecs t := by
  obtain ⟨t', h1, -, h3, h4, -⟩ := Equiv.Ops.LayoutMemTyF5.good5 dt (byteTy5_of ht hd hs)
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h1)
  exact ⟨⟨h1, h3⟩, h4⟩

/-- `layAgree_ofS5`'s first half (`InstrF3.layAgree_of`). -/
theorem layAgree_of5 {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t)
    (hd : Equiv.Corr.memTyD5 dt = true) (hs : t.sized = true) : Equiv.Ops.LayoutAgree dt t :=
  (layAgree_ofS5 ht hd hs).1

/-! ## `store`: the bytes -/

mutual
/-- **An F5 memory type's `TyRel` image has no `ptr` and no byte type** (`InstrF3.bitsTy_of_memTyD`;
`BitsTy` admits `.fp`). -/
theorem bitsTy_of_memTyD5 : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t →
    Equiv.Corr.memTyD5 dt = true → Equiv.Sim.InstrF3.BitsTy t
  | _, _, .int _, _ => trivial
  | _, _, .fp _ _ _, _ => trivial
  | _, _, .arr _ _ _ h, hd => by
    simp only [Equiv.Corr.memTyD5] at hd; simp only [Equiv.Sim.InstrF3.BitsTy]
    exact bitsTy_of_memTyD5 h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .vec _ dt _ h, hd => by
    cases h with
    | int => trivial
    | _ => simp [Equiv.Corr.memTyD5] at hd
  | _, _, .struct false _ _ h, hd => by
    simp only [Equiv.Corr.memTyD5] at hd; simp only [Equiv.Sim.InstrF3.BitsTy]
    exact bitsTyL_of_memTyD5L h (Bool.and_eq_true _ _ ▸ hd).2
  | _, _, .struct true _ _ _, hd => by simp [Equiv.Corr.memTyD5] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd => by simp [Equiv.Corr.memTyD5] at hd
/-- `bitsTy_of_memTyD5` on every field. -/
theorem bitsTyL_of_memTyD5L : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, Equiv.Bridge.TyRelList dts ts →
    Equiv.Corr.memTyD5L dts = true → Equiv.Sim.InstrF3.BitsTyL ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
    simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at hd
    exact ⟨bitsTy_of_memTyD5 h hd.1, bitsTyL_of_memTyD5L hs hd.2⟩
end

/-- **A store at an F5 memory type writes no pointer fragment** (`InstrF3.encode_noFrag_of_memTyD`). -/
theorem encode_noFrag_of_memTyD5 {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t)
    (hd : Equiv.Corr.memTyD5 dt = true) (w : Val) :
    ∀ x ∈ LLVM2Lean.IR.encode t w, ∀ q j as, x ≠ .frag q j as := by
  intro x hx q j as h
  obtain ⟨a, b, rfl⟩ := Equiv.Sim.InstrF3.encode_bits t (bitsTy_of_memTyD5 ht hd) w x hx
  cases h

/-- **`store` at an F5 memory type keeps `NoFrag4`** (`NoFrag4Code.noFrag4_store`): the bytes
written are `encode t w`, which holds no fragment; locals and `μ` unchanged. -/
theorem noFrag4_store5 {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {dt : dtyp} {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.PPtr} {w : Val} {al : Nat} {m' : Mem}
    (hN : NoFrag4 μ s ex l) (ht : TyRel dt t) (hd : Equiv.Corr.memTyD5 dt = true)
    (hS : s.mem.store t p w al = .ok m') : NoFrag4 μ (s.setMem m') ex l := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hS
  exact Equiv.Sim.NoFrag4Code.noFrag4_setMem hN
    (Equiv.Sim.NoFrag4Code.NoNewFrag.writeBytes _ _ _ _ (encode_noFrag_of_memTyD5 ht hd w))

/-! ## `store`: the stored operand -/

mutual
/-- **An F5 memory type is an F5 register type** (`InstrF3.memTyD_tyD2` at F5): the stored
operand of an F5 `store` is a typed F5 atom (`tatomD5`), as `OpdF5.opd_sim5` takes. -/
theorem memTyD5_tyD5 : (t : dtyp) → Equiv.Corr.memTyD5 t = true → Equiv.Corr.tyD5 t = true
  | .DTYPE_Base b, h => by
    cases b with
    | DTYPE_FP v => cases v <;> simp_all [Equiv.Corr.memTyD5, Equiv.Corr.tyD5]
    | _ => simp_all [Equiv.Corr.memTyD5, Equiv.Corr.tyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Corr.tyD5]
    | _ => simp [Equiv.Corr.memTyD5] at h
  | .DTYPE_Array false _ t, h => by
    simp only [Equiv.Corr.memTyD5, Equiv.Corr.tyD5] at h ⊢
    exact memTyD5_tyD5 t (Bool.and_eq_true _ _ ▸ h).2
  | .DTYPE_Struct false ts, h => by
    simp only [Equiv.Corr.memTyD5, Equiv.Corr.tyD5] at h ⊢
    exact memTyD5L_tyD5L ts (Bool.and_eq_true _ _ ▸ h).2
  | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD5] at h
/-- `memTyD5_tyD5` on every field. -/
theorem memTyD5L_tyD5L : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true → Equiv.Corr.tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Corr.memTyD5L, Equiv.Corr.tyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD5_tyD5 t h.1, memTyD5L_tyD5L ts h.2⟩
end

/-! ## `alloca` and the walk -/

mutual
/-- `memTyD5` is stricter than `LayoutMemTyF5.byteTy5` (`RelF3Excused.byteTy_of_memTyD`). -/
theorem byteTy5_of_memTyD5 : (dt : dtyp) → Equiv.Corr.memTyD5 dt = true →
    Equiv.Ops.LayoutMemTyF5.byteTy5 dt = true
  | .DTYPE_Base b, h => by
      cases b with
      | DTYPE_FP v => cases v <;> simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
      | _ => simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
  | .DTYPE_Array true n t, h => by
      cases t with
      | DTYPE_Base b =>
        cases b <;> simp_all [Equiv.Corr.memTyD5, Equiv.Ops.LayoutMemTyF5.byteTy5]
        omega
      | _ => simp [Equiv.Corr.memTyD5] at h
  | .DTYPE_Array false n t, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTy5]
      exact byteTy5_of_memTyD5 t h.2
  | .DTYPE_Struct false ts, h => by
      simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTy5]
      exact byteTyL5_of_memTyD5L ts h.2
  | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD5] at h
/-- `byteTy5_of_memTyD5` on every field. -/
theorem byteTyL5_of_memTyD5L : (ts : List dtyp) → Equiv.Corr.memTyD5L ts = true →
    Equiv.Ops.LayoutMemTyF5.byteTyL5 ts = true
  | [], _ => rfl
  | t :: ts, h => by
      simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
      simp only [Equiv.Ops.LayoutMemTyF5.byteTyL5, Bool.and_eq_true]
      exact ⟨byteTy5_of_memTyD5 t h.1, byteTyL5_of_memTyD5L ts h.2⟩
end

section D44
open LLVM2Lean.IR

/-- **D-0044 at F5, LLVM2Lean's side**: an F5 memory type has a positive bit size
(`Corr.memTyL_bits_pos` with the `float`/`double` leaves). -/
theorem memTyL5_bits_pos : (t : Ty) → Equiv.Corr.memTyL5 t = true → 0 < t.layout.bits
  | .int w, h => by
    simp only [Equiv.Corr.memTyL5] at h
    exact Equiv.Corr.byteWidthL_pos h
  | .fp .float, _ | .fp .double, _ => by decide
  | .vec n (.int w), h => by
    simp only [Equiv.Corr.memTyL5, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Ty.layout]
    have : 0 < w := Equiv.Corr.byteWidthL_pos h.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) this
  | .arr n t, h => by
    simp only [Equiv.Corr.memTyL5, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have ht := memTyL5_bits_pos t h.2
    simp only [Ty.layout, LLVM2Lean.IR.Layout.allocSize, LLVM2Lean.IR.Layout.storeSize]
    have := LLVM2Lean.IR.le_alignTo ((t.layout.bits + 7) / 8) t.layout.align
    have : 0 < (t.layout.bits + 7) / 8 := by omega
    have := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.lt_of_lt_of_le this ‹_›)
    omega
  | .struct false (t :: ts), h => by
    simp only [Equiv.Corr.memTyL5, Equiv.Corr.memTyL5L, Bool.and_eq_true] at h
    have ht := memTyL5_bits_pos t h.2.1
    simp only [Ty.layout, Ty.layoutFields]
    have h1 := Equiv.Corr.layoutFields_fst_ge false ts
      (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
      (max 1 (Ty.layout t).align)
    have h2 := LLVM2Lean.IR.le_alignTo ((t.layout.bits + 7) / 8) t.layout.align
    have h3 := LLVM2Lean.IR.le_alignTo
      (Ty.layoutFields false ts (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
        (max 1 (Ty.layout t).align)).1
      (Ty.layoutFields false ts (LLVM2Lean.IR.alignTo 0 (Ty.layout t).align + (Ty.layout t).allocSize)
        (max 1 (Ty.layout t).align)).2
    simp only [LLVM2Lean.IR.Layout.allocSize, LLVM2Lean.IR.Layout.storeSize] at h1 h2 h3 ⊢
    simp only [ite_false, Bool.false_eq_true] at h1 h3 ⊢
    omega
  | .struct false [], h => by simp [Equiv.Corr.memTyL5] at h
  | .struct true _, h | .void, h | .byte _, h | .ptr _, h => by simp [Equiv.Corr.memTyL5] at h
  | .fp .half, h | .fp .bfloat, h | .fp .x86_fp80, h | .fp .fp128, h => by simp [Equiv.Corr.memTyL5] at h
  | .vec _ .void, h | .vec _ (.byte _), h | .vec _ (.fp _), h | .vec _ (.ptr _), h
  | .vec _ (.vec _ _), h | .vec _ (.arr _ _), h | .vec _ (.struct _ _), h => by simp [Equiv.Corr.memTyL5] at h

end D44

/-- **An F5 memory type has a positive store size** (`RelF3Excused.memTyD_storeSize_pos`). -/
theorem memTyD5_storeSize_pos {dt : dtyp} (h : Equiv.Corr.memTyD5 dt = true) :
    0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  obtain ⟨t, h1, h2, -, -, -⟩ := Equiv.Ops.LayoutMemTyF5.good5 dt (byteTy5_of_memTyD5 dt h)
  have ht : TyRel dt t := Equiv.Bridge.toTy?_eq_some_iff.mp h1
  rw [h2.1]
  have := memTyL5_bits_pos t (Equiv.Corr.tyRel_memTyL5 ht h)
  simp only [LLVM2Lean.IR.Ty.storeSize, LLVM2Lean.IR.Layout.storeSize]; omega

/-- **The element type of an F5 memory array or vector type is an F5 memory type**
(`RelF4Walk.memTyD_arr`). -/
theorem memTyD5_arr {v : Bool} {n : N} {t : dtyp} (h : Equiv.Corr.memTyD5 (.DTYPE_Array v n t) = true) :
    Equiv.Corr.memTyD5 t = true := by
  cases v with
  | false => simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h; exact h.2
  | true =>
    rcases t with (b | _ | _) <;> try simp [Equiv.Corr.memTyD5] at h
    cases b <;> simp_all [Equiv.Corr.memTyD5]

/-- **An F5 memory type is not `void`** (`RelF4Walk.dtyp_eqb_void_of_memTyD`). -/
theorem dtyp_eqb_void_of_memTyD5 {t : dtyp} (h : Equiv.Corr.memTyD5 t = true) :
    dtyp_eqb t (DTYPE_Base DTYPE_Void) = false := by
  cases t with
  | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
  | _ => rfl

end Equiv.Sim.MemF5Helpers

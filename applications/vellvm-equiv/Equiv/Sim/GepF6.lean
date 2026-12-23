import Equiv.Sim.GepF5
import Equiv.Whole.WalkOkF6

/-!
# F6's `getelementptr` for `opSim6`

`gep_sim6A` is the `getelementptr` arm of `WalkOkF6.opSim6`: `GepF5.gep_sim5A4` at F6, concluding
`WalkOkF6.CodeSim6A` (ok with the counter unchanged, or UB on both sides; no excused alternative).
F6 changes three things for `gep`:

* **The source type may contain `ptr`** (`FragmentX.memTyOk 6`): `memTyD6`/`memTyL6` are F5's
  memory types with `ptr` leaves. A `ptr` leaf is a scalar like `int` (no `gep` step goes into it,
  its store size is 8), so the F5 helpers carry over with one more scalar case: `memTyL6_bits_pos`,
  `walkE_zero6`, `termsE_zero6`, `steps_h_bound6`, `gep_steps_bound6`, `gepOk_of_wf6`, `gep_core6`.
* **The address may be a dangling stack pointer** (`WalkOkF6.LocalsLive6`, `StackPtr6`): a `gep`
  computes an address and does not access memory, so it is not `F6.BadDangling`. `AddrCase6` is
  `InstrF4Mem.AddrCase4` with `StackPtr6` for `LiveStackPtr`; `gep_core5` only reads the block's
  record and the address bound (`MemF6.vab.base`) and `MemInv.rel`, which hold for a dead block too.
* **No excuse**: `GepExcused` must be refuted by the caller (`hnex`, from `¬ Bad6`'s
  `BadInbounds`), and the step's `Side` is the caller's (`hpost`).

Duplication:
* `memTyD6`/`good6`/`goodL6`/`good6_of`/`ptr_lay` restate
  `InstrF6Mem`'s.
* `memTyL6`, `tyRel_memTyL6`, `memTyL6_bits_pos` are `Corr.memTyL5`, `Corr.tyRel_memTyL5`,
  `MemF5Helpers.memTyL5_bits_pos` with the `ptr` case.
* The sections NF, Bound and the cores are `GepF5`'s, line for line, at `memTyD6`/`memTyL6`.
* `addr_opd6L` is `AddrOpdF6.addr_opd6`'s proof with `LocalsLive6` in place of its `hLe`
  (`LivePtr4`): at a `gep`, a dangling stack pointer is a legal operand, so `addr_opd6`'s `hLe`
  does not hold there.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.InstrF4Mem
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 StackPtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr)

set_option autoImplicit false

namespace Equiv.Sim.GepF6

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## 1. F6's memory types -/

mutual
/-- The memory types of F6 (`FragmentX.memTyOk 6`): F5's (`Corr.memTyD5`) and `ptr`, also inside
arrays and structs; no zero-size part (D-0044). -/
def memTyD6 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Base .DTYPE_Pointer => true
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => n.toNat != 0 && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false n t => n.toNat != 0 && memTyD6 t
  | .DTYPE_Struct false ts => !ts.isEmpty && memTyD6L ts
  | _ => false
def memTyD6L : List dtyp → Bool
  | [] => true
  | t :: ts => memTyD6 t && memTyD6L ts
end

/-! ### Layouts -/

/-- `ptr` has the same layout on both sides: store size 8, alignment 8 (`LayEq`). -/
theorem ptr_lay : Equiv.Ops.LayoutMemTy.LayEq (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := by
  refine ⟨?_, ?_⟩
  · rw [Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp.eq_def]; decide
  · rw [Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment.eq_def]; decide

open Equiv.Ops.LayoutMemTy (LayEq Good int_lay vec_lay arr_lay struct_lay nodeOk_of fieldsOk_of bw_cases vec_idx) in
mutual
/-- **`good` at F6** (`LayoutMemTyF5.good5` with `ptr`): an F6 memory type has LLVM2Lean's `Ty`
with every premise of `MemAgg.ser_ok`, `store_agree` and `alloca_agree` (`LayoutMemTy.Good`). -/
theorem good6 : ∀ dt : dtyp, memTyD6 dt = true → ∃ t, Equiv.Ops.LayoutMemTy.Good dt t
  | .DTYPE_Base .DTYPE_Pointer, _ =>
      ⟨.ptr 0, rfl, ptr_lay, by simp only [Equiv.Ops.layoutOk?]; exact nodeOk_of rfl ptr_lay, trivial, rfl⟩
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ =>
      Equiv.Ops.LayoutMemTyF5.good5 _ rfl
  | .DTYPE_Base (.DTYPE_I sz), h =>
      Equiv.Ops.LayoutMemTyF5.good5 _ (by simpa [memTyD6, Equiv.Ops.LayoutMemTyF5.byteTy5] using h)
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), h =>
      Equiv.Ops.LayoutMemTyF5.good5 _ (by
        simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        simp only [Equiv.Ops.LayoutMemTyF5.byteTy5, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, h.2⟩)
  | .DTYPE_Array false n e, h => by
      have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 e he
      have hl' := arr_lay n e t hl
      refine ⟨.arr n.toNat t, by simp [Equiv.Bridge.toTy?, ht], hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of (by simp [Equiv.Bridge.toTy?, ht]) hl', rfl⟩, hlo⟩
  | .DTYPE_Struct false ds, h => by
      have hd : memTyD6L ds = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      obtain ⟨ts, hts, hl, hlo, hbv, hst⟩ := goodL6 ds hd
      have hl' := struct_lay ds ts hl
      have ht : Equiv.Bridge.toTy? (.DTYPE_Struct false ds) = some (.struct false ts) := by simp [Equiv.Bridge.toTy?, hts]
      refine ⟨.struct false ts, ht, hl', ?_, hbv, hst⟩
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true]
      exact ⟨⟨nodeOk_of ht hl', fieldsOk_of ds ts hts hl⟩, hlo⟩
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP .FP_half), h | .DTYPE_Base (.DTYPE_FP .FP_bfloat), h
  | .DTYPE_Base (.DTYPE_FP .FP_x86_fp80), h | .DTYPE_Base (.DTYPE_FP .FP_fp128), h
  | .DTYPE_Base (.DTYPE_FP .FP_ppc_fp128), h
  | .DTYPE_Base .DTYPE_Iptr, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_X86_mmx, h
  | .DTYPE_Base .DTYPE_Opaque, h | .DTYPE_Struct true _, h => by simp [memTyD6] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Iptr), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_X86_mmx), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Opaque), h
  | .DTYPE_Array true _ (.DTYPE_Struct _ _), h | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by
      simp [memTyD6] at h
/-- `good6` on every field. -/
theorem goodL6 : ∀ ds : List dtyp, memTyD6L ds = true →
    ∃ ts, Equiv.Bridge.toTyList? ds = some ts ∧ Equiv.Ops.LayoutMemTy.LayEqL ds ts ∧
      Equiv.Ops.layoutOkList? ds = true ∧ Equiv.Ops.ByteVecsList ts ∧ LLVM2Lean.IR.Ty.storableFields ts = true
  | [], _ => ⟨[], rfl, .nil, rfl, trivial, rfl⟩
  | d :: ds, h => by
      simp only [memTyD6L, Bool.and_eq_true] at h
      obtain ⟨t, ht, hl, hlo, hbv, hst⟩ := good6 d h.1
      obtain ⟨ts, hts, hls, hlos, hbvs, hsts⟩ := goodL6 ds h.2
      refine ⟨t :: ts, by simp [Equiv.Bridge.toTyList?, ht, hts], .cons hl hls,
        by simp [Equiv.Ops.layoutOkList?, hlo, hlos], ⟨hbv, hbvs⟩, by simp [LLVM2Lean.IR.Ty.storableFields, hst, hsts]⟩
end

/-- `good6` at the `TyRel` image. -/
theorem good6_of {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true) : Equiv.Ops.LayoutMemTy.Good dt t := by
  obtain ⟨t', h⟩ := good6 dt hd
  obtain rfl := ht.unique (Equiv.Bridge.toTy?_eq_some_iff.mp h.1)
  exact h


section TyL
open LLVM2Lean.IR

mutual
/-- `memTyD6`'s image on LLVM2Lean's side (`Corr.memTyL5` with `ptr`, which `TyRel.ptr` maps to
`.ptr 0`). -/
def memTyL6 : Ty → Bool
  | .int w => Equiv.Corr.byteWidthL w
  | .fp .float | .fp .double => true
  | .ptr _ => true
  | .vec n (.int w) => n != 0 && Equiv.Corr.byteWidthL w
  | .arr n t => n != 0 && memTyL6 t
  | .struct false ts => !ts.isEmpty && memTyL6L ts
  | _ => false
def memTyL6L : List Ty → Bool
  | [] => true
  | t :: ts => memTyL6 t && memTyL6L ts
end

mutual
theorem tyRel_memTyL6 : ∀ {dt t}, TyRel dt t → memTyD6 dt = true → memTyL6 t = true
  | _, _, .int _, hd => by simpa [memTyD6, memTyL6, Equiv.Corr.byteWidthL, Equiv.FragX.byteWidth] using hd
  | _, _, .fp v _ hv, hd => by
      cases v <;> simp [memTyD6] at hd <;> simp [Equiv.Bridge.fpTy?] at hv <;> subst hv <;> rfl
  | _, _, .vec _ _ _ h, hd => by
      cases h <;> simp_all [memTyD6, memTyL6, Equiv.Corr.byteWidthL, Equiv.FragX.byteWidth]
  | _, _, .arr _ _ _ h, hd => by
      simp only [memTyD6, memTyL6, Bool.and_eq_true] at hd ⊢; exact ⟨hd.1, tyRel_memTyL6 h hd.2⟩
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [memTyD6, memTyL6, Bool.and_eq_true] at hd ⊢
        refine ⟨?_, tyRelL_memTyL6L h hd.2⟩
        cases h with
        | nil => simp at hd
        | cons _ _ => rfl
      · simp [memTyD6] at hd
  | _, _, .ptr, _ => rfl
  | _, _, .byte _, hd | _, _, .void, hd => by
      simp [memTyD6] at hd
theorem tyRelL_memTyL6L : ∀ {dts ts}, Equiv.Bridge.TyRelList dts ts → memTyD6L dts = true → memTyL6L ts = true
  | _, _, .nil, _ => by simp [memTyL6L]
  | _, _, .cons h hs, hd => by
      simp only [memTyD6L, memTyL6L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_memTyL6 h hd.1, tyRelL_memTyL6L hs hd.2⟩
end

/-- **D-0044 at F6, LLVM2Lean's side**: an F6 memory type has a positive bit size
(`MemF5Helpers.memTyL5_bits_pos` with `ptr`, 64 bits). -/
theorem memTyL6_bits_pos : (t : Ty) → memTyL6 t = true → 0 < t.layout.bits
  | .int w, h => by
    simp only [memTyL6] at h
    exact Equiv.Corr.byteWidthL_pos h
  | .fp .float, _ | .fp .double, _ => by decide
  | .vec n (.int w), h => by
    simp only [memTyL6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Ty.layout]
    have : 0 < w := Equiv.Corr.byteWidthL_pos h.2
    exact Nat.mul_pos (Nat.pos_of_ne_zero h.1) this
  | .arr n t, h => by
    simp only [memTyL6, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have ht := memTyL6_bits_pos t h.2
    simp only [Ty.layout, LLVM2Lean.IR.Layout.allocSize, LLVM2Lean.IR.Layout.storeSize]
    have := LLVM2Lean.IR.le_alignTo ((t.layout.bits + 7) / 8) t.layout.align
    have : 0 < (t.layout.bits + 7) / 8 := by omega
    have := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.lt_of_lt_of_le this ‹_›)
    omega
  | .struct false (t :: ts), h => by
    simp only [memTyL6, memTyL6L, Bool.and_eq_true] at h
    have ht := memTyL6_bits_pos t h.2.1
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
  | .struct false [], h => by simp [memTyL6] at h
  | .ptr _, _ => by simp [Ty.layout]
  | .struct true _, h | .void, h | .byte _, h => by simp [memTyL6] at h
  | .fp .half, h | .fp .bfloat, h | .fp .x86_fp80, h | .fp .fp128, h => by simp [memTyL6] at h
  | .vec _ .void, h | .vec _ (.byte _), h | .vec _ (.fp _), h | .vec _ (.ptr _), h => by simp [memTyL6] at h
  | .vec _ (.vec _ _), h | .vec _ (.arr _ _), h | .vec _ (.struct _ _), h => by simp [memTyL6] at h


end TyL

/-! ## 2. All-zero `gep` terms at `memTyL6` (`GepF5`, section NF) -/

section NF
open LLVM2Lean.IR

/-- `memTyL_storeSize_pos` at F5. -/
theorem memTyL6_storeSize_pos {t : Ty} (h : memTyL6 t = true) : 0 < t.storeSize := by
  have := memTyL6_bits_pos t h
  simp only [Ty.storeSize, LLVM2Lean.IR.Layout.storeSize]; omega

theorem allocSize_pos_of_memTyL6 {t : Ty} (h : memTyL6 t = true) : 0 < t.allocSize := by
  have := memTyL6_storeSize_pos h
  have := LLVM2Lean.IR.le_alignTo t.layout.storeSize t.layout.align
  simp only [Ty.allocSize, Layout.allocSize, Ty.storeSize] at *; omega

theorem fieldOffsetsFrom_ge6 : ∀ (fs : List Ty) (off n o : Nat), memTyL6L fs = true →
    (Ty.fieldOffsetsFrom false fs off)[n]? = some o → off + n ≤ o
  | [], _, _, _, _, h => by simp [Ty.fieldOffsetsFrom] at h
  | t :: ts, off, n, o, hm, h => by
    simp only [memTyL6L, Bool.and_eq_true] at hm
    have hp := allocSize_pos_of_memTyL6 hm.1
    have ha := LLVM2Lean.IR.le_alignTo off (t.fieldAlign false)
    cases n with
    | zero => simp [Ty.fieldOffsetsFrom] at h; omega
    | succ n =>
      simp only [Ty.fieldOffsetsFrom, List.getElem?_cons_succ] at h
      have := fieldOffsetsFrom_ge6 ts _ n o hm.2 h
      omega

theorem memTyLL_get6 : ∀ (fs : List Ty) (n : Nat) (e : Ty), memTyL6L fs = true →
    fs[n]? = some e → memTyL6 e = true
  | [], _, _, _, h => by simp at h
  | t :: ts, n, e, hm, h => by
    simp only [memTyL6L, Bool.and_eq_true] at hm
    cases n with
    | zero => simp at h; subst h; exact hm.1
    | succ n => exact memTyLL_get6 ts n e hm.2 (by simpa using h)

theorem walkE_zero6 : ∀ (t : Ty) (is ts : List Int), memTyL6 t = true →
    Equiv.Ops.walkE t is = .ok ts → (∀ x ∈ ts, x = 0) → ∀ i ∈ is, i = 0
  | _, [], _, _, _, _ => by simp
  | t, i :: is, ts, hm, h, h0 => by
    match t, hm with
    | .arr n e, hm =>
      simp only [memTyL6, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE e is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := allocSize_pos_of_memTyL6 hm.2
        have hi : i * e.allocSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero6 e is ts' hm.2 hw (fun x hx => h0 x (by simp [hx])) j hj
    | .vec n (.int w), hm =>
      simp only [memTyL6, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE (.int w) is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := memTyL6_storeSize_pos (t := .int w) (by simpa [memTyL6] using hm.2)
        have hi : i * (Ty.int w).storeSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero6 (.int w) is ts' (by simpa [memTyL6] using hm.2) hw
            (fun x hx => h0 x (by simp [hx])) j hj
    | .struct false fs, hm =>
      simp only [memTyL6, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      rcases h1 : fs[i.toNat]? with _ | e <;> rcases h2 : (Ty.fieldOffsets false fs)[i.toNat]? with _ | o <;>
        simp only [h1, h2] at h
      · cases h
      · cases h
      · cases h
      by_cases hi0 : 0 ≤ i
      · simp only [hi0, ite_true] at h
        cases hw : Equiv.Ops.walkE e is with
        | error _ => rw [hw] at h; cases h
        | ok ts' =>
          rw [hw] at h; cases h
          have ho : (o : Int) = 0 := h0 _ (by simp)
          have hge := fieldOffsetsFrom_ge6 fs 0 i.toNat o hm.2 h2
          have : i = 0 := by omega
          intro j hj; simp at hj; rcases hj with rfl | hj
          · exact this
          · exact walkE_zero6 e is ts' (memTyLL_get6 fs _ e hm.2 h1) hw
              (fun x hx => h0 x (by simp [hx])) j hj
      · simp only [hi0, ite_false] at h; cases h
    | .int _, hm | .fp _, hm | .ptr _, hm => simp [Equiv.Ops.walkE] at h
    | .struct true _, hm | .void, hm | .byte _, hm =>
      simp [memTyL6] at hm
    | .vec _ .void, hm | .vec _ (.byte _), hm | .vec _ (.fp _), hm | .vec _ (.ptr _), hm
    | .vec _ (.vec _ _), hm | .vec _ (.arr _ _), hm | .vec _ (.struct _ _), hm =>
      simp [memTyL6] at hm

theorem termsE_zero6 {t : Ty} {is ts : List Int} (hm : memTyL6 t = true)
    (h : Equiv.Ops.termsE t is = .ok ts) (h0 : ∀ x ∈ ts, x = 0) : is.all (· == 0) = true := by
  rw [List.all_eq_true]; intro i hi; simp only [beq_iff_eq]
  cases is with
  | nil => simp at hi
  | cons i0 is =>
    simp only [Equiv.Ops.termsE] at h
    cases hw : Equiv.Ops.walkE t is with
    | error _ => rw [hw] at h; cases h
    | ok ts' =>
      rw [hw] at h; cases h
      have hp := allocSize_pos_of_memTyL6 hm
      have hi0 : i0 * t.allocSize = 0 := h0 _ (by simp)
      have : i0 = 0 := by
        rcases Int.mul_eq_zero.mp hi0 with h | h
        · exact h
        · omega
      simp at hi; rcases hi with rfl | hi
      · exact this
      · exact walkE_zero6 t is ts' hm hw (fun x hx => h0 x (by simp [hx])) i hi
end NF

/-! ## 3. The step bound at `memTyD6` (`GepF5`, section Bound) -/

section Bound
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp pad_to)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_index)
open Equiv.Ops
open Equiv.Corr (gepSizeD)
open Equiv.Corr.GepSizeF3

theorem memTyDL_get6 : ∀ (ds : List dtyp) (n : Nat) (e : dtyp), memTyD6L ds = true → ds[n]? = some e →
    memTyD6 e = true
  | [], _, _, _, he => by simp at he
  | d :: ds, 0, e, h, he => by simp only [memTyD6L, Bool.and_eq_true] at h; simp at he; exact he ▸ h.1
  | d :: ds, n + 1, e, h, he => by
    simp only [memTyD6L, Bool.and_eq_true] at h; exact memTyDL_get6 ds n e h.2 (by simpa using he)

theorem steps_h_bound6 : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    memTyD6 dt = true → (Store_size_dtyp dt).toNat < 2 ^ 63 →
    ∀ steps, gep_steps_h dt vs = .raise_ret (some steps) → StepsBound steps := by
  intro dt vs hp
  induction hp with
  | nil dt =>
    intro _ _ steps h; rw [steps_h_nil] at h; cases h; intro s hs; cases hs
  | poison dt vs hix _ =>
    intro _ _ steps h; rw [steps_h_poison dt vs hix] at h; cases h
  | arr vec n e sz i vs hix hpe ih =>
    intro hd hs steps h
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_h_arr vec n e sz i vs hix k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    have hk' : -2 ^ 63 ≤ k.toInt ∧ k.toInt < 2 ^ 63 := hkv ▸ idx64_range _
    refine bound_cons hk' ?_
    cases vec
    · simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
      apply ih hd.2 _ steps' h'
      rw [store_arr] at hs
      have := store_le_alloc e
      have : (alloc_size_dtyp e).toNat ≤ n.toNat * (alloc_size_dtyp e).toNat :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd.1)
      omega
    · -- a vector's element is an integer: no further step
      have hb : ∃ b, e = .DTYPE_Base b := by
        unfold memTyD6 at hd; split at hd <;> simp_all
      obtain ⟨b, rfl⟩ := hb
      cases hpe with
      | nil => rw [steps_h_nil] at h'; cases h'; intro s hs; cases hs
      | poison _ _ _ hsh => rcases hsh with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | struct p dts i e vs hdt _ _ ih =>
    intro hd hs steps h
    obtain ⟨off, hoff⟩ := Equiv.Ops.gep_struct_field_some p dts _ e hdt
    rw [steps_h_struct32 p dts i vs off e hoff, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    cases p
    · simp only [memTyD6, Bool.and_eq_true] at hd
      have hoff' := gep_struct_field_eq false dts _ e hdt
      rw [hoff] at hoff'; cases hoff'
      have h1 := field_end_le false dts _ e hdt
      have h2 := store_struct_ge dts
      have h3 := store_le_alloc e
      refine bound_cons ⟨?_, ?_⟩ (ih (memTyDL_get6 dts _ e hd.2 hdt) (by omega) steps' h')
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
    · simp [memTyD6] at hd

/-- **G6's step bound**: on a source type of F3 (`memTyD6`) whose store size is
below `2^63` (`gepSizeD`), every step of a `getelementptr` both sides walk (`GepOk`) has an index
in the signed 64-bit range. Array and vector steps carry the `i64`-truncated index (`gep_index`);
a struct step carries the field offset, which is at most the struct's store size. -/
theorem gep_steps_bound6 {dt : dtyp} {vs : List dvalue} {steps : List (Z × Z)}
    (hd : memTyD6 dt = true) (hs : gepSizeD dt = true) (hok : GepOk dt vs)
    (h : gep_steps dt vs = .raise_ret (some steps)) : StepsBound steps := by
  obtain ⟨v, vs', rfl, hv, hp⟩ := hok
  have hs' : (Store_size_dtyp dt).toNat < 2 ^ 63 := of_decide_eq_true hs
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  · obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    exact bound_cons (hkv ▸ idx64_range _) (steps_h_bound6 dt vs' hp hd hs' steps' h')
  · rw [steps_poison] at h; cases h



end Bound

/-! ## 4. The address operand at F6 -/

section Addr
variable [Who]

/-- **An allocation's pointer at F6** (`InstrF4Mem.LivePtrB` with `StackPtr6`): a stack pointer
(alive or dangling), a heap pointer or a global pointer. -/
def LivePtrB6 (μ : MemMap) (m : LLVM2Lean.IR.Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  StackPtr6 μ m p ∨ HeapPtr μ m p ∨ GlobalPtr μ m p

omit [Who] in
theorem LivePtrB6.meta {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr : Z} {aid : N}
    {b : LLVM2Lean.IR.BlockId} {base : Z} (h : LivePtrB6 μ m (addr, some [aid]))
    (hι : μ.ι.blockOf aid = some (b, base)) :
    ∃ k, m.meta? b = some k ∧ ∀ o, μ.pad b o = false := by
  rcases h with ⟨a0, aid0, b0, base0, k, heq, hι0, hk, -, -, hp⟩ |
      ⟨a0, aid0, b0, base0, k, -, heq, hι0, hk, -, hp⟩ | ⟨a0, aid0, b0, base0, k, heq, hι0, hk, -, -, -, hp⟩ <;>
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hι] at hι0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι0)
    exact ⟨k, hk, hp⟩

omit [Who] in
theorem LivePtrB6.shape {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtrB6 μ m p) :
    ∃ addr aid b base, p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) := by
  rcases h with ⟨a0, aid0, b0, base0, k, heq, hι0, -⟩ |
      ⟨a0, aid0, b0, base0, k, -, heq, hι0, -⟩ | ⟨a0, aid0, b0, base0, k, heq, hι0, -⟩ <;>
  exact ⟨_, _, _, _, heq, hι0⟩

omit [Who] in
theorem LivePtrB6.readdr {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr addr' : Z} {aid : N}
    (h : LivePtrB6 μ m (addr, some [aid])) : LivePtrB6 μ m (addr', some [aid]) := by
  rcases h with ⟨a0, aid0, b, base, k, heq, rest⟩ | ⟨a0, aid0, b, base, k, fam, heq, rest⟩ |
      ⟨a0, aid0, b, base, k, heq, rest⟩
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inl ⟨addr', aid, b, base, k, rfl, rest⟩
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr (.inl ⟨addr', aid, b, base, k, fam, rfl, rest⟩)
  · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact .inr (.inr ⟨addr', aid, b, base, k, rfl, rest⟩)

omit [Who] in
theorem LivePtrB6.live6 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtrB6 μ m p) : LivePtr6 μ m p :=
  h.elim .inl fun h => .inr (h.elim .inl fun h => .inr (.inl h))

/-- The three address cases at F6 (`InstrF4Mem.AddrCase4` with `LivePtrB6`). -/
def AddrCase6 (μ : MemMap) (m : LLVM2Lean.IR.Mem) (a : dvalue) (w : LLVM2Lean.IR.PPtr) : Prop :=
  (a = .DVALUE_Base .DVALUE_Poison ∧ w = .poison) ∨
  (∃ addr : Z, a = Equiv.Ops.vptr (addr, some []) ∧ w = .val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) ∨
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
    a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
    w = .val (Equiv.Ops.blockPtr b addr base) ∧ LivePtrB6 μ m (addr, some [aid])

/-- **The address operand of an F6 `gep`** (`AddrOpdF6.addr_opd6` under `LocalsLive6`; module
docstring): an F4 atom at `ptr` that is not `argv` evaluates to poison, to `null`, or to a stack
(alive or dangling), heap or global pointer. -/
theorem addr_opd6L {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hL : LocalsLive6 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase6 μ s.mem a w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = .ptr 0 := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
        simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' .ptr
    have hex : ex ≠ some x := fun h => hxa x h rfl
    have hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
        (.EXP_Ident (.ID_Local x)) = some dv := by
      simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
    have hev : EvalsTo ρ (.loc lvl) o s w := EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)
    cases hv with
    | ptr q w hq =>
      have hfin : LivePtrB6 μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
            (.EXP_Ident (.ID_Local x)) = some a ∧
          EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase6 μ s.mem a w' := by
        intro hlv
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hq with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          exact ⟨_, _, hav, hev, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩
      rcases hL.1 x _ hl hex q .base with hlive | hlive | hlive | hq0
      · exact hfin (.inl hlive)
      · exact hfin (.inr (.inl hlive))
      · exact hfin (.inr (.inr hlive))
      · obtain ⟨addr, pr⟩ := q
        simp only at hq0; subst hq0
        cases hq with
        | nullBlock => exact ⟨_, _, hav, hev, .inr (.inl ⟨addr, rfl, rfl⟩)⟩
        | noprovNil _ res sole =>
          exfalso
          have := hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))
          simp [Equiv.Whole.RelF3.valNoprov] at this
    | poison _ t hty =>
      cases hty
      exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl ⟨rfl, rfl⟩⟩
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | poison ht =>
      cases ht
      exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, poison_of_dtyp, dtyp_is_empty],
        EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl ⟨rfl, rfl⟩⟩
    | zero ht hz =>
      cases ht
      cases hz with
      | zero =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
      | null =>
        exact ⟨_, _, by
          simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
          rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
          simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | null =>
      exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
        .inr (.inl ⟨0, rfl, rfl⟩)⟩
    | func hf hn =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn)
      cases hg
    | decl hd hn hi =>
      obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi)
      cases hg
    | global hg hn =>
      rename_i g gl
      subst hn
      obtain ⟨pv, pl, hlk, hgl, hr, hGP⟩ := hG g gl hg
      have hlv : LivePtrB6 μ s.mem pv := .inr (.inr hGP)
      obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
      cases hr with
      | alloc _ _ b' base' hb' =>
        rw [hb] at hb'; cases hb'
        refine ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
          .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)⟩


omit [Who] in
/-- The pointer leaves of `gep`'s value are `LivePtr6` (`InstrF4Mem.gep_ptrIn4` at F6). -/
theorem gep_ptrIn6 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {fl : gep_flags} {dt : dtyp} {a : dvalue}
    {w : LLVM2Lean.IR.PPtr} {vs : List dvalue} {v : dvalue} (hc : AddrCase6 μ m a w)
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs = .raise_ret v) :
    ∀ p, PtrIn p v → LivePtr6 μ m p := by
  intro p hp
  rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -, -, hlive⟩
  · simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at h; cases h; cases hp
  · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact .inr (.inr (.inr rfl))
  · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact hlive.readdr.live6

omit [Who] in
/-- **A new local whose pointer leaves are `LivePtr6`** keeps `LocalsLive6`
(`LocalsLive4.LocalsLive4.add`). -/
theorem LocalsLive6.add {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val} (h : LocalsLive6 μ m ex l ρ)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LivePtr6 μ m p)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ m ex (Maps.add x v l) (ρ.push w) := by
  refine ⟨fun y u hy hey p hp => ?_, fun u hu => ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · exact hw

omit [Who] in
/-- `CodeLeaf6` of a step that adds one local whose leaves are an old local's or a global's
(`InstrF4Mem.CodeFrag4.add`'s third clause). -/
theorem CodeLeaf6.add {m : Module} {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {v : dvalue}
    (hv : ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
      (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
      (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
        m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
        μ.ι.blockOf aid = some (pl.blk, base))) :
    CodeLeaf6 m μ μ s s ex l (Maps.add x v l) := by
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    exact (hv hey addr aid hu).elim .inl (fun h => .inr (.inl h))
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

end Addr

/-! ## 5. `gepOk_of_wf6`, `gep_core6` and the step -/

section Block
variable [Who]


omit [Who] in
/-- **`gepOk_of_wf`** (formerly a named gap): LLVM2Lean's `shapeOk` (`Ty.gepPathOk` on the
constant field numbers) and the layouts agreeing (`LayoutAgree`) give Vellvm's `GepOk` on the index
values: the first index is an integer or poison (`GepIdxRel`), a struct index is an `i32` constant
below `2^31` naming a field (`fieldIdx_val`), an array or vector index is any integer or poison
(`gepPathOk_of_wf`). `hidx` (from `gep_idxs3`) gives the shape of a local index's value. -/
theorem gepOk_of_wf6 {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {idxs : List (dtyp × exp dtyp)} {is : List (Nat × LLVM2Lean.IR.Opd)} {vs : List dvalue}
    {js : List ((w : Nat) × LLVM2Lean.IR.PVal w)}
    (hlay : Equiv.Ops.LayoutAgree dt t) (_hd : memTyD6 dt = true)
    (hIs : Equiv.Corr.GepIdxsRel m sc idxs is)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js)
    (hpath : t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true) (hne : idxs ≠ []) :
    Equiv.Ops.GepOk dt vs := by
  cases hIs with
  | nil => exact absurd rfl hne
  | @cons sz e o es os _ hr =>
    simp only [List.mapM_cons, bind_pure_comp] at hvs
    cases hv1 : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e with
    | none => simp [hv1] at hvs
    | some v =>
    cases hv2 : es.mapM (fun (t, x) => atomVal3 l (some t) x) with
    | none => simp [hv1, hv2] at hvs
    | some vs' =>
    simp [hv1, hv2] at hvs; subst hvs
    cases hidx with
    | cons hv hj =>
    refine ⟨v, vs', rfl, ?_, gepPathOk_of_wf hlay.1 hlay.2 hr hv2 hj (by simpa using hpath)⟩
    cases hv with
    | int sz' i => exact .inl ⟨sz', i, rfl⟩
    | poison => exact .inr rfl

section GB5
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_offset)
open LLVM2Lean.IR (PPtr PVal Outcome)


/-- **The core of F4's `getelementptr`** (`gep_core3` with `AddrCase4`): on an address of `addr_opd4` and indices both sides
walk (`GepOk`), a `gep` `GepExcused` does not excuse gives related results (`ResultRel.Strict`),
and LLVM2Lean's pointer is never provenance-free. -/
theorem gep_core6 {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {σ : VState} {s : St} {fl : gep_flags} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {a : dvalue} {w : PPtr} {vs : List dvalue} {js : List ((w : Nat) × PVal w)} (o : Orc)
    (hM : MemF6 μ σ s.mem false Ad) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : memTyD6 dt = true)
    (hbnd : ∀ steps, Vellvm.Semantics.Operations.Gep.gep_steps dt vs = .raise_ret (some steps) →
      ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hc : AddrCase6 μ s.mem a w) (hne : ¬ GepExcused μ s.mem fl dt a vs) :
    Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs)
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s).map .ptr) ∧
    ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = .ok q →
      Equiv.Whole.RelF3.valNoprov (.ptr q) = false := by
  refine ⟨?_, fun q hq => ?_⟩
  rotate_left
  · 
    have hP : ProvOut (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) := by
      rcases hc with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, -, -, rfl, -⟩
      · exact provOut_gep_poison _ _ _
      · exact provOut_gep _ _ _ _
      · exact provOut_gep _ _ _ _
    have := hP.2 o s q hq
    cases q with
    | noprov a r so st => exact (this a r so st rfl).elim
    | _ => rfl
  rcases gep_setup hlay hidx hok with ⟨hsn, hbn⟩ |
    ⟨steps, bits, hsteps, hb, hts, hus, hS4, hS6, hZimp⟩
  · rw [gep_poisonL' o s _ t js hbn w]
    rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -⟩
    · simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  rcases hc with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · rw [gep_poisonL o s _ t js bits _ _ hb hts hus]
    simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.nullBlock addr) vs js hidx steps bits hsteps hb hts hus
        hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      by_cases hin : fl.gep_inbounds = true
      · have ha0 : addr.toInt = 0 := by
          refine Classical.byContradiction fun h0 => hne (.inr ⟨hin, hazV, addr, steps, rfl, h0, hsteps⟩)
        obtain rfl : addr = 0 := Equiv.Bridge.Num.Z_toInt_inj (by rw [ha0]; rfl)
        by_cases hnz : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt * sz.toInt ≠ 0
        · have h := Equiv.Ops.gep_inbounds_null_poison o s μ.ι (Equiv.Corr.gepTr fl) hin dt t hlay (some [])
            vs js hidx hok steps hsteps hnz
          have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
          rw [e] at h
          have e0 : (⟨0, BitVec.ofInt 64 (0 : Z).toInt, []⟩ : LLVM2Lean.IR.Ptr) = LLVM2Lean.IR.Ptr.null := rfl
          rw [e0, h.1, h.2]
          exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
        · refine absurd (termsE_zero6 (tyRel_memTyL6 (Equiv.Bridge.toTy?_sound hlay.1) hd) hts
            (fun x hx => ?_)) hz
          simp only [List.mem_map] at hx
          obtain ⟨⟨k, sz⟩, hs, rfl⟩ := hx
          exact Classical.byContradiction fun h => hnz ⟨k, sz, hs, h⟩
      · exact gep_null_noinb_strict o s μ.ι fl (Bool.eq_false_iff.mpr hin) (by simpa [hin] using hfl)
          dt t addr vs js hidx steps bits hsteps hb hts hus hS4 (hbnd steps hsteps) (Bool.eq_false_iff.mpr hz)
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.nullBlock addr) vs js hidx hok
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.alloc addr aid b base hι) vs js hidx steps bits hsteps
        hb hts hus hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · obtain ⟨k, hk, -⟩ := LivePtrB6.meta hlive hι
      have hbase := hM.vab.base aid b base k hι hk
      have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      have hin : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps = true := by
        cases hg : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps
        · exact (hne (.inl ⟨hfl, addr, aid, b, base, k, steps, rfl, hι, hk, hsteps, .inr hg⟩)).elim
        · rfl
      rw [hazV] at hin
      simp only [Equiv.Whole.RunHypF3.gepInObject, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hin
      obtain ⟨⟨⟨hoff1, hoff2⟩, hts'⟩, hus'⟩ := hin
      have hpart : ∀ j ≤ steps.length,
          0 ≤ addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ∧
          addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ≤ k.size := by
        intro j hj
        rw [Equiv.Ops.gep_offset_toInt, ← Equiv.Ops.tterm_take_sum]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [List.take_zero, List.sum_nil, Int.add_zero]; exact ⟨hoff1, hoff2⟩
        · have hm := partialSums_take (steps.map Equiv.Ops.tterm) j hj1 (by simpa using hj)
          have := hts' _ hm
          simpa using this
      have hnuwIdx : (Equiv.Corr.gepTr fl).nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1 := by
        intro hnuw s0 hs0
        refine Classical.byContradiction fun hcon0 => ?_
        have hcon : s0.1.toInt < 0 ∧ s0.2.toInt = 1 := by
          simp only [not_or, Int.not_le, ne_eq, Decidable.not_not] at hcon0; exact hcon0
        have hu := hus'.resolve_left (by simp only [Equiv.Corr.gepTr] at hnuw; simp [hnuw])
        have hnn : ∀ y ∈ steps.map (fun (x : Z × Z) => x.1.toInt % 2 ^ 64 * x.2.toInt), 0 ≤ y := by
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Int.mul_nonneg (Int.emod_nonneg _ (by decide)) (hS6 x hx)
        obtain ⟨p, hp, hle⟩ := mem_le_psum _ hnn (s0.1.toInt % 2 ^ 64 * s0.2.toInt)
          (List.mem_map.mpr ⟨s0, hs0, rfl⟩)
        have h1 := hu p hp
        have hk0 := (hS4 s0 hs0).1
        rw [hcon.2, Int.mul_one] at hle
        have : s0.1.toInt % 2 ^ 64 = s0.1.toInt + 2 ^ 64 := by omega
        omega
      have := Equiv.Ops.gep_flags_in_object_memRel o s μ σ hM.inv.rel (Equiv.Corr.gepTr fl) dt t hlay addr aid b base hι
        k hk hbase ⟨hoff1, hoff2⟩ vs js hidx hok steps hsteps hpart hnuwIdx
      have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
      rw [e] at this
      exact this
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.alloc addr aid b base hι) vs js hidx hok


end GB5

/-- **`getelementptr` at F6** (`GepF5.gep_sim5A4` at `memTyD6`, concluding `CodeSim6A` with the
counter unchanged): ok with the new local related, or UB on both sides. The caller refutes
`GepExcused` (`hnex`, from `¬ Bad6`) and gives the step's `Side` (`hpost`). -/
theorem gep_sim6A {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : memTyD6 dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
      idxs.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true ∧
      Equiv.Corr.gepSizeD dt = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem false Ad) (hfr : s.mem.frames ≠ [])
    (hnex : ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs → ¬ GepExcused μ s.mem fl dt av vs)
    (hpost : ∀ (v : dvalue) (q : LLVM2Lean.IR.PPtr),
      (∀ aid ∈ Equiv.Whole.RelF3.dvAids v, ∃ av,
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av ∧
          aid ∈ Equiv.Whole.RelF3.dvAids av) →
      Side μ (Maps.add x v l) (ρ.push (.ptr q)) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] false Ad := by
  have hne : idxs ≠ [] := by rintro rfl; simp at hF
  cases hI with
  | @gep _ _ _ _ t p is ht hO hIs => ?_
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hci : ∀ q ∈ is, LLVM2Lean.IR.Opd.check m Γ q.2 (.int q.1) = .ok () := fun q hq =>
    hwo _ (by simp only [LLVM2Lean.IR.Inst.opdTys, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩)
  have hsh' : t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    simpa [List.map_drop] using hsh.2.2
  have hgd := good6_of ht hF.1
  have hlay : Equiv.Ops.LayoutAgree dt t := ⟨hgd.1, hgd.2.2.1⟩
  obtain ⟨av, w, hav, hpw, hcase⟩ := addr_opd6L o hE hO hF.2.1 hL hxa hG hgo hc
  obtain ⟨vs, js, hvs, hjs, hidx⟩ := gep_idxs3 hE hIs hF.2.2.2.1 hci
  have hgok := gepOk_of_wf6 hlay hF.1 hIs hvs hidx hsh' hne
  have hex := hnex av vs hav hvs
  obtain ⟨hrel, hnp⟩ := gep_core6 o hM hlay hidx hgok hF.1
    (fun _ h => gep_steps_bound6 hF.1 hF.2.2.2.2 hgok h) hcase hex
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  have hL2 := fun call tm rest =>
    blockStep_gep4 cfg m call f fn lb tm ρ rest (Equiv.Corr.gepTr fl) t p is w js o s hpw hjs
  generalize hR : Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = R at hrel hnp hL2
  generalize hGe : Vellvm.Semantics.Operations.Gep.eval_gep fl dt av vs = G at hrel
  cases R with
  | error e' =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.error e' : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub msg why =>
      cases hE'
      refine .inr ⟨msg, why, s, ?_, ?_⟩
      · intro T O r _hU _hI va kv st h1 h2 h3
        rw [hV va kv]
        exact VRun4_gep_ub r x fl dt e idxs md va _ st av vs msg (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
    | oom msg =>
      cases hE'
      exact absurd hGe (eval_gep_ne_oom fl dt av vs hgok msg)
    | val => cases hE'
  | ok q =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.ok (Val.ptr q) : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub => cases hE'
    | oom => cases hE'
    | val v w' hval =>
      cases hE'
      have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx Equiv.Bridge.TyRel.ptr hval
      have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (tm : LLVM2Lean.IR.Term) (rest : List Inst),
          (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb tm ρ ([.gep (Equiv.Corr.gepTr fl) t p is 0] ++ rest))).run o s =
            (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb tm (ρ.push (.ptr q)) rest)).run o s := by
        intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
      refine .inl ⟨μ, Maps.add x v l, ρ.push (.ptr q), σ, s,
        ⟨MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstep, ?_⟩, ?_,
        hpost v q fun aid ha => ⟨av, hav, Equiv.Whole.RelF4.gep_aids hGe aid ha⟩⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
      · exact LocalsLive6.add hL (fun _ p hp => gep_ptrIn6 hcase hGe p hp) (hnp q rfl)
      · exact AllocaNew.refl _ _ _ _
      · exact AllocaFresh.single (fun _ _ h => by cases h)
      · exact Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3
          (CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
            (fun _ fr h b hb => ⟨fr, h, hb⟩)))
      · intro fs fr h; exact ⟨fr, h⟩
      · exact LFrameStep.refl hfr
      · intro T O r va kv st h1 h2 h3
        rw [hV va kv]
        have := VRun4_gep_ok r x fl dt e idxs md va (fun _ => kv ()) st av v vs (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
        rw [h2] at this
        subst h1
        exact this
      · -- the new local's leaves carry the base's allocation (`eval_gep_prov`)
        refine CodeLeaf6.add (fun _ addr' aid' hp => ?_)
        rcases hcase with ⟨rfl, -⟩ | ⟨a0, rfl, -⟩ | ⟨a0, aid0, b0, base0, rfl, -, -, -⟩
        · simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at hGe; cases hGe; cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
            exact addr_leaf4 hO hxa hG hgo hav
      · rfl


end Block

end Equiv.Sim.GepF6

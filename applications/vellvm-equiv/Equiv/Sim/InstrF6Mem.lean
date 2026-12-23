import Equiv.Sim.InstrF6Ptr
import Equiv.Sim.InstrF5Mem
import Equiv.Whole.WalkStepF6
import Equiv.Sim.InstrF6Store
import Equiv.Whole.WalkOkF6
import Equiv.Sim.InstrF6Load
import Equiv.Sim.InstrF6LoadAgg
import Equiv.Sim.AddrOpdF6
import Equiv.Corr.FactsF6
import Equiv.Corr.FactsF6Heads
import Equiv.Whole.RelF6Live
import Equiv.Whole.ExcusedF6Load
import Equiv.Whole.ExcusedF6Store
import Equiv.Whole.WalkLeafF5
import Equiv.Whole.RootsF4Walk
import Equiv.Whole.EntryConjF4
import Equiv.Whole.OpSimF6
import Equiv.Sim.InstrF6LoadPre
import Equiv.Sim.InstrF6LoadArgv
import Equiv.Sim.LoadPostF6
import Equiv.Sim.LoadPtrsPostF6
import Equiv.Whole.GepFactsF6

/-!
# F6's `load` and `store` (statement heads)

F6 admits `ptr` as a memory type (`FragmentX.memTyOk 6`), so a `load`/`store` may read or write
pointer bytes. This file states the F6 twins of `InstrF5Mem.load_core5` / `store_agree` and the two
class lemmas of `WalkStepF6` that use them. **Statement heads only**: the bodies are `sorry`.

* `memTyD6`: F5's memory types (`Corr.memTyD5`) and `ptr`, also inside arrays and structs.
* `PtrLeavesOne σ dt addr`: at each `ptr` leaf of `dt` (`F6.ptrOffs`), the eight Vellvm bytes,
  when all are readable, are one pointer's eight bytes in order (`F6.OnePtrBytes`). It is the
  per-position content of `¬ F6.BadPtrMix` (both arms: `BadFragPtrLoad`, and `BadIntPtrLoad` in
  `badPtrMix_iff`) at a reached `load`.
* `load_core6`: through an allocation's pointer, outside `BlockExcused`, with `PtrLeavesOne` and
  the fragment premises `hN`/`hlab`/`hfrag` (integer leaves over pointer bytes), the two loads agree
  strictly, or LLVM2Lean refuses (`Fixed.loadRefusal`) and the results are
  `MemResultRel`-related. The class proof must show that the refusal arm is unreachable under
  `¬ Bad6`; if it cannot, that is a statement finding, not an excuse.
* `store_core6`: `Ops.store_agree` at `memTyD6`, keeping `MemF6`. Its premises on the stored
  value: every pointer leaf is in `[0, 2^64)` (`hrange`, from `StoreInRange`) and has provenance
  (`hprov`, at `InF6` from `Mid6`'s `LocalsLiveF6` (L0): no `noprov` value is stored), so the
  lock's `PtrBytesOk` holds for the new bytes. `MemF6.addr` is kept for any block (`of_addr` through
  `CopyL.metaSame`), so the proof does not read `hna` (the address is outside `argv`, `ArgvSealedF6`)
  or `hs` (`t.sized`). Both stay in the statement as facts the caller has at a reached store.
* `loadStep6` (stated in `Equiv.Sim.LdStW6Load`, as the `wild := false` instance of
  `loadSim6Wild`), `storeStep6`: `WalkStepF6.LoadStep6` / `StoreStep6` from `CorrP`, `InF6` and
  `RunHypF6`, and `hC : CorrWith ws (lower p) m` for the class's `ws`
  (as `opStep6`, `walkStep6On_of_sim`), plus `walkStep6On_of_sim`'s `hMPS :
  MemPtrsCode6 p F` and `hSBR : StoreNoBVR6 p ws m F genv o`,
  passed through as in `OpStepF6.opStep6`. Each proof begins with `by_cases hB : Bad6`:
  `Bad6` gives `ExcusedV6` (`excusedV6_of_bad`); under `¬ Bad6`, it derives `¬ BadPtrMix`
  (→ `PtrLeavesOne`), `StoreInRange` (→ `hrange`), `¬ BadWild`, `¬ BadUnnamedObs`. The premises
  `MemF6`'s fields, `LocalsLive4`/`GlobalsLive4` (`RelF6Live.livePtr4_access_memF6`), the address
  operand (`AddrOpdF6.addr_opd6`), `NullBlk`/`NoLabelMapped` (`MemF6.glue`)
  and `NotArgvVal` (`ArgvSealedF6`) come from `Mid6`'s invariant.

Duplication: `memTyD6` restates `Corr.memTyD5` with a `ptr` case (as `memTyD5` restates `memTyD`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (MemMap VState TyRel ValRel)
open Equiv.Corr (CorrP)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkStepF6 (LoadStep6 StoreStep6)
open Equiv.Whole.F6 (RunHypF6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Sim.InstrF6Mem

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


/-! ## 2. The memory cores -/

/-- **The `ptr` leaves of a `load dt` at `addr` hold one pointer each** (the per-position content of
`¬ F6.BadPtrMix`, both arms): for each `ptr` leaf offset `o` of `dt`, the eight Vellvm bytes at
`addr + o`, when all are readable, are one pointer's eight bytes in order. -/
def PtrLeavesOne (σ : VState) (dt : dtyp) (addr : Z) : Prop :=
  ∀ o ∈ Equiv.Whole.F6.ptrOffs dt, ∀ bs,
    (List.range 8).mapM (fun j => (read_byte_raw_mem (Equiv.Ops.memV σ)
      (Z.ofInt (addr.toInt + o.toNat + j))).map Prod.fst) = some bs →
    Equiv.Whole.F6.OnePtrBytes bs

/-- A `ptr` load's eight readable Vellvm bytes under `PtrLeavesOne` are one pointer's
(`Ops.PtrRun`). -/
theorem ptrRun_of_one {σ : VState} {addr : Z}
    (hone : PtrLeavesOne σ (.DTYPE_Base .DTYPE_Pointer) addr)
    (hall : ∀ j : Nat, j < 8 → ∃ y, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j)) = some y) :
    ∃ pp, Equiv.Ops.PtrRun (Equiv.Ops.memV σ) addr pp := by
  have h0 : ((0 : N).toNat : Int) = 0 := rfl
  have key := hone 0 (by simp [Equiv.Whole.F6.ptrOffs])
  simp only [h0, Int.add_zero] at key
  obtain ⟨bs, hbs, -, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      obtain ⟨y, hy⟩ := hall x (List.mem_range.mp hx)
      exact ⟨y.1, by simp [hy]⟩)
  obtain ⟨pp, rfl⟩ := key bs hbs
  refine ⟨pp, fun j hj => ?_⟩
  obtain ⟨y, hy⟩ := hall j hj
  have := hbi j (by simpa using hj) (by simpa using hj)
  simp only [List.getElem_range, List.getElem_map, hy, Option.map_some, Option.some.injEq] at this
  exact ⟨y.2, by rw [hy, ← this]⟩

/-! ### The aggregate loads' inputs

At an F6 memory type: `PsnTy` (`psn6`), the decode's `DecOkR` (`decR6`, by `InstrF6LoadAgg`'s
`base_okR`/`arr_okR`/`vec_okR`/`struct_okR`), and each `ptr` leaf of the LLVM2Lean type at a
`ptrOffs` offset (`ptrLeaf6`), so that `PtrLeavesOne` gives `load_decR`'s `hptr` (`ptrs_of_one`). -/

section AggInputs
open Equiv.Bridge Equiv.Ops LLVM2Lean.IR
open Equiv.Sim.InstrF6LoadAgg (DecOkR DecOkRList base_okR arr_okR vec_okR struct_okR)

mutual
theorem psn6 : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → memTyD6 dt = true → PsnTy t
  | .DTYPE_Base (.DTYPE_I sz), t, ht, h => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have := Equiv.Ops.LayoutMemTy.bw_cases (by simpa only [memTyD6] using h)
    simp only [PsnTy]; omega
  | .DTYPE_Base .DTYPE_Pointer, t, ht, _ => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht; trivial
  | .DTYPE_Base (.DTYPE_FP f), t, ht, h => by
    cases f <;> simp [memTyD6] at h <;> simp [toTy?, fpTy?] at ht <;> subst ht <;> trivial
  | .DTYPE_Base (.DTYPE_B _), _, _, h | .DTYPE_Base .DTYPE_Void, _, _, h
  | .DTYPE_Base .DTYPE_Iptr, _, _, h | .DTYPE_Base .DTYPE_Label, _, _, h
  | .DTYPE_Base .DTYPE_Token, _, _, h | .DTYPE_Base .DTYPE_Metadata, _, _, h
  | .DTYPE_Base .DTYPE_X86_mmx, _, _, h | .DTYPE_Base .DTYPE_Opaque, _, _, h => by
    simp [memTyD6] at h
  | .DTYPE_Array true n e, t, ht, h => by
    cases e with
    | DTYPE_Base b =>
      cases b <;> simp [memTyD6] at h
      simp only [toTy?, Option.map_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨te, rfl, rfl⟩ := ht
      have := Equiv.Ops.LayoutMemTy.bw_cases h.2
      simp only [PsnTy, Ty.bits, Ty.layout]; omega
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false n e, t, ht, h => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨te, hte, rfl⟩ := ht
    exact psn6 e te hte (by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2)
  | .DTYPE_Struct p dts, t, ht, h => by
    cases p
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      exact psnL6 dts ts hts (by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2)
    · simp [memTyD6] at h
theorem psnL6 : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts → memTyD6L dts = true →
    PsnTyList ts
  | [], ts, hts, _ => by simp [toTyList?] at hts; subst hts; trivial
  | d :: ds, ts, hts, h => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [memTyD6L, Bool.and_eq_true] at h
    exact ⟨psn6 d t ht h.1, psnL6 ds ts' hts' h.2⟩
end


theorem layoutOk6 {dt : dtyp} (h : memTyD6 dt = true) : layoutOk? dt = true := by
  obtain ⟨_, _, _, hl, _⟩ := good6 dt h; exact hl

section
variable {ι : PtrMap} {m : Mem} (hA : AddrAgree ι m) (hnull : ∀ k, m.meta? 0 = some k → k.addr = 0)
include hA hnull

mutual
/-- **`DecOkR` at every F6 memory type.** -/
theorem decR6 : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → memTyD6 dt = true → DecOkR ι m dt t
  | .DTYPE_Base (.DTYPE_I sz), t, ht, h => base_okR hA hnull _ t ht (layoutOk6 h) (by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simpa only [memTyD6] using h)
      simp only [LoadLeaves]; omega)
  | .DTYPE_Base .DTYPE_Pointer, t, ht, h => base_okR hA hnull _ t ht (layoutOk6 h) trivial
  | .DTYPE_Base (.DTYPE_FP f), t, ht, h => by
    refine base_okR hA hnull _ t ht (layoutOk6 h) ?_
    cases f <;> simp [memTyD6] at h <;> trivial
  | .DTYPE_Base (.DTYPE_B _), _, _, h | .DTYPE_Base .DTYPE_Void, _, _, h
  | .DTYPE_Base .DTYPE_Iptr, _, _, h | .DTYPE_Base .DTYPE_Label, _, _, h
  | .DTYPE_Base .DTYPE_Token, _, _, h | .DTYPE_Base .DTYPE_Metadata, _, _, h
  | .DTYPE_Base .DTYPE_X86_mmx, _, _, h | .DTYPE_Base .DTYPE_Opaque, _, _, h => by
    simp [memTyD6] at h
  | .DTYPE_Array true n e, t, ht, h => by
    cases e with
    | DTYPE_Base b =>
      cases b <;> simp only [memTyD6, Bool.false_eq_true] at h
      rename_i sz
      simp only [toTy?, Option.map_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨te, rfl, rfl⟩ := ht
      simp only [Bool.and_eq_true] at h
      have := Equiv.Ops.LayoutMemTy.bw_cases h.2
      exact vec_okR n sz (by omega) (layoutOk6 (by simp only [memTyD6, Bool.and_eq_true]; exact h))
        (by omega) (decR6 _ _ rfl (by simpa only [memTyD6] using h.2))
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false n e, t, ht, h => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨te, hte, rfl⟩ := ht
    have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
    exact arr_okR n e te hte (layoutOk6 h) (psn6 e te hte he) (decR6 e te hte he)
  | .DTYPE_Struct p dts, t, ht, h => by
    cases p
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      have hs : memTyD6L dts = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      exact struct_okR false dts ts hts (layoutOk6 h) (psnL6 dts ts hts hs) (decRL6 dts ts hts hs)
    · simp [memTyD6] at h
theorem decRL6 : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts → memTyD6L dts = true →
    DecOkRList ι m dts ts
  | [], ts, hts, _ => by simp [toTyList?] at hts; subst hts; trivial
  | d :: ds, ts, hts, h => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [memTyD6L, Bool.and_eq_true] at h
    exact ⟨decR6 d t ht h.1, decRL6 ds ts' hts' h.2⟩
end
end


theorem N_mul' (a b : N) : (a * b : N).toNat = a.toNat * b.toNat := Equiv.Bridge.Num.N_mul_toNat a b

mutual
/-- **Each `ptr` leaf of `t` at `c` is a `ptrOffs` offset**, shifted by `c`. -/
theorem ptrLeaf6 : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → memTyD6 dt = true → ∀ c,
    ∀ ol ∈ Ty.leaves t c, ∀ as, ol.2 = .ptr as →
      as = 0 ∧ ∃ o ∈ Equiv.Whole.F6.ptrOffs dt, o.toNat + c = ol.1
  | .DTYPE_Base .DTYPE_Pointer, t, ht, _, c, ol, hm, _, hp => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    simp only [Ty.leaves, List.mem_singleton] at hm; subst hm
    cases hp
    exact ⟨rfl, 0, by simp [Equiv.Whole.F6.ptrOffs], by simp⟩
  | .DTYPE_Base (.DTYPE_I sz), t, ht, _, c, ol, hm, _, hp => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    simp only [Ty.leaves, List.mem_singleton] at hm; subst hm; cases hp
  | .DTYPE_Base (.DTYPE_FP f), t, ht, h, c, ol, hm, _, hp => by
    cases f <;> simp [memTyD6] at h <;> simp [toTy?, fpTy?] at ht <;> subst ht <;>
      simp only [Ty.leaves, List.mem_singleton] at hm <;> subst hm <;> cases hp
  | .DTYPE_Base (.DTYPE_B _), _, _, h, _, _, _, _, _ | .DTYPE_Base .DTYPE_Void, _, _, h, _, _, _, _, _
  | .DTYPE_Base .DTYPE_Iptr, _, _, h, _, _, _, _, _ | .DTYPE_Base .DTYPE_Label, _, _, h, _, _, _, _, _
  | .DTYPE_Base .DTYPE_Token, _, _, h, _, _, _, _, _ | .DTYPE_Base .DTYPE_Metadata, _, _, h, _, _, _, _, _
  | .DTYPE_Base .DTYPE_X86_mmx, _, _, h, _, _, _, _, _ | .DTYPE_Base .DTYPE_Opaque, _, _, h, _, _, _, _, _ => by
    simp [memTyD6] at h
  | .DTYPE_Array true n e, t, ht, h, c, ol, hm, _, hp => by
    cases e with
    | DTYPE_Base b =>
      cases b <;> simp only [memTyD6, Bool.false_eq_true] at h
      simp only [toTy?, Option.map_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨te, rfl, rfl⟩ := ht
      simp only [Ty.leaves] at hm
      split at hm
      · simp only [List.mem_map] at hm
        obtain ⟨_, _, rfl⟩ := hm; cases hp
      · simp only [List.mem_singleton] at hm; subst hm; cases hp
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false n e, t, ht, h, c, ol, hm, as, hp => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨te, hte, rfl⟩ := ht
    have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
    have hsz := nodeOk_sizes e te hte (layoutOk_node e (layoutOk6 he))
    simp only [Ty.leaves, List.mem_flatMap, List.mem_range] at hm
    obtain ⟨i, hi, hm⟩ := hm
    obtain ⟨has, o, ho, hoe⟩ := ptrLeaf6 e te hte he _ ol hm as hp
    refine ⟨has, o + N.ofNat i * Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp e, ?_, ?_⟩
    · simp only [Equiv.Whole.F6.ptrOffs, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
        List.mem_range, List.mem_map]
      exact ⟨i, hi, o, ho, rfl⟩
    · rw [N_add', N_mul', Equiv.Bridge.Num.N_toNat_ofNat, hsz.1]; omega
  | .DTYPE_Struct p dts, t, ht, h, c, ol, hm, as, hp => by
    cases p
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      have hs : memTyD6L dts = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      have hl := layoutOk6 h
      simp only [layoutOk?, Bool.and_eq_true] at hl
      simp only [Ty.leaves] at hm
      exact ptrLeafL6 false dts ts hts hs c 0 (fieldOffsets_vOffs false dts ts hts hl.1.2) ol hm as hp
    · simp [memTyD6] at h
theorem ptrLeafL6 (p : Bool) : ∀ (dts : List dtyp) (ts : List Ty), toTyList? dts = some ts →
    memTyD6L dts = true → ∀ c (off : N),
    Ty.fieldOffsetsFrom p ts off.toNat = (vOffs p dts off).map N.toNat →
    ∀ ol ∈ Ty.leavesFields p ts c off.toNat, ∀ as, ol.2 = .ptr as →
      as = 0 ∧ ∃ o ∈ Equiv.Whole.F6.ptrOffsL p dts off, o.toNat + c = ol.1
  | [], ts, hts, _, _, _, _, ol, hm, _, _ => by
    simp [toTyList?] at hts; subst hts; simp [Ty.leavesFields] at hm
  | d :: ds, ts, hts, h, c, off, hoff, ol, hm, as, hp => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [memTyD6L, Bool.and_eq_true] at h
    have hsz := nodeOk_sizes d t ht (layoutOk_node d (layoutOk6 h.1))
    simp only [Ty.fieldOffsetsFrom, vOffs, List.map_cons, List.cons.injEq] at hoff
    obtain ⟨h1, h2⟩ := hoff
    simp only [Ty.leavesFields, List.mem_append] at hm
    have hN2 : (vAlign p d off + Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp d).toNat =
        alignTo off.toNat (Ty.fieldAlign p t) + t.allocSize := by rw [N_add', ← h1, hsz.1]
    rcases hm with hm | hm
    · obtain ⟨has, o, ho, hoe⟩ := ptrLeaf6 d t ht h.1 _ ol hm as hp
      refine ⟨has, o + vAlign p d off, ?_, ?_⟩
      · simp only [Equiv.Whole.F6.ptrOffsL, List.mem_append, List.mem_map]
        exact .inl ⟨o, ho, rfl⟩
      · rw [N_add', ← h1]; omega
    · rw [← hN2] at hm
      rw [← hN2] at h2
      obtain ⟨has, o, ho, hoe⟩ := ptrLeafL6 p ds ts' hts' h.2 c _ h2 ol hm as hp
      refine ⟨has, o, ?_, hoe⟩
      simp only [Equiv.Whole.F6.ptrOffsL, List.mem_append]
      exact .inr ho
end


/-- **`PtrLeavesOne` at an aggregate**: each `ptr` leaf of `t` (offset `ol.1`) holds one pointer's
eight bytes in order, in any fully readable byte list of the load (`ptrLeaf6` gives the leaf's
`ptrOffs` offset). The `hptr` input of `InstrF6LoadAgg.load_decR`. -/
theorem ptrs_of_one {σ : VState} {dt : dtyp} {t : LLVM2Lean.IR.Ty} {addr : Z} {aid : N}
    (ht : toTy? dt = some t) (hd : memTyD6 dt = true) (hone : PtrLeavesOne σ dt addr) :
    ∀ ol ∈ LLVM2Lean.IR.Ty.leaves t 0, ol.2 = .ptr 0 →
      ∀ vbs : List Vellvm.Semantics.MemoryBytes.memory_byte, vbs.length = t.storeSize →
      (∀ i (h : i < vbs.length), Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + i)) =
        some (vbs[i], some aid)) →
      ∃ p, ∀ k < 8, vbs[ol.1 + k]? = some (.BYTE_Pointer p (N.ofNat k)) := by
  intro ol hm hp vbs hlen hrd
  obtain ⟨-, o, ho, hoe⟩ := ptrLeaf6 dt t ht hd 0 ol hm 0 hp
  have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
  rw [hp] at hb
  have h8 : (LLVM2Lean.IR.Ty.ptr 0).storeSize = 8 := rfl
  rw [h8] at hb
  have hidx : ∀ j : Nat, j < 8 → (addr.toInt + (o.toNat : Int) + (j : Int)) =
      addr.toInt + ((ol.1 + j : Nat) : Int) := by intro j _; push_cast; omega
  obtain ⟨bs, hbs, hbl, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (Vellvm.Semantics.Implementations.Memory.read_byte_raw_mem (Equiv.Ops.memV σ)
      (Z.ofInt (addr.toInt + o.toNat + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      have hx' := List.mem_range.mp hx
      refine ⟨vbs[ol.1 + x]'(by omega), ?_⟩
      simp only [hidx x hx', hrd (ol.1 + x) (by omega), Option.map_some])
  obtain ⟨pp, rfl⟩ := hone o ho bs hbs
  refine ⟨pp, fun j hj => ?_⟩
  have := hbi j (by simpa using hj) (by simpa using hj)
  simp only [List.getElem_range, List.getElem_map, hidx j hj, hrd (ol.1 + j) (by omega),
    Option.map_some, Option.some.injEq] at this
  rw [List.getElem?_eq_getElem (by omega), this]

/-! ### No `Fixed.loadRefusal` at a `ptr` or aggregate load (loadSim6 `pre` (d))

From `MemRel`, `PtrBytesFrag` (LockF6's third conjunct) and `PtrLeavesOne`: each `ptr` leaf's
eight LLVM2Lean bytes are fragments (`PtrBytesFrag`) of one pointer (`ptrbyte_cases`,
`ptrRel_val_func`), so `q.frags 0`; every other leaf reads related bytes (no `unspec`) whose fragments
resolve (`NullBlk`, no label block, not `unnamed_addr`). Stated where the window fits the block and
the allocation, the block alive (the case after LLVM2Lean's read check succeeds). -/

/-- A Vellvm pointer byte of a mapped allocation, inside its alive block, faces one of its fragments
(`PtrBytesFrag` gives a fragment, `MemRel.bytesV'` relates it). -/
theorem ptr_cell_frag {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m) {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} {n : Nat}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false) (hnk : n < k.size)
    {pp : VPtr} {j : N}
    (hr : read_byte_raw_mem (memV σ) (Z.ofInt (base.toInt + n)) = some (.BYTE_Pointer pp j, some aid)) :
    ∃ q, ∃ hj : j.toNat < 8, PtrRel μ.ι pp (.val q) ∧ m.byteAt b n = .frag q ⟨j.toNat, hj⟩ 0 := by
  have hoffn : ((Z.ofInt (base.toInt + n)).toInt - base.toInt).toNat = n := by
    rw [Z.toInt_ofInt]; omega
  obtain ⟨q0, j0, as0, hf⟩ := hPF _ _ _ _ _ _ _ hr hι hk hal
  rw [hoffn] at hf
  obtain ⟨aid', b', base', k', haid, hb', hk', -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hr (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  have hcell := hcell hal
  simp only [hoffn, hnk, ↓reduceIte] at hcell
  rcases hcell with h | ⟨hp, -⟩
  · rcases ptrbyte_cases h with ⟨q, hj, hq, he⟩ | ⟨v, he⟩
    · exact ⟨q, hj, hq, he⟩
    · rw [hf] at he; cases he
  · rw [hpad] at hp; cases hp

/-- A byte inside an alive mapped block and its allocation is `ByteRel`-related (no padding). -/
theorem cell_byteRel {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    {aid : N} {b : BlockId} {base : Z} {k : BlockMeta} {n : Nat}
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false) (hnk : n < k.size) (hnv : n < μ.size aid) :
    ∃ mb, ByteRel μ.ι mb (m.byteAt b n) := by
  obtain ⟨mb, hmb⟩ := hmem.bytesL aid b base k n hι hk hal hnv
  obtain ⟨aid', b', base', k', haid, hb', hk', -, -, hcell, -, -⟩ :=
    hmem.bytesV' _ _ _ hmb (VOnly.not_mapped hι)
  cases haid
  rw [hι] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  have hoffn : ((Z.ofInt (base.toInt + n)).toInt - base.toInt).toNat = n := by
    rw [Z.toInt_ofInt]; omega
  have hcell := hcell hal
  simp only [hoffn, hnk, ↓reduceIte] at hcell
  rcases hcell with h | ⟨hp, -⟩
  · exact ⟨mb, h⟩
  · rw [hpad] at hp; cases hp

/-- A non-`ptr` leaf over bytes with no `unspec` and no fragment resolving to poison needs no
refusal (`Bytes.leafUnspec`, `Fixed.leafHidesAddr`). -/
theorem leaf_ok_nonptr {fx : BlockId → Option Fixed} {lt : Ty} {lb : List Byte}
    (hnp : ∀ as, lt ≠ .ptr as) (hu : ∀ x ∈ lb, x.isUnspec = false)
    (hl : ∀ x ∈ lb, ∀ q i as, x = .frag q i as → Fixed.resolveByte fx x ≠ Byte.poison) :
    Bytes.leafUnspec lt lb = false ∧ Fixed.leafHidesAddr fx lt lb = false := by
  have hU : lb.any Byte.isUnspec = false := by
    rw [List.any_eq_false]; intro x hx; simp [hu x hx]
  have hL : lb.any (fun b => match b with
      | .frag .. => Fixed.resolveByte fx b == Byte.poison
      | .bits .. | .unspec => false) = false := by
    rw [List.any_eq_false]; intro x hx
    cases x with
    | frag q i as => simpa using hl _ hx q i as rfl
    | bits => simp
    | unspec => simp
  refine ⟨by unfold Bytes.leafUnspec; simp [hU], ?_⟩
  unfold Fixed.leafHidesAddr
  dsimp only
  split
  · exact hL
  · exact hL
  · split
    · rfl
    · split
      · exact Bool.and_eq_false_iff.mpr (.inl hL)
      · exact hL
      · exact absurd rfl (hnp _)
      · rfl

/-- **A `ptr` leaf of a load reads one pointer's eight fragments** (the core of `refusal_none_ptr6`,
also used by `InstrF6LoadNoprov.load_valNoprov6`): at an F6 memory type, with `PtrLeavesOne` and
`PtrBytesFrag`, inside an alive mapped block and its allocation, each `ptr` leaf of `t` is at
address space 0 and its eight LLVM2Lean bytes are `q.frags 0` for one `q` (`ptr_cell_frag`,
`ptrRel_val_func`). -/
theorem ptr_leaf_run6 {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m) {dt : dtyp} {t : Ty} (hty : toTy? dt = some t) (hd : memTyD6 dt = true)
    {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false) {off : Nat} (hoffi : (off : Int) = addr.toInt - base.toInt)
    (hfitL : off + t.storeSize ≤ k.size) (hfitV : off + t.storeSize ≤ μ.size aid)
    {ol : Nat × Ty} (hm : ol ∈ Ty.leaves t 0) {as : AddrSpace} (has : ol.2 = .ptr as) :
    as = 0 ∧ ∃ q : Ptr, ((m.readBytes b off t.storeSize).drop ol.1).take 8 = q.frags 0 := by
  have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
  obtain ⟨rfl, o, ho, hoe⟩ := ptrLeaf6 dt t hty hd 0 ol hm as has
  rw [has] at hb
  have h8 : (Ty.ptr 0).storeSize = 8 := rfl
  rw [h8] at hb
  -- Vellvm's eight bytes under the leaf: readable (`bytesL`), so one pointer's (`PtrLeavesOne`)
  have haddr : ∀ j : Nat, Z.ofInt (addr.toInt + (o.toNat : Int) + (j : Int)) =
      Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int)) := by
    intro j; congr 1; push_cast; omega
  have hrd : ∀ j : Nat, j < 8 → ∃ mb, read_byte_raw_mem (memV σ)
      (Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int))) = some (mb, some aid) :=
    fun j hj => hmem.bytesL aid b base k _ hι hk hal (by omega)
  obtain ⟨bs, hbs, -, hbi⟩ := Equiv.Sim.InstrF6Load.mapM_some_of
    (fun j : Nat => (read_byte_raw_mem (memV σ) (Z.ofInt (addr.toInt + o.toNat + j))).map Prod.fst)
    (List.range 8) (by
      intro x hx
      obtain ⟨mb, hmb⟩ := hrd x (List.mem_range.mp hx)
      exact ⟨mb, by simp only [haddr x, hmb, Option.map_some]⟩)
  obtain ⟨pp, rfl⟩ := hone o ho bs hbs
  have hrdp : ∀ j : Nat, j < 8 → read_byte_raw_mem (memV σ)
      (Z.ofInt (base.toInt + ((off + ol.1 + j : Nat) : Int))) =
        some (.BYTE_Pointer pp (N.ofNat j), some aid) := by
    intro j hj
    obtain ⟨mb, hmb⟩ := hrd j hj
    have := hbi j (by simpa using hj) (by simpa using hj)
    simp only [List.getElem_range, List.getElem_map, haddr j, hmb, Option.map_some,
      Option.some.injEq] at this
    rw [hmb, this]
  have hcell : ∀ j : Nat, j < 8 → ∃ q, PtrRel μ.ι pp (.val q) ∧
      ∃ hj : j < 8, m.byteAt b (off + ol.1 + j) = .frag q ⟨j, hj⟩ 0 := by
    intro j hj
    obtain ⟨q, hj', hq, he⟩ := ptr_cell_frag hmem hPF hι hk hal hpad (by omega) (hrdp j hj)
    refine ⟨q, hq, hj, ?_⟩
    rw [he]
    have e : (N.ofNat j).toNat = j := Equiv.Bridge.Num.N_toNat_ofNat j
    simp only [Byte.frag.injEq, Fin.mk.injEq, e, and_self]
  obtain ⟨q, hq, -⟩ := hcell 0 (by omega)
  have hrun : ((m.readBytes b off t.storeSize).drop ol.1).take 8 = q.frags 0 := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 8
    · rw [List.getElem?_take_of_lt hj, List.getElem?_drop,
        Equiv.Ops.readBytes_getElem _ _ _ _ _ (by omega), Equiv.Ops.frags_getElem q j hj]
      obtain ⟨q', hq', _, he⟩ := hcell j hj
      rw [ptrRel_val_func hq' hq] at he
      rw [← he, Nat.add_assoc]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  exact ⟨rfl, q, hrun⟩

/-- **No refusal at a `ptr` or aggregate load** (loadSim6 `pre` (d)). Each `ptr` leaf reads
`q.frags 0` (`PtrLeavesOne`, `PtrBytesFrag`, `ptr_cell_frag`, `ptrRel_val_func`); each other leaf
reads related bytes whose fragments resolve (`hun`, `NullBlk`, `hlab`, as `refusal_none_window`). -/
theorem refusal_none_ptr6 {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m) (hN : NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    {dt : dtyp} {t : Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true)
    {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfitL : (blockPtr b addr base).off.toNat + t.storeSize ≤ k.size)
    (hfitV : (blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid)
    (hun : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((blockPtr b addr base).off.toNat + i) = .frag q j as → m.unnamedAt q.blk = false) :
    Fixed.loadRefusal m.fixedOf t (m.readBytes b (blockPtr b addr base).off.toNat t.storeSize) = none := by
  have hty : toTy? dt = some t := (good6_of ht hd).1
  rw [blockPtr_off_toNat b addr base hoff.1 hoff.2] at hfitL hfitV hun ⊢
  generalize hoffd : (addr.toInt - base.toInt).toNat = off at hfitL hfitV hun ⊢
  have hoffi : (off : Int) = addr.toInt - base.toInt := by rw [← hoffd]; omega
  apply Equiv.Sim.InstrF6LoadAgg.loadRefusal_of_leaves' (Mem.length_readBytes ..)
  intro ol hm
  have hb := Equiv.Sim.InstrF6LoadAgg.leaves_bound t ol hm
  have hwin : ∀ x ∈ ((m.readBytes b off t.storeSize).drop ol.1).take ol.2.storeSize,
      ∃ i < t.storeSize, x = m.byteAt b (off + i) := fun x hx =>
    Equiv.Sim.InstrF6Load.mem_readBytes (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  by_cases hp : ∃ as, ol.2 = .ptr as
  · obtain ⟨as, has⟩ := hp
    obtain ⟨rfl, q, hrun⟩ := ptr_leaf_run6 hmem hPF hty hd hone hι hk hal hpad hoffi hfitL hfitV hm has
    rw [has, show (Ty.ptr 0).storeSize = 8 from rfl]
    rw [hrun]
    have := Equiv.Sim.InstrF6LoadAgg.leaf_ok_frags m.fixedOf q
    simpa [show (Ty.ptr 0).storeSize = 8 from rfl, List.take_of_length_le] using this
  · have hnp : ∀ as, ol.2 ≠ .ptr as := fun as h => hp ⟨as, h⟩
    -- not a `ptr` load: its only leaf is `ptr 0`
    have hdp : dt ≠ .DTYPE_Base .DTYPE_Pointer := by
      rintro rfl
      simp only [toTy?, Option.some.injEq] at hty; subst hty
      simp only [Ty.leaves, List.mem_singleton] at hm; subst hm
      exact hnp 0 rfl
    have hrel : ∀ i < t.storeSize, ∃ mb, ByteRel μ.ι mb (m.byteAt b (off + i)) :=
      fun i hi => cell_byteRel hmem hι hk hal hpad (by omega) (by omega)
    refine leaf_ok_nonptr hnp (fun x hx => ?_) (fun x hx q j as hxe => ?_)
    · obtain ⟨i, hi, rfl⟩ := hwin x hx
      obtain ⟨mb, hr⟩ := hrel i hi
      exact Equiv.Sim.InstrF6Load.byteRel_not_unspec hr
    · obtain ⟨i, hi, rfl⟩ := hwin x hx
      obtain ⟨mb, hr⟩ := hrel i hi
      have hu := hun hdp i hi q j as hxe
      rw [hxe] at hr
      obtain ⟨rfl, htg, hmap⟩ := Equiv.Sim.InstrF6Load.byteRel_frag_tags hr
      obtain ⟨k', hk', hlb⟩ : ∃ k', m.meta? q.blk = some k' ∧ m.labelAt q.blk = false := by
        rcases hmap with ⟨aid', base', hb'⟩ | h0
        · obtain ⟨k', hk'⟩ := hmem.mapped _ _ _ hb'
          exact ⟨k', hk', hlab _ _ _ hb'⟩
        · obtain ⟨k0, hk0, -, -, hl0⟩ := hN
          rw [h0]; exact ⟨k0, hk0, by simp [Mem.labelAt, hk0, hl0]⟩
      rw [hxe]
      show m.resolveByte (.frag q j 0) ≠ Byte.poison
      rw [Mem.resolveByte_frag]
      have hif : Ptr.inrFree q = true := by simp [Ptr.inrFree, htg]
      simp only [hu, hlb, hif, Mem.addrOf, hk']
      simp [Byte.poison]

end AggInputs

end Equiv.Sim.InstrF6Mem

/-! ## A loaded `ptr` or aggregate value has no `noprov` leaf

`loadSim6`'s `post` item (f), `hNP`: LLVM2Lean's loaded value has no pointer leaf without
provenance (`RelF3.valNoprov w = false`). Scalar loads have it (`InstrF6Mem.scalar_val_facts`).

* `dec_np` / `fields_np`: at an F6 memory type, decoding bytes through `resolveMask` over
  `Ty.intMask` gives no `noprov` leaf when every `ptr` leaf's eight bytes are one pointer's
  fragments. Integer and floating-point leaves decode to `.int`, and a `ptr` leaf whose first
  byte is a fragment decodes to `.val` or `.poison`, never `.noprov`.
* `load_valNoprov6`: the load-level statement. It uses `InstrF6Mem.ptr_leaf_run6`, the `ptr`
  branch of `refusal_none_ptr6` factored out: `PtrLeavesOne` and `PtrBytesFrag` put one
  pointer's eight fragments under each `ptr` leaf.
-/

namespace Equiv.Sim.InstrF6LoadNoprov
open LLVM2Lean.IR
open Equiv.Bridge Equiv.Ops
open Equiv.Sim.InstrF6Mem (memTyD6 memTyD6L PtrLeavesOne ptr_leaf_run6 good6_of layoutOk6)
open Equiv.Sim.InstrF6LoadAgg (rm_take rm_drop seg_flat win_win leaves_shift leaves_bound imf_head)
open Equiv.Whole.RelF3 (valNoprov)

theorem valNoprovL_all : ∀ (ls : List Val), (∀ v ∈ ls, valNoprov v = false) →
    valNoprov.valNoprovL ls = false
  | [], _ => rfl
  | v :: vs, h => by
    simp only [valNoprov.valNoprovL, Bool.or_eq_false_iff]
    exact ⟨h v (by simp), valNoprovL_all vs fun x hx => h x (by simp [hx])⟩

/-- Each chunk is a window of the list. -/
theorem mem_chunks (k : Nat) : ∀ (n : Nat) (bs : List Byte) (c : List Byte),
    c ∈ Bytes.chunks k n bs → ∃ j < n, c = (bs.drop (j * k)).take k
  | 0, _, _, h => by simp [Bytes.chunks] at h
  | n + 1, bs, c, h => by
    simp only [Bytes.chunks, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := mem_chunks k n (bs.drop k) c h
      refine ⟨j + 1, by omega, ?_⟩
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm (j * k) k]

/-- A `ptr` leaf whose bytes start with one pointer's fragments decodes to `.val` or `.poison`. -/
theorem pdec_np {bs : List Byte} {q : Ptr} {as : AddrSpace} (h : bs.take 8 = q.frags as)
    (as' : AddrSpace) : valNoprov (.ptr (PPtr.decode bs as')) = false := by
  cases bs with
  | nil => simp [Ptr.frags_eq] at h
  | cons b bs =>
    rw [Ptr.frags_eq] at h
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    unfold PPtr.decode
    dsimp only
    split <;> rfl

section
variable (r : Byte → Byte)

mutual
/-- **Decoding at an F6 memory type gives no `noprov` leaf** when each `ptr` leaf reads one
pointer's fragments (`resolveMask` leaves the `ptr` leaves' bytes alone: `Ty.intMask` is `false`
there). -/
theorem dec_np : ∀ (dt : dtyp) (t : Ty), toTy? dt = some t → memTyD6 dt = true →
    ∀ lbs : List Byte, (∀ ol ∈ Ty.leaves t 0, ∀ as, ol.2 = .ptr as →
      ∃ q : Ptr, (lbs.drop ol.1).take 8 = q.frags as) →
    valNoprov (decode t (resolveMask r (Ty.intMask t) lbs)) = false
  | .DTYPE_Base (.DTYPE_I sz), t, ht, _, _, _ => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht; rfl
  | .DTYPE_Base (.DTYPE_FP f), t, ht, h, _, _ => by
    cases f <;> simp [memTyD6] at h <;> simp [toTy?, fpTy?] at ht <;> subst ht <;> rfl
  | .DTYPE_Base .DTYPE_Pointer, t, ht, _, lbs, hp => by
    simp only [toTy?, Option.some.injEq] at ht; subst ht
    have e : Ty.intMask (.ptr 0) = List.replicate 8 false := rfl
    rw [e, resolveMask_false]
    obtain ⟨q, hq⟩ := hp (0, .ptr 0) (by simp [Ty.leaves]) 0 rfl
    simp only [List.drop_zero] at hq
    exact pdec_np hq 0
  | .DTYPE_Base (.DTYPE_B _), _, _, h, _, _ | .DTYPE_Base .DTYPE_Void, _, _, h, _, _
  | .DTYPE_Base .DTYPE_Iptr, _, _, h, _, _ | .DTYPE_Base .DTYPE_Label, _, _, h, _, _
  | .DTYPE_Base .DTYPE_Token, _, _, h, _, _ | .DTYPE_Base .DTYPE_Metadata, _, _, h, _, _
  | .DTYPE_Base .DTYPE_X86_mmx, _, _, h, _, _ | .DTYPE_Base .DTYPE_Opaque, _, _, h, _, _ => by
    simp [memTyD6] at h
  | .DTYPE_Array true n e, t, ht, h, lbs, _ => by
    cases e with
    | DTYPE_Base b =>
      cases b <;> simp only [memTyD6, Bool.false_eq_true] at h
      rename_i sz
      simp only [toTy?, Option.map_eq_some_iff, Option.some.injEq] at ht
      obtain ⟨te, rfl, rfl⟩ := ht
      simp only [Bool.and_eq_true] at h
      have := Equiv.Ops.LayoutMemTy.bw_cases h.2
      have hb8 : (Ty.int sz.toNat).bits % 8 = 0 := by simp only [Ty.bits_int]; omega
      simp only [decode, hb8, ↓reduceIte, valNoprov]
      apply valNoprovL_all
      intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨c, -, rfl⟩ := hv
      rfl
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false n e, t, ht, h, lbs, hp => by
    simp only [toTy?, Option.map_eq_some_iff] at ht
    obtain ⟨te, hte, rfl⟩ := ht
    have he : memTyD6 e = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
    have hsa := Ty.storeSize_le_allocSize te
    simp only [decode, valNoprov]
    apply valNoprovL_all
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    obtain ⟨j, hj, rfl⟩ := mem_chunks _ _ _ _ hc
    rw [List.take_take, Nat.min_eq_left hsa]
    have hX : ((resolveMask r (Ty.intMask (.arr n.toNat te)) lbs).drop
        (j * te.allocSize)).take te.storeSize =
        resolveMask r (Ty.intMask te) ((lbs.drop (j * te.allocSize)).take te.storeSize) := by
      rw [rm_drop, rm_take]; congr 1
      simp only [Ty.intMask]
      have hL : (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false).length =
          te.allocSize := by simp [length_intMask]; omega
      have := seg_flat (Ty.intMask te ++ List.replicate (te.allocSize - te.storeSize) false)
        n.toNat j te.storeSize hj (by rw [hL]; exact hsa)
      rw [hL] at this
      rw [this, List.take_append_of_le_length (by rw [length_intMask]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [length_intMask]; exact Nat.le_refl _)]
    rw [hX]
    apply dec_np e te hte he
    intro ol hm as hpa
    obtain ⟨q, hq⟩ := hp (ol.1 + (0 + j * te.allocSize), ol.2) (by
      simp only [Ty.leaves, List.mem_flatMap, List.mem_range]
      refine ⟨j, hj, ?_⟩
      rw [leaves_shift te (0 + j * te.allocSize)]
      exact List.mem_map.mpr ⟨ol, hm, rfl⟩) as hpa
    refine ⟨q, ?_⟩
    have hb := leaves_bound te ol hm
    rw [hpa, Ty.storeSize_ptr] at hb
    rw [win_win lbs _ _ _ _ hb, ← hq]
    congr 2; omega
  | .DTYPE_Struct p dts, t, ht, h, lbs, hp => by
    cases p
    · simp only [toTy?, Option.map_eq_some_iff] at ht
      obtain ⟨ts, hts, rfl⟩ := ht
      have hs : memTyD6L dts = true := by simp only [memTyD6, Bool.and_eq_true] at h; exact h.2
      simp only [decode, valNoprov]
      have := fields_np false (Ty.intMask (.struct false ts)) lbs dts ts hts hs 0 _
        (by simp only [List.drop_zero, Ty.intMask]; rfl) (by simpa [Ty.leaves] using hp)
      simpa only [List.drop_zero] using this
    · simp [memTyD6] at h
/-- `dec_np` over struct fields from `off`: the mask from `off` is the remaining fields' mask. -/
theorem fields_np (p : Bool) (M : List Bool) (lbs : List Byte) : ∀ (dts : List dtyp) (ts : List Ty),
    toTyList? dts = some ts → memTyD6L dts = true → ∀ (off : Nat) (rest : List Bool),
    M.drop off = Ty.intMaskFields p ts off ++ rest →
    (∀ ol ∈ Ty.leavesFields p ts 0 off, ∀ as, ol.2 = .ptr as →
      ∃ q : Ptr, (lbs.drop ol.1).take 8 = q.frags as) →
    valNoprov.valNoprovL (decodeFields p ts ((resolveMask r M lbs).drop off) off) = false
  | [], ts, hts, _, _, _, _, _ => by
    simp [toTyList?] at hts; subst hts; rfl
  | d :: ds, ts, hts, h, off, rest, hM, hp => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hts
    obtain ⟨t, ht, ts', hts', rfl⟩ := hts
    simp only [memTyD6L, Bool.and_eq_true] at h
    have hmk := imf_head p t ts' off rest
    rw [← hM] at hmk
    have hge := le_alignTo off (t.fieldAlign p)
    simp only [Ty.leavesFields, Nat.zero_add, List.mem_append] at hp
    simp only [decodeFields, valNoprov.valNoprovL, Bool.or_eq_false_iff]
    generalize ho : alignTo off (Ty.fieldAlign p t) = o at hmk hge hp
    rw [List.drop_drop, Nat.add_sub_cancel' hge, List.drop_drop]
    constructor
    · have hXo : ((resolveMask r M lbs).drop o).take t.storeSize =
          resolveMask r (Ty.intMask t) ((lbs.drop o).take t.storeSize) := by
        rw [rm_drop, rm_take, ← hmk.1, List.drop_drop, Nat.add_sub_cancel' hge]
      rw [hXo]
      apply dec_np d t ht h.1
      intro ol hm as hpa
      obtain ⟨q, hq⟩ := hp (ol.1 + o, ol.2) (.inl (by
        rw [leaves_shift t o]; exact List.mem_map.mpr ⟨ol, hm, rfl⟩)) as hpa
      refine ⟨q, ?_⟩
      have hb := leaves_bound t ol hm
      rw [hpa, Ty.storeSize_ptr] at hb
      rw [win_win lbs _ _ _ _ hb, ← hq, Nat.add_comm]
    · apply fields_np p M lbs ds ts' hts' h.2 (o + t.allocSize) rest
      · rw [← hmk.2, List.drop_drop, Nat.add_sub_cancel' (by omega)]
      · exact fun ol hm as hpa => hp ol (.inr hm) as hpa
end
end

/-- **(f) A loaded value has no `noprov` leaf** (`loadSim6`'s `post` `hNP` at `ptr` and aggregate
loads; every F6 memory type is covered). When LLVM2Lean's `load` returns `w` through an allocation's
pointer (`hι`, `hk`, `hal`, `hpad`, offset `hoff`, inside Vellvm's allocation `hfitV`), with
`PtrLeavesOne` and `PtrBytesFrag`, each `ptr` leaf reads one pointer's eight fragments
(`InstrF6Mem.ptr_leaf_run6`), which decode to `.val` or `.poison`. The window fitting the block
(`off + t.storeSize ≤ k.size`) is not a premise: it follows from LLVM2Lean's `check`, which passed. -/
theorem load_valNoprov6 {μ : MemMap} {σ : VState} {m : Mem} (hmem : MemRel μ σ m)
    (hPF : PtrBytesFrag μ σ m) {dt : dtyp} {t : Ty} (ht : TyRel dt t) (hd : memTyD6 dt = true)
    {addr : Z} {aid : N} {b : BlockId} {base : Z} {k : BlockMeta}
    (hone : PtrLeavesOne σ dt addr)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hal : k.live = .alive)
    (hpad : ∀ o, μ.pad b o = false)
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hfitV : (blockPtr b addr base).off.toNat + t.storeSize ≤ μ.size aid)
    {a : Nat} {w : Val} (hLd : m.loadU t (.val (blockPtr b addr base)) a = .ok w) :
    valNoprov w = false := by
  obtain ⟨hty, -, -, -, hst⟩ := good6_of ht hd
  rw [loadU_val _ _ _ _ hst] at hLd
  rcases hc : m.check (blockPtr b addr base) t.storeSize a .read with e | k'
  · rw [hc] at hLd; cases hLd
  rw [hc] at hLd
  have hck := Mem.check_eq_ok_iff.1 hc
  have hk' : m.meta? b = some k' := hck.2.1
  rw [hk] at hk'; cases hk'
  have hfitL : (blockPtr b addr base).off.toNat + t.storeSize ≤ k.size := hck.2.2.2.2.2.1
  have hbo := bytesOf_of_check' hc (fun k'' hk'' => by
    have hbk : (blockPtr b addr base).blk = b := rfl
    rw [hbk, hk] at hk''; cases hk''; rw [hal]; decide)
  dsimp only [Except.bind] at hLd
  rw [hbo] at hLd
  have hbk : (blockPtr b addr base).blk = b := rfl
  rw [hbk] at hLd
  generalize hL : m.readBytes b (blockPtr b addr base).off.toNat t.storeSize = lbs at hLd
  split at hLd
  · cases hLd
  injection hLd with hw; subst hw
  -- each `ptr` leaf reads one pointer's fragments
  have hleaf : ∀ ol ∈ Ty.leaves t 0, ∀ as, ol.2 = .ptr as →
      ∃ q : Ptr, (lbs.drop ol.1).take 8 = q.frags as := by
    intro ol hm as has
    have e := blockPtr_off_toNat b addr base hoff.1 hoff.2
    rw [e] at hfitL hfitV hL
    obtain ⟨rfl, q, hq⟩ := ptr_leaf_run6 hmem hPF hty hd hone hι hk hal hpad
      (off := (addr.toInt - base.toInt).toNat) (by omega) hfitL hfitV hm has
    exact ⟨q, by rw [← hL]; exact hq⟩
  cases ht with
  | int _ => rfl
  | fp _ _ _ => rfl
  | ptr =>
    obtain ⟨q, hq⟩ := hleaf (0, .ptr 0) (by simp [Ty.leaves]) 0 rfl
    simp only [List.drop_zero] at hq
    -- a `ptr` load keeps one pointer's fragments in order (`loadBytesBy`,
    -- llvm2lean IR/Memory/Mem.lean:1175)
    have hl8 : lbs.length = 8 := by rw [← hL, Mem.length_readBytes]; rfl
    rw [List.take_of_length_le (by omega)] at hq
    subst hq
    simp only [Mem.loadBytes, loadBytesBy, Bytes.ptrInOrder_frags, if_true, decode]
    exact pdec_np (List.take_of_length_le (by simp [Ptr.frags_eq])) 0
  | byte _ | void => simp [memTyD6] at hd
  | struct _ _ _ _ | arr _ _ _ _ | vec _ _ _ _ =>
    exact dec_np m.resolveByte _ _ hty hd lbs hleaf

end Equiv.Sim.InstrF6LoadNoprov

namespace Equiv.Sim.InstrF6Mem

section Block
variable [LLVM2Lean.IR.Who]

/-- **The core of F6's `load`** (`InstrF5Mem.load_core5` at `memTyD6`, `Ops.load_agree_ptr_core`
at aggregates): through an allocation's pointer, outside `BlockExcused`, with `MemF6` (its lock gives
`PtrFragCanon`, `MemF6.canon`) and one pointer under each `ptr` leaf (`PtrLeavesOne`), the loads
agree strictly, or the load is a `ptr` (or aggregate) one, LLVM2Lean refuses (`Fixed.loadRefusal`)
and the results are `MemResultRel`. No
`NoFrag4`: F6 blocks may hold pointer fragments. An integer or floating-point leaf reads a fragment
through `Mem.resolveByte_frag` (`MemLoadAddr.frag_resolve`), which needs the null block at address 0
(`hN`), no label block (`hlab`, `NoLabelMapped`), and, for a non-`ptr` load, the fragment's block
neither `unnamed` nor `argv`'s (`hfrag`: `¬ BadUnnamedObs` arm 2 with `UnnamedOk6`, and `ArgvSealed`'s
memory clause, so that `MemF6.addr` applies). A `ptr` load has no such leaf.

At any `wild`: the proof reads only `hM.inv.rel` and `hM.addr`,
not the lock, so `MemF6 … wild` is enough; at the default `wild := false` the statement is F6a's. -/
theorem load_core6 {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    {wild : Bool} (hM : MemF6 μ σ m wild) (ht : TyRel dt t) (hd : memTyD6 dt = true) (hs : t.sized = true)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hpad : ∀ o, μ.pad b o = false)
    (hx : ¬ Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al false)
    (hone : PtrLeavesOne σ dt addr)
    (hN : LLVM2Lean.IR.NullBlk m)
    (hlab : ∀ aid' b' base', μ.ι.blockOf aid' = some (b', base') → m.labelAt b' = false)
    (hfrag : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      m.unnamedAt q.blk = false ∧
      ∀ aid' base', μ.ι.blockOf aid' = some (q.blk, base') → ¬ Equiv.Whole.RelF6.ArgvAid aid') :
    Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) ∨
    (∀ dtb, dt = .DTYPE_Base dtb → dtb = .DTYPE_Pointer) ∧
    LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
      (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) ≠ none ∧
    Equiv.Ops.MemResultRel (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
  classical
  have ht0 := ht
  obtain ⟨-, hlay, -, -, hst⟩ := good6_of ht hd
  rw [hlay.1] at hx
  obtain ⟨hoff, hpos, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hx
  have hnopad : ∀ i < t.storeSize, μ.pad b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = false :=
    fun _ _ => hpad _
  -- The allocations outside `argv`: there `MemF6.addr` is `AddrAgree`.
  let ι' : Equiv.Bridge.PtrMap :=
    ⟨fun a => if Equiv.Whole.RelF6.ArgvAid a then none else μ.ι.blockOf a⟩
  have hA : Equiv.Bridge.AddrAgree ι' m := by
    intro a b' base' k' hb hk'
    simp only [ι'] at hb
    split at hb
    · cases hb
    · exact hM.addr a b' base' k' (by assumption) hb hk'
  -- An integer or floating-point leaf: `load_scalar_frag`, or LLVM2Lean refuses. The fragments'
  -- blocks are outside `argv` (`hfrag`), so in `ι'`.
  have hsub : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      ∀ a' base', μ.ι.blockOf a' = some (q.blk, base') → ι'.blockOf a' = some (q.blk, base') := by
    intro hnp i hi q j as he a' base' hb
    have hna := (hfrag hnp i hi q j as he).2 a' base' hb
    simp only [ι', hna, ↓reduceIte, hb]
  have hun : dt ≠ .DTYPE_Base .DTYPE_Pointer → ∀ i < t.storeSize, ∀ q j as,
      m.byteAt b ((Equiv.Ops.blockPtr b addr base).off.toNat + i) = .frag q j as →
      m.unnamedAt q.blk = false :=
    fun hnp i hi q j as he => (hfrag hnp i hi q j as he).1
  have hnull : ∀ k', m.meta? 0 = some k' → k'.addr = 0 := by
    obtain ⟨k0, hk0, ha0, -⟩ := hN
    intro k' hk'
    rw [hk0] at hk'; cases hk'; exact ha0
  -- An aggregate: `InstrF6LoadAgg.load_decR` on `ι'` (`decR6`; `ptrs_of_one` from `hone`), or
  -- LLVM2Lean refuses.
  have hty : Equiv.Bridge.toTy? dt = some t := (good6_of ht0 hd).1
  have hle : Equiv.Bridge.PtrLe ι' μ.ι := by
    intro a e h
    simp only [ι'] at h
    split at h
    · cases h
    · exact h
  have agg : (∀ bs, m.loadBytes t bs =
        LLVM2Lean.IR.resolveMask m.resolveByte (LLVM2Lean.IR.Ty.intMask t) bs) →
      dt ≠ .DTYPE_Base .DTYPE_Pointer →
      Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
        ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) ∨
      LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
        (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) ≠ none ∧
      Equiv.Ops.MemResultRel (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ ValRel μ.ι dt v w)
        (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
        ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
    intro hlb hnp
    by_cases href : LLVM2Lean.IR.Fixed.loadRefusal m.fixedOf t
        (m.readBytes b (Equiv.Ops.blockPtr b addr base).off.toNat t.storeSize) = none
    · exact .inl (Equiv.Sim.InstrF6LoadAgg.load_decR μ σ m hM.inv.rel hle dt t
        (decR6 hA hnull dt t hty hd) hlb hst hlay.1 hpos
        (Equiv.Sim.InstrF6LoadAgg.toTy_ne_ptr hty hnp) addr aid b base hι hoff al hacc hnopad
        (hsub hnp) (ptrs_of_one hty hd hone) href)
    · exact .inr ⟨href, Equiv.Sim.InstrF6Load.load_refused μ σ m hM.inv.rel _ _ t hst hlay.1 hpos
        addr aid b base hι hoff al hacc hnopad href⟩
  cases ht with
  | ptr =>
    by_cases hall : ∀ j : Nat, j < 8 → ∃ y, read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j)) = some y
    · obtain ⟨pp, hrun⟩ := ptrRun_of_one hone hall
      exact (Equiv.Ops.load_agree_ptr_core μ σ m hM.inv.rel hnull hlay.1 addr aid b base hι hoff al hacc
        hnopad pp hrun).imp_right fun h => ⟨fun _ e => by cases e; rfl, h⟩
    · obtain ⟨j, hj, hn⟩ : ∃ j : Nat, j < 8 ∧
          read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (addr.toInt + j)) = none := by
        apply Classical.byContradiction; intro hc; apply hall; intro j hj
        apply Option.ne_none_iff_exists'.mp; intro hn; exact hc ⟨j, hj, hn⟩
      exact .inl (Equiv.Sim.InstrF6Load.load_unread μ σ m hM.inv.rel _ _ _ hst hlay.1 hpos addr aid b base hι
        hoff al hacc hnopad ⟨j, by simpa using hj, hn⟩)
  | int sz =>
    have hw := Equiv.Ops.LayoutMemTy.bw_cases (by simpa [memTyD6] using hd)
    exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
      (.inl ⟨sz, rfl, by omega⟩) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
      (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
  | fp v f hf =>
    cases v with
    | FP_float =>
      exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
        (.inr (.inl rfl)) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
        (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
    | FP_double =>
      exact .inl (Equiv.Sim.InstrF6Load.load_scalar_frag_strict μ σ m hM.inv.rel hA hN hlab _ _ ht0
        (.inr (.inr rfl)) hst hlay.1 hpos addr aid b base hι hk hoff al hacc hpad
        (hsub (by intro e; cases e)) (hun (by intro e; cases e)))
    | _ => simp [memTyD6] at hd
  | byte _ | void => simp [memTyD6] at hd
  | struct pk dts ts hts =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩
  | arr n e te hte =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩
  | vec n e te hte =>
    exact (agg (fun _ => rfl) (by intro e; cases e)).imp_right fun h => ⟨fun _ e => (by cases e), h⟩

/-- **The core of F6's `store`** (`Ops.store_agree` at `memTyD6`, keeping `MemF6`): through an
allocation's pointer outside `argv`, outside `BlockExcused`, of a related value whose pointer leaves
are in `[0, 2^64)` (`hrange`) and have provenance (`hprov`, from `Mid6`'s `LocalsLiveF6` (L0): no
`noprov` value is stored), the stores have the same UB, or end in
memories related by the same `μ` that keep `MemF6` (the lock: `PtrBytesOk` of the new pointer bytes,
`FragsIn` of the new fragments). -/
theorem store_core6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {v : dvalue} {w : LLVM2Lean.IR.Val}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    (hM : MemF6 μ σ m (Ad := Ad)) (ht : TyRel dt t) (hd : memTyD6 dt = true) (hs : t.sized = true)
    (hv : ValRel μ.ι dt v w) (hadm : t.admits w = true)
    (hrange : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, Equiv.Bridge.InRange64 a)
    (hprov : ∀ a ∈ Equiv.Whole.F6.ptrLeaves v, a.2 ≠ none)
    (hnp : Equiv.Whole.RelF3.valNoprov w = false) (hSF : Equiv.Sim.InstrF6Store.SerFragFacing)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k)
    (hna : ¬ Equiv.Whole.RelF6.ArgvAid aid)
    (hx : ¬ Equiv.Sim.InstrF3.BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al true) :
    Equiv.Ops.MemResultRel.Strict (fun (s', _) (_, m') => MemF6 μ s' m' (Ad := Ad))
      (Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) v)) σ)
      ((LLVM2Lean.IR.Mem.store m t (.val (Equiv.Ops.blockPtr b addr base)) w al).map ((), ·)) := by
  obtain ⟨-, hlay, hlo, hbv, hst⟩ := good6_of ht hd
  obtain ⟨hoff, hpos, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hx
  rw [hlay.1] at hpos hacc
  refine (Equiv.Ops.MemInv.store μ σ m hM.inv dt t ⟨Equiv.Bridge.toTy?_eq_some_iff.mpr ht, hlo⟩ hbv hst
    hpos v w hv hadm addr aid b base hι hoff al hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL hI => ?_
  obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL; cases he
  have hla : Equiv.Ops.LayoutAgree dt t := ⟨Equiv.Bridge.toTy?_eq_some_iff.mpr ht, hlo⟩
  exact Equiv.Sim.InstrF6Store.MemF6.store hM hI dt t hla hbv hst v w hv
    (fun a ha => ⟨hrange a ha, hprov a ha⟩) (hSF μ.ι dt v t w hv hla hbv hst hnp)
    addr aid b base hι hoff al hr hL'

open LLVM2Lean.IR FVM Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 in
/-- **`load`'s LLVM2Lean step at F6** (`InstrF4Mem.blockStep_load4` with the metadata step in `run`
form): `ValMd.apply {}` of a pointer reads the memory (`ValMd.applyLeaf_ptr_mem`), so it is not
`pure` as a monadic equation. -/
theorem blockStep_load6 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hp : EvalsTo ρ p o s (.ptr (.val q))) (v : Val)
    (hR : IntReadOK s t (.val q) (alignOr t a))
    (hv : s.mem.loadU t (.val q) (alignOr t a) = .ok v)
    (hmd : (ValMd.apply {} v : M Val).run o s = .ret [] (.ok v, s)) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push v) rest)).run o s := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [Equiv.Sim.Instr.exec_tgt_load, exec_load_eq' ρ t p a cfg.fp, bind_assoc, hp]
  simp only [Val.asPtr, PPtr.resolveR, pure_bind, bind_assoc]
  rw [run_bind_ret (by rw [run_loadStep _ _ _ o s hR, hv]), run_bind_ret hmd]
  simp [nosyncLate, Inst.syncAtomic?]

open LLVM2Lean.IR FVM Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 in
/-- **`ValMd.apply {}` keeps a pointer whose address exists** (or poison), in `run` form. -/
theorem run_apply_empty_ptr (o : FVM.Orc) (s : St) (p : PPtr) (hp : p.addr? s.mem ≠ none ∨ p = .poison) :
    (ValMd.apply {} (.ptr p) : M Val).run o s = .ret [] (.ok (.ptr p), s) := by
  have hl : (({} : ValMd).applyLeaf (.ptr p) : M Val).run o s = .ret [] (.ok (.ptr p), s) := by
    rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
    dsimp only
    cases h : p.addr? s.mem with
    | some a => simp
    | none =>
      rcases hp with hp | rfl
      · exact absurd h hp
      · rfl
  unfold ValMd.apply
  simp only [Val.noFPClass_none]
  rw [run_bind_ret hl]
  rfl

open LLVM2Lean.IR FVM Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 in
/-- **`ValMd.apply {}` keeps an F6-loaded related value** (`InstrF3.apply_empty` for the non-pointer
values of `memTyD6`, `run_apply_empty_ptr` for a pointer). -/
theorem run_apply_load6 {ι : Equiv.Bridge.PtrMap} {dt : Vellvm.Syntax.DynamicTypes.dtyp}
    {v : Vellvm.Semantics.DynamicValues.dvalue} {w : Val} (o : FVM.Orc) (s : St)
    (hv : Equiv.Bridge.ValRel ι dt v w) (hd : Equiv.Sim.InstrF6Mem.memTyD6 dt = true)
    (hp : ∀ q, w = .ptr q → q.addr? s.mem ≠ none ∨ q = .poison) :
    (ValMd.apply {} w : M Val).run o s = .ret [] (.ok w, s) := by
  by_cases hw : ∃ q, w = .ptr q
  · obtain ⟨q, rfl⟩ := hw
    exact run_apply_empty_ptr o s q (hp q rfl)
  have hnp : ∀ q, w ≠ .ptr q := fun q h => hw ⟨q, h⟩
  have hN : NoPtrTop w := by
    cases hv with
    | ptr => exact absurd rfl (hnp _)
    | vec n dt t vs ws ht hl he =>
      cases dt with
      | DTYPE_Base b =>
        cases b <;> simp [Equiv.Sim.InstrF6Mem.memTyD6] at hd
        exact not_ptr_elts he
      | _ => simp [Equiv.Sim.InstrF6Mem.memTyD6] at hd
    | poison dt t htt =>
      match dt, hd, htt with
      | .DTYPE_Base (.DTYPE_I _), _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htt; subst htt; trivial
      | .DTYPE_Base (.DTYPE_FP .FP_float), _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
        obtain ⟨t', -, rfl⟩ := htt; trivial
      | .DTYPE_Base (.DTYPE_FP .FP_double), _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
        obtain ⟨t', -, rfl⟩ := htt; trivial
      | .DTYPE_Base .DTYPE_Pointer, _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htt; subst htt
        exact absurd rfl (hnp _)
      | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at htt; subst htt
        simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill, NoPtrTop]
      | .DTYPE_Array false n dt', _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
        obtain ⟨t', -, rfl⟩ := htt; trivial
      | .DTYPE_Struct false ts, _, htt =>
        simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
        obtain ⟨t', -, rfl⟩ := htt; trivial
    | _ => trivial
  have := apply_empty w hN
  rw [this]; rfl

omit [LLVM2Lean.IR.Who] in
open LLVM2Lean.IR FVM Equiv.Sim.InstrF4Mem Equiv.Sim.InstrF3 in
/-- **A related pointer's address exists** at a `MemRel` memory with `NullBlk`: an allocation's block
is mapped (`MemRel.mapped`), the null block exists (`NullBlk`), a `noprov` has its address. -/
theorem addr_ok_of_valRel {μ : Equiv.Bridge.MemMap} {σ : Equiv.Bridge.VState} {s : St}
    (hmem : Equiv.Bridge.MemRel μ σ s.mem) (hN : NullBlk s.mem)
    {dt : Vellvm.Syntax.DynamicTypes.dtyp} {v : Vellvm.Semantics.DynamicValues.dvalue} {w : Val}
    (hv : Equiv.Bridge.ValRel μ.ι dt v w) :
    ∀ q, w = .ptr q → q.addr? s.mem ≠ none ∨ q = .poison := by
  intro q hq
  rw [hq] at hv
  generalize hw : Val.ptr q = w at hv
  cases hv with
  | ptr p q' hp =>
    cases hw
    left
    cases hp with
    | alloc a aid b base hb =>
      obtain ⟨k, hk⟩ := hmem.mapped _ _ _ hb
      simp [PPtr.addr?, Mem.addrOf, hk]
    | nullBlock a =>
      obtain ⟨k, hk, -⟩ := hN
      simp [PPtr.addr?, Mem.addrOf, hk]
    | nullBlockWild a =>
      obtain ⟨k, hk, -⟩ := hN
      simp [PPtr.addr?, Mem.addrOf, hk]
    | noprovNil => simp [PPtr.addr?]
    | noprovWild => simp [PPtr.addr?]
  | poison dt t htt =>
    right
    cases t <;> simp [Val.poisonOf, Val.fill] at hw <;> exact hw
  | _ => cases hw

open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4 Equiv.Sim.InstrF4Mem
  Equiv.Sim.MemF5Helpers
open Equiv.Sim.LocalsLive4 (atomVal4)

open Equiv.Sim.OpdF5 (atomVal5)

section LStore
open LLVM2Lean.IR

/-- `InstrF4Mem.exec_store4` with the stored value by `EvalsTo` (at F6 it may read `@g`). -/
theorem exec_store6 (ρ : Env) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr) (w : Val) (fp : FpCfg)
    (o : FVM.Orc) (s : St) (hv : EvalsTo ρ v o s w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) {β : Type}
    (k : Val → M β) :
    ((Inst.exec ρ (.store t v p a false none {}) [] fp : M Val) >>= k).run o s =
      (((fun _ => Val.unit) <$> memWrite fun mm => mm.store t pp w (alignOr t a)) >>= k).run o s := by
  simp only [Inst.exec, bind_assoc]
  rw [hv]
  rw [hp]
  simp only [Val.asPtr, pure_bind]
  rw [resolveR_id pp _ _ hpp]
  simp [LHeap.access]

/-- `InstrF4Mem.blockStep_store4` with the stored value by `EvalsTo`. -/
theorem blockStep_store6 (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat) (pp : PPtr)
    (w : Val) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hv : EvalsTo ρ v o s w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (m' : Mem)
    (hst : s.mem.store t pp w (alignOr t a) = .ok m') :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push .unit) rest)).run o (s.setMem m') := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [Equiv.Sim.Instr.exec_tgt_store, exec_store6 ρ t v p a pp w cfg.fp o s hv hp hpp, map_eq_pure_bind, bind_assoc,
    run_bind_ret (by rw [run_memWrite, hst])]
  simp [poisonInits, nosyncLate, Inst.syncAtomic?]

/-- `InstrF4Mem.blockStep_store4_err` with the stored value by `EvalsTo`. -/
theorem blockStep_store6_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (v p : Opd) (a : Nat)
    (pp : PPtr) (w : Val) (o : FVM.Orc) (s : St)
    (hA : s.accessFree = true) (hv : EvalsTo ρ v o s w) (hp : EvalsTo ρ p o s (.ptr pp))
    (hpp : pp = .poison ∨ (∃ q, pp = .val q) ∨ ∃ res sole, pp = .noprov 0 res sole) (e : Outcome)
    (hst : s.mem.store t pp w (alignOr t a) = .error e) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.store t v p a false none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkStore_free ρ t v p a o s hA)]
  dsimp only
  rw [Equiv.Sim.Instr.exec_tgt_store, exec_store6 ρ t v p a pp w cfg.fp o s hv hp hpp, map_eq_pure_bind, bind_assoc]
  exact FVM.SemM.run_bind_error (by rw [run_memWrite, hst])

end LStore

/-- **`store` at F6** (`InstrF5Mem.store_sim5A` at `MemF6`, through `store_core6`). The stored
value's two sides are a premise (`hval`: Vellvm's `atomVal5`, LLVM2Lean's `EvalsTo`, related),
since F6's operands may be global addresses. The facts that `¬ Bad6` gives are premises: the head
is not excused (`hnex`); at a live allocation's pointer, the stored value's pointer leaves are in
`[0, 2^64)` (`¬ BadStoreRange`) and have provenance, and the allocation is not `argv`'s (`hpre`);
and the step's `Side` (`hside`), at the state Vellvm's `store` returns and at any LLVM2Lean memory
that keeps the block records (`RecKeep4`; LLVM2Lean's `store` writes bytes only). The map `μ`, the locals and the counter are unchanged. -/
theorem store_sim6A {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {σ : VState} {s : LLVM2Lean.IR.St}
    {n : int_ast} {dt : dtyp} {v e : exp dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd}
    {t : LLVM2Lean.IR.Ty} {vo p : LLVM2Lean.IR.Opd} {a : Nat}
    (cfg : LLVM2Lean.IR.SemCfg) (f : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func)
    (lb : LLVM2Lean.IR.Label) (o : FVM.Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (Side : MemMap → Vellvm.Semantics.Handlers.local_env → LLVM2Lean.IR.Env → VState → LLVM2Lean.IR.St → Prop)
    (hE : EnvRel μ.ι sc Γ l ρ) (ht : TyRel dt t)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (hal : Equiv.Corr.AlignRel anns (Equiv.Corr.accDefaults t) a)
    (hd : memTyD6 dt = true) (hae : Equiv.Sim.LocalsLive4.atomD4 e = true)
    (hacc : Equiv.Corr.accessAnnOkD anns = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.store t vo p a false none {}) = .ok ())
    {ex : Option local_id} (hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex l ρ)
    (hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
      Maps.lookup y l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some y →
      Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q)
    (hxa : NotArgv ex e) (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem) (hA : s.accessFree = true) (hfr : s.mem.frames ≠ [])
    (hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem l
      ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md))
    (hval : ∃ (dv : dvalue) (w : LLVM2Lean.IR.Val), atomVal5 l genv (some dt) v = some dv ∧
      EvalsTo ρ vo o s w ∧ ValRel μ.ι dt dv w ∧ Equiv.Whole.RelF3.valNoprov w = false)
    (hSF : Equiv.Sim.InstrF6Store.SerFragFacing)
    (hpre : ∀ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (dv : dvalue),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (Equiv.Ops.vptr (addr, some [aid])) →
      μ.ι.blockOf aid = some (b, base) → atomVal5 l genv (some dt) v = some dv →
      (∀ q ∈ Equiv.Whole.F6.ptrLeaves dv, Equiv.Bridge.InRange64 q) ∧
      (∀ q ∈ Equiv.Whole.F6.ptrLeaves dv, q.2 ≠ none) ∧ ¬ Equiv.Whole.RelF6.ArgvAid aid)
    (hside : ∀ (σ' : VState) (m' : LLVM2Lean.IR.Mem) (av dv : dvalue),
      atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      atomVal5 l genv (some dt) v = some dv →
      Equiv.Ops.runMemE (handle_memoryM (Store dt av dv)) σ = .raise_ret (σ', ()) →
      Equiv.Sim.CodeSim4.RecKeep4 s.mem m' → Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    Equiv.Whole.WalkOkF6.CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)]
      [.store t vo p a false none {}] := by
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hcp : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, .ptr 0) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hsz : t.sized = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact hsh.1
  obtain ⟨dv, w, hdv3, hwv, hvr, hnpw⟩ := hval
  obtain ⟨av, pp, hav3, hpe, hcase⟩ := Equiv.Sim.AddrOpdF6.addr_opd6 o hE hO hae hLe hL.2 hxa hG hgo hcp
  simp only [Equiv.Sim.LocalsLive4.ExcusedRest4, not_exists, not_and, not_or] at hnex
  obtain ⟨hsz0, hAE, hVA⟩ := hnex av (by simpa [Equiv.Ops.ptrT] using hav3)
  obtain ⟨hty, hlay, hlo, hbv, hstor⟩ := good6_of ht hd
  obtain ⟨hAa, ha0⟩ := accAlign_eqS (dt := dt) hacc hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  have hal' := fun hp => assert_alignment_okS av anns (storeAlignMsg md) hVA hp
  have hadm : t.admits w = true := by
    obtain ⟨t', ht', hw'⟩ := hvr.hasTy
    obtain rfl := ht.unique ht'
    exact LLVM2Lean.IR.Sound.admits_of_hasTy t w hw'
  have hspos : 0 < t.storeSize := by rw [← hlay.1]; omega
  rw [hAa] at hAE
  obtain ⟨vbs, c, hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hvr t hty hlo hbv hstor []
  have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv none = .raise_ret vbs := by
    simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
    rw [hser]
    show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
    simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
  have hvbs : vbs ≠ [] := by
    intro h; have := hbr.length; rw [h, LLVM2Lean.IR.length_encode] at this; simp at this; omega
  have hloc : ∀ (st : FusedS), locals st = l → globals st = genv →
      atomVal5 (locals st) (globals st) (some dt) v = some dv ∧
      atomVal4 (locals st) (globals st) (some (.DTYPE_Base .DTYPE_Pointer)) e = some av :=
    fun st h h' => by rw [h, h']; exact ⟨hdv3, hav3⟩
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] va) kv =
        ITree.bind (denote_instr ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- a poison address: UB on both sides
    refine .inr ⟨storePoisonMsg md, "memory access through a poison pointer", s, ?_, ?_⟩
    · intro T O r _hU _hI va kv st _h1 h2 h3
      rw [hV va kv]
      exact Equiv.Sim.InstrF5Mem.VRun5_store_poison r n dt v e anns md va (fun _ => kv ()) st dv
        (hloc st h2 h3).1 (hloc st h2 h3).2
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe (.inl rfl) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref]; rfl)
  · -- empty provenance: UB on both sides; LLVM2Lean's pointer is in block 0
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (storeAlignMsg md) with halok | halub
    rotate_left
    · refine .inr ⟨storeAlignMsg md, "null pointer dereference", s, ?_, ?_⟩
      · intro T O r _hU _hI va kv st _h1 h2 h3
        rw [hV va kv]
        exact Equiv.Sim.InstrF5Mem.VRun5_store_misaligned r n dt v e anns md va (fun _ => kv ()) st dv _ _
          (hloc st h2 h3).1 (hloc st h2 h3).2 halub
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _
          (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
    obtain ⟨msg, hm⟩ := store_noprov_ub dt σ dv vbs addr hdvb hM.inv.rel hvbs
    refine .inr ⟨msg, "null pointer dereference", s, ?_, ?_⟩
    · intro T O r hU _hI va kv st h1 h2 h3
      rw [hV va kv]
      exact Equiv.Sim.InstrF5Mem.VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg
        (hloc st h2 h3).1 (hloc st h2 h3).2 (by intro h; cases h) halok (by rw [h1]; exact hm) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
        (.inr (.inl ⟨_, rfl⟩)) _
        (by simp [LLVM2Lean.IR.Mem.store, LLVM2Lean.IR.Mem.deref, hstor, hadm, LLVM2Lean.IR.Mem.check]; rfl)
  · -- an allocation's pointer
    obtain ⟨k, hk, -⟩ := hlive.meta hι
    have hbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat a true :=
      fun h => hAE ⟨addr, aid, b, base, k, rfl, hι, hk, h⟩
    obtain ⟨hoff, -, -⟩ := accessOk_of_not_blockExcused hk hbe
    obtain ⟨hrange, hprov, hna⟩ := hpre addr aid b base dv hav3 hι hdv3
    have hS := store_core6 hM ht hd hsz hvr hadm hrange hprov hnpw hSF hι hk hna hbe
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Store dt (Equiv.Ops.vptr (addr, some [aid])) dv)) σ = R at hS
    generalize hLs : LLVM2Lean.IR.Mem.store s.mem t (.val (Equiv.Ops.blockPtr b addr base)) w a = L at hS
    have hnp : Equiv.Ops.vptr (addr, some [aid]) ≠ DVALUE_Base DVALUE_Poison := by intro h; cases h
    rcases L with eL | m'
    · simp only [Except.map] at hS
      cases hS with
      | ub msg why =>
        refine .inr ⟨msg, why, s, ?_, ?_⟩
        · intro T O r hU _hI va kv st h1 h2 h3
          rw [hV va kv]
          exact Equiv.Sim.InstrF5Mem.VRun5_store_ub r n dt v e anns md va (fun _ => kv ()) st dv _ msg
            (hloc st h2 h3).1 (hloc st h2 h3).2 hnp (hal' (by intro p hp h; cases hp; cases h))
            (by rw [h1]; exact hr) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_store6_err cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
            (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      | oom msg => exact absurd hLs (store_val_ne_oomS _ _ _ _ _)
    · simp only [Except.map] at hS
      cases hS with
      | val a' b' hMF =>
      obtain ⟨σ', u⟩ := a'
      obtain ⟨bs, hwb⟩ := Equiv.Ops.runMemE_store_write σ dt addr aid dv hr
      have hbase := hM.vab.base aid b base k hι hk
      have hz := write_bytes_zeroS hM.inv.rel addr aid bs hwb (by omega) hM.vab.zero
      obtain ⟨fr, frs, hfrs⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      obtain ⟨q, k', hq, -, -, -, rfl⟩ := LLVM2Lean.IR.Mem.store_eq_ok hLs
      refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem _, ⟨MemMap.Le.refl _, ?_, hMF, ?_,
        AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
        Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3 (CodeKeep.same
          (fun b0 k0 hk0 => by simpa using hk0)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩)
          (fun fr0 h0 b0 hb0 => ⟨fr0, by simpa using h0, hb0⟩))),
        fun fs f0 h => ⟨f0, by rw [hz.1, h]⟩, ⟨⟨fr, fr, frs, hfrs, by simpa using hfrs⟩, rfl, rfl, rfl, rfl, rfl⟩,
        ?_, ?_, ?_⟩, rfl,
        hside _ _ _ _ hav3 hdv3 (by cases u; exact hr) fun b0 k0 hk0 => .inl (by simpa using hk0)⟩
      · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, LLVM2Lean.IR.Inst.resultTy] using
          EnvRel.push_none (t := .void) (w := .unit) hE
      · refine ⟨fun x0 v0 hx0 hex0 q0 hq0 => ?_, fun u hu => ?_⟩
        · have := hL.1 x0 v0 hx0 hex0 q0 hq0
          simpa [Equiv.Whole.WalkOkF6.LivePtr6, Equiv.Whole.WalkOkF6.StackPtr6,
            Equiv.Sim.LocalsLive4.HeapPtr, Equiv.Sim.LocalsLive4.GlobalPtr] using this
        · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact hL.2 u hu
          · rfl
      · intro T O r va kv st h1 h2 h3
        rw [hV va kv]
        have hwl : withLocals (σ', st.2) l = (σ', st.2) := by subst h2; exact withLocals_locals _
        rw [hwl]
        exact Equiv.Sim.InstrF5Mem.VRun5_store_ok r n dt v e anns md va (fun _ => kv ()) st dv _ σ'
          (hloc st h2 h3).1 (hloc st h2 h3).2 hnp (hal' (by intro p hp h; cases hp; cases h))
          (by rw [h1]; exact hr)
      · intro call tm rest
        simp only [List.singleton_append]
        exact blockStep_store6 cfg m call f fn lb tm ρ rest t vo p a _ w o s hA hwv hpe
          (.inr (.inl ⟨_, rfl⟩)) _ (by rw [hao]; exact hLs)
      · intro x0 v0 hx0 hex0 addr0 aid0 hp0
        exact .inl ⟨x0, v0, addr0, hx0, hex0, hp0⟩


omit [LLVM2Lean.IR.Who] in
mutual
/-- F6's memory types are F5 register types (`FragmentF5.memTyD5_tyD5` with `ptr`). -/
theorem memTyD6_tyD5 : (t : dtyp) → memTyD6 t = true → Equiv.Corr.tyD5 t = true
  | .DTYPE_Base b, h => by
    cases b with
    | DTYPE_FP v => cases v <;> simp_all [memTyD6, Equiv.Corr.tyD5]
    | _ => simp_all [memTyD6, Equiv.Corr.tyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [memTyD6, Equiv.Corr.tyD5]
    | _ => simp [memTyD6] at h
  | .DTYPE_Array false _ t, h => by
    simp only [memTyD6, Equiv.Corr.tyD5, Bool.and_eq_true] at h ⊢; exact memTyD6_tyD5 t h.2
  | .DTYPE_Struct false ts, h => by
    simp only [memTyD6, Equiv.Corr.tyD5, Bool.and_eq_true] at h ⊢; exact memTyD6L_tyD5L ts h.2
  | .DTYPE_Struct true _, h => by simp [memTyD6] at h
theorem memTyD6L_tyD5L : (ts : List dtyp) → memTyD6L ts = true → Equiv.Corr.tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyD6L, Equiv.Corr.tyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD6_tyD5 t h.1, memTyD6L_tyD5L ts h.2⟩
end

omit [LLVM2Lean.IR.Who] in
mutual
/-- A pointer leaf (`F6.ptrLeaves`) is a `PtrIn` of the value. -/
theorem ptrIn_of_mem_ptrLeaves : (v : dvalue) → ∀ {q : Equiv.Bridge.VPtr},
    q ∈ Equiv.Whole.F6.ptrLeaves v → PtrIn q v
  | .DVALUE_Base b, q, h => by
    cases b <;> simp [Equiv.Whole.F6.ptrLeaves] at h
    subst h; exact .base
  | .DVALUE_Struct _ fs, q, h => by
    obtain ⟨u, hu, hq⟩ := ptrIn_of_mem_ptrLeavesL fs (by simpa [Equiv.Whole.F6.ptrLeaves] using h)
    exact .struct hu hq
  | .DVALUE_Array _ es, q, h => by
    obtain ⟨u, hu, hq⟩ := ptrIn_of_mem_ptrLeavesL es (by simpa [Equiv.Whole.F6.ptrLeaves] using h)
    exact .array hu hq
theorem ptrIn_of_mem_ptrLeavesL : (vs : List dvalue) → ∀ {q : Equiv.Bridge.VPtr},
    q ∈ Equiv.Whole.F6.ptrLeaves.ptrLeavesL vs → ∃ u ∈ vs, PtrIn q u
  | [], _, h => by simp [Equiv.Whole.F6.ptrLeaves.ptrLeavesL] at h
  | v :: vs, q, h => by
    simp only [Equiv.Whole.F6.ptrLeaves.ptrLeavesL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨v, by simp, ptrIn_of_mem_ptrLeaves v h⟩
    · obtain ⟨u, hu, hq⟩ := ptrIn_of_mem_ptrLeavesL vs h
      exact ⟨u, by simp [hu], hq⟩
end

/-- **The stored operand of an F6 `store`** (the value half of `OpdF5.opd_sim5` at F6, without
`LocalsLive4`): a local (related by `EnvRel`), a `ptr` constant (`AddrOpdF6.addr_opd6`, whose
liveness premise is vacuous on a constant), or a pointer-free F5 constant (`OpdF5.opd_sim5_pf`) has
a Vellvm value (`atomVal5`) and an LLVM2Lean value (`EvalsTo`) that are related. An aggregate
constant with a `ptr` leaf is not covered (`hk`). -/
theorem opd_val6 {μ : MemMap} {m : LLVM2Lean.IR.Module} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    {l : Vellvm.Semantics.Handlers.local_env} {ρ : LLVM2Lean.IR.Env} {s : LLVM2Lean.IR.St}
    {dt : dtyp} {v : exp dtyp} {vo : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty} (o : FVM.Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt v vo)
    (ha : Equiv.Corr.atomD5 gl v = true) (hd : memTyD6 dt = true)
    (hk : Equiv.Corr.isLocalD v = true ∨ dt = .DTYPE_Base .DTYPE_Pointer ∨ Equiv.Corr.ptrFreeD dt = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ vo t = .ok ())
    {ex : Option local_id} (hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem ex l ρ) (hxv : NotArgv ex v)
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s) (hgo : GlobalOpd m v) :
    ∃ (dv : dvalue) (w : LLVM2Lean.IR.Val), atomVal5 l genv (some dt) v = some dv ∧
      EvalsTo ρ vo o s w ∧ ValRel μ.ι dt dv w ∧ (∀ q, PtrIn q dv → q.2 ≠ none) ∧
      Equiv.Whole.RelF3.valNoprov w = false := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    refine ⟨dv, w, by simp [atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl],
      EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv, (fun q hq => ?_),
      hL.2 w (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ))⟩
    rcases hL.1 x dv hl (fun h => hxv x h rfl) q hq with
      ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ | h
    all_goals simp_all
  | const hK =>
    have hN := hL.2
    rcases hk with hk | rfl | hpf
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hk
    · cases ht
      obtain ⟨a, w, h1, h2, h3⟩ := Equiv.Sim.AddrOpdF6.addr_opd6 (ex := none) o hE (.const hK)
        (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 (.const (sc := sc) hK) ha)
        (fun _ _ he => by subst he; cases hK) hN (fun _ h => by cases h) hG hgo hc
      refine ⟨a, .ptr w, Equiv.Sim.OpdF5.atomVal5_of_atomVal4 h1, h2, ?_⟩
      rcases h3 with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, -⟩
      · exact ⟨ValRel.poison _ (.ptr 0) rfl, (fun _ h => by cases h), rfl⟩
      · exact ⟨.ptr _ _ (.nullBlock addr), (fun _ h => by cases h; simp [Equiv.Ops.vptr]), rfl⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb), (fun _ h => by cases h; simp [Equiv.Ops.vptr]), rfl⟩
    · obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv)
        (gl := gl) hE (.const (sc := sc) hK) (by simp [Equiv.Corr.tatomD5, memTyD6_tyD5 _ hd, ha]) hpf ht hc
      exact ⟨dv, w, h1, EvalsTo.of_pure h2, h3,
        (fun q hq => ((noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)).1 q hq).elim),
        (noPtr_of_valRel h3 ht (tyNoPtr_of_ptrFree ht hpf)).2⟩

end Block

/-! ## 2b. F6's locals invariant at the instruction level -/

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6 {μ : MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6 h

/-! ### The facts of an F6 `load` (`FragmentX.instrF3 6` after lowering) -/

section LoadFacts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env
mutual
theorem memTyD6_ft : (t : typ) → memTyOk 6 t = true → memTyD6 (τ t) = true
  | t, h => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hn, hw⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]; exact hw
    · rw [Equiv.Corr.typ_to_dtyp_VecI]; simp [memTyD6, hn, hw]
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]; simp only [memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD6_ft u hu⟩
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [memTyD6, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
        List.map_eq_nil_iff]
      exact ⟨hne, memTyD6L_ft ts hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memTyD6L_ft : (ts : List typ) → memTyOkL 6 ts = true → memTyD6L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, memTyD6L, Bool.and_eq_true]
    exact ⟨memTyD6_ft t h.1, memTyD6L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end
end Env

/-- **The facts of an F6 `load`** in a block of `lower p`: an F6 memory type, an F5 atom at its
address, access annotations, a positive store size (`FactsF6.storeSize_pos6`). -/
theorem load_facts6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {dt pt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md}
    (hi : ((IId x, INSTR_Load dt (pt, e) anns), md) ∈ b.blk_code) :
    memTyD6 dt = true ∧ Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true ∧
      Equiv.Corr.accessAnnOkD anns = true ∧
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  obtain ⟨ha, id0, i0, hx, he⟩ := Equiv.Corr.FactsF6.instrX6_of_mem hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  rcases id0 with _ | _ <;> cases i0 <;> simp [resolve_instr, tfmap] at he
  all_goals first
    | (simp [instrX, instrOk, instrF3] at hx; done)
    | skip
  rename_i t0 pp anns0
  rcases pp with ⟨pt0, p0⟩
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := he
  simp only [instrX, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · simp [instrOk] at h
  · simp at h
  simp only [instrF3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨h1, -⟩, h3⟩, h4⟩⟩ := h
  refine ⟨memTyD6_ft _ t0 h1, Equiv.Corr.LowerF5.atomD5_ft _ _ p0 (Equiv.Corr.FactsF6.atomX_six _ _ h3), ?_⟩
  exact ⟨by simpa [tfmap] using Equiv.Corr.LowerF3.accessAnnOk_ft _ anns0 h4,
    Equiv.Corr.FactsF6.storeSize_pos6 _ t0 h1⟩
/-- The facts of `InF6` at a `store` of `lower p` (`load_facts6` for `store`): F6's memory type, the
stored value and the address are F5 atoms, the alignment annotations are accepted, and the store size
is positive. -/
theorem store_facts6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {n : int_ast} {dt pt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md}
    (hi : ((IVoid n, INSTR_Store (dt, v) (pt, e) anns), md) ∈ b.blk_code) :
    memTyD6 dt = true ∧ Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) v = true ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true ∧
      Equiv.Corr.accessAnnOkD anns = true ∧
      0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat := by
  obtain ⟨ha, id0, i0, hx, he⟩ := Equiv.Corr.FactsF6.instrX6_of_mem hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  rcases id0 with _ | _ <;> cases i0 <;> simp [resolve_instr, tfmap] at he
  all_goals first
    | (simp [instrX, instrOk, instrF3] at hx; done)
    | skip
  rename_i vv pp anns0
  rcases vv with ⟨t0, v0⟩
  rcases pp with ⟨pt0, p0⟩
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := he
  simp only [instrX, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · simp [instrOk] at h
  · simp at h
  simp only [instrF3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, ⟨⟨⟨⟨h1, h2⟩, -⟩, h3⟩, h4⟩⟩ := h
  refine ⟨memTyD6_ft _ t0 h1, Equiv.Corr.LowerF5.atomD5_ft _ _ v0 (Equiv.Corr.FactsF6.atomX_six _ _ h2),
    Equiv.Corr.LowerF5.atomD5_ft _ _ p0 (Equiv.Corr.FactsF6.atomX_six _ _ h3), ?_⟩
  exact ⟨by simpa [tfmap] using Equiv.Corr.LowerF3.accessAnnOk_ft _ anns0 h4,
    Equiv.Corr.FactsF6.storeSize_pos6 _ t0 h1⟩
end LoadFacts

/-! ### `pre`'s per-position facts from `¬ Bad6` -/

/-- **A scalar loaded value carries no pointer** (`int`/`float`/`double`/poison at a non-`ptr` base
type): no `PtrIn`, no allocation id, no `noprov` leaf. `loadSim6`'s `post` facts at such a load. -/
theorem scalar_val_facts {ι : Equiv.Bridge.PtrMap} {dt : dtyp} {v : dvalue} {w : LLVM2Lean.IR.Val}
    (hv : Equiv.Bridge.ValRel ι dt v w) (hb : ∃ dtb, dt = .DTYPE_Base dtb ∧ dtb ≠ .DTYPE_Pointer) :
    (∀ q, ¬ Equiv.Sim.InstrF3.PtrIn q v) ∧ Equiv.Whole.RelF3.dvAids v = [] ∧
      Equiv.Whole.RelF3.valNoprov w = false := by
  obtain ⟨dtb, rfl, hnp⟩ := hb
  cases hv with
  | int => exact ⟨(fun q h => by cases h), rfl, rfl⟩
  | float => exact ⟨(fun q h => by cases h), rfl, rfl⟩
  | double => exact ⟨(fun q h => by cases h), rfl, rfl⟩
  | ptr => exact absurd rfl hnp
  | none => exact ⟨(fun q h => by cases h), rfl, rfl⟩
  | poison _ t ht =>
    refine ⟨(fun q h => by cases h), rfl, ?_⟩
    cases dtb <;> simp [Equiv.Bridge.toTy?] at ht <;> (try obtain ⟨_, -, rfl⟩ := ht) <;> (try subst ht) <;>
      rfl

/-- **`¬ BadPtrMix` at a reached `load` gives `PtrLeavesOne`** at the address it evaluates to
(`F6.badPtrMix_iff`: every `ptr` leaf's eight readable bytes are one pointer's). -/
theorem ptrLeavesOne_of_not_badPtrMix {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos}
    {x0 : raw_id} {dt : dtyp} {e : exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp} {addr : Z} {pr : Option (List N)}
    (hc : x.top.code = ((IId x0, INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md) :: cc)
    (hv : Equiv.Whole.RunHypF3.EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e x.st
      (Equiv.Ops.vptr (addr, pr)))
    (hB : ¬ Equiv.Whole.F6.BadPtrMix F x) :
    PtrLeavesOne x.st.1 dt addr := by
  intro o ho bs hbs
  exact Classical.byContradiction fun h1 => hB ((Equiv.Whole.F6.badPtrMix_iff F x).2
    ⟨bs, ⟨x0, dt, _, e, anns, md, cc, (addr, pr), o, hc, hv, ho, hbs⟩, h1⟩)

/-- **A stored operand of F6 passes `opdPtrOkD`** (`InF6 ⇒ ptrConstOkD`): it is a
`ptr`, a local, or a pointer-free constant with no pointer leaf. So an aggregate constant with a
`ptr` leaf (`{ptr @g, i32 0}`, a `zeroinitializer` at such a type) is never stored. -/
theorem store_opdPtrOk6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {n : int_ast} {dt pt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md}
    (hi : ((IVoid n, INSTR_Store (dt, v) (pt, e) anns), md) ∈ b.blk_code) :
    Equiv.Corr.isLocalD v = true ∨ dt = .DTYPE_Base .DTYPE_Pointer ∨ Equiv.Corr.ptrFreeD dt = true := by
  have h := List.all_eq_true.1 (Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hd) b hb
  simp only [Equiv.Corr.ptrConstOkD, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.2 _ hi
  simp only [Equiv.Corr.instrOpdsD, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp] at h1
  have h2 := h1.1
  simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at h2
  rcases h2 with (h2 | h2) | h2
  · refine .inr (.inl ?_)
    unfold Equiv.Corr.ptrD at h2; split at h2 <;> simp_all
  · exact .inl h2
  · exact .inr (.inr h2.1)

/-! ### Scope of `store_opdPtrOk6`

`store_opdPtrOk6` adds no premise: `InF6`'s existing F3+ clause `ptrConstOk`
already excludes every operand that is an aggregate constant with a pointer leaf, stores
included. On whole programs: `FragmentXExamples.not_inF6fr_aggPtrCall` (the mutation
`data/ptr-const/agg_ptr_call.ll`; its control `agg_int_call.ll` is in F3). On the stored
operand itself, the three instances below: `{ptr null, i32 0}` and `zeroinitializer` at
`{ptr, i32}` fail `opdPtrOkD`, so a definition storing them is not `ptrConstOkD` and its program
is not in F6; `zeroinitializer` at `{i32}` passes. -/

theorem opdPtrOkD_aggPtr_struct :
    Equiv.Corr.opdPtrOkD (.DTYPE_Struct false [.DTYPE_Base .DTYPE_Pointer, .DTYPE_Base (.DTYPE_I 32)],
      EXP_Struct [(.DTYPE_Base .DTYPE_Pointer, EXP_Null),
        (.DTYPE_Base (.DTYPE_I 32), EXP_Zero_initializer)]) = false := by decide

theorem opdPtrOkD_aggPtr_zeroinit :
    Equiv.Corr.opdPtrOkD (.DTYPE_Struct false [.DTYPE_Base .DTYPE_Pointer, .DTYPE_Base (.DTYPE_I 32)],
      EXP_Zero_initializer) = false := by decide

theorem opdPtrOkD_aggInt_zeroinit :
    Equiv.Corr.opdPtrOkD (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32)], EXP_Zero_initializer) = true := by
  decide

/-! ## 3. The class lemmas -/

/-! ### The bytes a `store` writes -/

/-- A pointer whose allocation id is `aid` is `(addr, some [aid])`. -/
theorem vptr_aid?_some {pp : Equiv.Bridge.VPtr} {aid : N} (h : Equiv.Bridge.VPtr.aid? pp = some aid) : pp.2 = some [aid] := by
  obtain ⟨a, pr⟩ := pp
  unfold Equiv.Bridge.VPtr.aid? at h
  split at h <;> simp_all

/-- Each byte of a `BytesRel`-related list is `ByteRel`-related to some byte. -/
theorem byteRel_of_mem {ι : Equiv.Bridge.PtrMap} : ∀ {vbs : List Vellvm.Semantics.MemoryBytes.memory_byte}
    {bs : List LLVM2Lean.IR.Byte}, Equiv.Ops.BytesRel ι vbs bs → ∀ mb ∈ vbs, ∃ lb, Equiv.Bridge.ByteRel ι mb lb
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hb hr, mb, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, hb⟩
    · exact byteRel_of_mem hr mb hm

/-- **An allocation id of a related byte is a pointer byte's** (a mixed byte related to LLVM2Lean
bits has no pointer bit, `EntryConjF4.mbitAids_of_bitRel`). -/
theorem mbAids_ptr {ι : Equiv.Bridge.PtrMap} {mb : Vellvm.Semantics.MemoryBytes.memory_byte}
    {lb : LLVM2Lean.IR.Byte} (h : Equiv.Bridge.ByteRel ι mb lb) {aid : N}
    (ha : aid ∈ Equiv.Whole.GlueF4.mbAids mb) :
    ∃ pp idx, mb = .BYTE_Pointer pp idx ∧ Equiv.Bridge.VPtr.aid? pp = some aid := by
  cases h with
  | int x => simp [Equiv.Whole.GlueF4.mbAids] at ha
  | frag p q i hi _ => exact ⟨p, i, rfl, by simpa [Equiv.Whole.GlueF4.mbAids] using ha⟩
  | noprov p a res sole i _ _ => exact ⟨p, i, rfl, by simpa [Equiv.Whole.GlueF4.mbAids] using ha⟩
  | mixed bits v pm _ hb =>
    have h0 : Equiv.Whole.GlueF4.mbAids (.BYTE_Mixed bits) = [] :=
      Equiv.Whole.EntryConjF4.mbitAids_of_bitRel bits v pm hb
    rw [h0] at ha; cases ha

/-- **No operand of a reachable head evaluates to a value with an `argv` aid**: the conclusion of
`ArgvSealedF6.argvSealed_opd` at `F`, stated here so that `storeSim6` takes it as a named premise.
Its discharge
is `fun x i c op v hx hcode ho he => ArgvSealedF6.argvSealed_opd hC hp hS0 hW hx hcode ho he`. -/
def ArgvSealedOpd (p : Equiv.Fragment.Prog) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) : Prop :=
  ∀ (x : Equiv.Whole.RunHypF3.VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
    (op : dtyp × exp dtyp) (v : dvalue),
    Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → op ∈ Equiv.Corr.instrOpdsD i.1.2 →
    Equiv.Whole.RunHypF3.EvalTo F (some op.1) op.2 x.st v →
    ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ¬ Equiv.Whole.RelF6.ArgvAid k

section
variable (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue)
  (o : FVM.Orc)

/-- **The per-instruction simulation of a `store`** (`cls6 = store`; `InstrF5Mem.store_sim5A` at
`MemF6`, through `store_core6`). -/
theorem storeSim6 (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p) (hAS : ArgvSealedOpd p F)
    (hSF : Equiv.Sim.InstrF6Store.SerFragFacing) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => Equiv.Whole.WalkStepF6.cls6 i.1.2 = .store) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  cases hI with
  | store ht hann hvo hO hal =>
    rename_i n dt v e anns t vo pL a
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hRq : Equiv.Whole.F6.Rq6 x = [] := by
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.GlueF4.headMalloc]
    rw [hRq]
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.store (n := n) (md := md) ht hann hvo hO hal)
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hA : s.accessFree = true := hFL.2.2.2.2.2.1
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : Equiv.Whole.WalkOkF6.LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (Equiv.Sim.VInstr.locals st) ρ := by
      have := localsLive6_of_liveF6 hinv.1; rwa [hst] at this
    have hMx : MemF6 μ x.st.1 s.mem := by rw [hst]; exact hMF
    have hD : ¬ Equiv.Whole.F6.BadDangling F x := fun h => hB (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    have hLe : ∀ y (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local y) →
        Maps.lookup y (Equiv.Sim.VInstr.locals st) = some (DVALUE_Base (DVALUE_Pointer q)) →
        Equiv.Corr.argvOf d ≠ some y → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem q := by
      intro y q he hv hex
      have ho : ((DTYPE_Base DTYPE_Pointer : dtyp), e) ∈ Equiv.Whole.F6.headAccessOps x := by
        simp [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess, hcode,
          Equiv.Whole.GlueF4.headMemIntr]
      exact Equiv.Whole.RelF6.livePtr4_access_memF6 hinv.1 hMx hD ho he (by rw [hst]; exact hv) hex
    have hxa : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) e := by
      refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
      simp [Equiv.Corr.instrMentionsD] at this
      exact this.2
    letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    obtain ⟨-, -, hA5, -, hn⟩ := store_facts6 hp hdm hbm him
    have hF : memTyD6 dt = true ∧ Equiv.Sim.LocalsLive4.atomD4 e = true ∧
        Equiv.Corr.accessAnnOkD anns = true ∧ Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
      obtain ⟨h1, -, h2, h3, -⟩ := store_facts6 hp hdm hbm him
      refine ⟨h1, Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO h2, h3, ?_⟩
      cases e
      case EXP_Ident i =>
        cases i
        case ID_Global g =>
          exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h2)
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    have hnex : ¬ Equiv.Sim.LocalsLive4.ExcusedRest4 genv μ s.mem (Equiv.Sim.VInstr.locals st)
        ((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md) := by
      -- an excused head is `Bad4` at `x` (`ExcusedF6.store_excused_bad4`), so `Bad6`
      intro hE
      refine hB (.inl (Equiv.Whole.ExcusedF6.store_excused_bad4 hcode hn hF.2.2.1 hMx hinv hD hxa hC hGL ?_
        (by rw [hst]; exact hFV.2.1) hGLog hLG hCG (by rw [hst]; exact hE)))
      intro g hg; subst hg
      simpa [Equiv.Corr.atomD5] using hA5
    cases hIm with
    | store ht' hann' hvo' hO' hal' =>
    obtain ⟨-, hv5, -, -, -⟩ := store_facts6 hp hdm hbm him
    have hwf := Equiv.Sim.Instr.Inst.wf_ok hw
    have hcv : LLVM2Lean.IR.Opd.check m _ vo t = .ok () :=
      hwf.1 (vo, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hgv : Equiv.Sim.InstrF4Mem.GlobalOpd m v := by
      cases v
      case EXP_Ident i =>
        cases i
        case ID_Global g =>
          exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using hv5)
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    have hxv : Equiv.Sim.InstrF3.NotArgv (Equiv.Corr.argvOf d) v := by
      refine Equiv.Sim.InstrF3.NotArgv.of_not_mentions fun y hy => ?_
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
      simp [Equiv.Corr.instrMentionsD] at this
      exact this.1
    -- `¬ F6.BadStoreRange`: every pointer leaf of the stored value is in `[0, 2^64)`
    have hrange : ∀ dv, Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals st) genv (some dt) v = some dv →
        ∀ q ∈ Equiv.Whole.F6.ptrLeaves dv, Equiv.Bridge.InRange64 q := by
      intro dv hdv q hq
      refine Classical.byContradiction fun hr => ?_
      refine hB (.inr (.inr (.inl ⟨_, dt, v, _, anns, md, c, dv, q, hcode, ?_, hq, hr⟩)))
      rw [hst]
      exact fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ (by rw [hFV.2.1]; exact hdv)
    -- `InF6`'s `opdPtrOkD`: no aggregate constant with a `ptr` leaf is stored
    have hk := store_opdPtrOk6 hp hdm hbm him
    obtain ⟨dv0, w0, hdv0, hev0, hrel0, hprov0, hnp0⟩ := opd_val6 o hE hvo' hv5 hF.1 hk ht' hcv hL hxv hGL hgv
    refine store_sim6A {} cl.f cl.fn lb o genv _ hE ht' hO' hal' hF.1 hF.2.1 hF.2.2.1 hw hL hLe hxa hGL
      hF.2.2.2 hMF hA hfr hnex ⟨dv0, w0, hdv0, hev0, hrel0, hnp0⟩ hSF ?pre ?side
    case pre =>
      intro addr aid b base dv hae hb hdv
      rw [hdv0] at hdv; cases hdv
      refine ⟨hrange _ hdv0, fun q hq => hprov0 q (ptrIn_of_mem_ptrLeaves _ hq), ?_⟩
      -- `¬ ArgvAid aid`: the address operand's value carries no `argv` aid (`hAS`, `ArgvSealedF6`)
      have hev : Equiv.Whole.RunHypF3.EvalTo F (some (.DTYPE_Base .DTYPE_Pointer)) e x.st
          (Equiv.Ops.vptr (addr, some [aid])) :=
        fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ (by
          rw [hst, hFV.2.1]; exact Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hae)
      exact hAS x _ c ((.DTYPE_Base .DTYPE_Pointer : dtyp), e) _ hR hcode (by simp [Equiv.Corr.instrOpdsD]) hev aid
        (by simp [Equiv.Whole.RelF3.dvAids, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?])
    case side =>
      -- `StepSide6` after the store: no alloca, the locals are kept, a new byte's aids are the stored
      -- value's (`LeafConcl4`, by `atomAids5`), and the roots are kept (`RecKeep4`, no new slot)
      intro σ' m' av dv hav hdv hR hk
      rw [hdv0] at hdv; cases hdv
      have hgl : Equiv.Sim.VInstr.globals x.st = genv := by rw [hst]; exact hFV.2.1
      have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x hgl
      have hav5 : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st)
          (some dt) v = some dv0 := by
        rw [hgl, hst]; exact hdv0
      have hev := Equiv.Sim.OpdF5.VRun_atom5 (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) dvalue) (some dt) v
        ITree.Ret x.st dv0 hav5
      simp only [Equiv.Sim.VInstr.VRunner, ITree.bind_ret_r, Equiv.Sim.VInstr.VRun_ret] at hev
      have hnm : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y v = false := by
        intro y hy
        have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this.1
      have horig : ∀ aid ∈ Equiv.Whole.RelF3.dvAids dv0,
          (∃ y u, Maps.lookup y (Equiv.Sim.VInstr.locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
          (Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid).isSome = true ∨
          (x.log aid).isSome = true := by
        intro aid ha
        rcases Equiv.Whole.WalkLeafF5.atomAids5 (mcfg_ctx F) (Equiv.Corr.lower p) x hgp dt v hv5 x.st dv0
          hev aid ha with ⟨y, u, hl, hm, hu⟩ | hg
        · refine .inl ⟨y, u, hl, fun hy => ?_, hu⟩
          have := hnm y hy
          simp only at hm
          rw [this] at hm; cases hm
        · exact .inr (.inl hg)
      have hclean : Equiv.Sim.InstrF6Store.CleanP (fun pp : Equiv.Bridge.VPtr => ∀ aid, Equiv.Bridge.VPtr.aid? pp = some aid →
          (∃ y u, Maps.lookup y (Equiv.Sim.VInstr.locals x.st) = some u ∧ Equiv.Corr.argvOf d ≠ some y ∧
            aid ∈ Equiv.Whole.RelF3.dvAids u) ∨
          (Equiv.Whole.GlueF4.globalLogE (Equiv.Corr.lower p) x aid).isSome = true ∨
          (x.log aid).isSome = true) dv0 :=
        ⟨Equiv.Sim.InstrF6Store.noBV_of_valRel hrel0, fun a ha aid haid =>
          horig aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs (vptr_aid?_some haid)
            (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn (ptrIn_of_mem_ptrLeaves _ ha)))⟩
      obtain ⟨hty, -, hlo, hbv, hstor⟩ := good6_of ht' hF.1
      obtain ⟨vbs, c', hser, -, hbr⟩ := Equiv.Ops.ser_ok μ.ι hrel0 _ hty hlo hbv hstor []
      have hdvb : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt dv0 none = .raise_ret vbs := by
        simp only [Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes]
        rw [hser]
        show Vellvm.Semantics.EOU.EOU.raise_ret _ = _
        simp only [List.append_nil]; rw [List.reverseAux_eq, List.reverse_reverse, List.append_nil]
      have hPB := Equiv.Sim.InstrF6Store.ser_ptrs hclean hdvb
      obtain ⟨bs, hbs, hkept⟩ := Equiv.Whole.RelF4.store_kept _ dt av dv0 hR
      rw [hdvb] at hbs; cases hbs
      refine ⟨fun y t0 anns0 h => by simp at h, fun y _ => by rw [hst], fun log' hlog => ?_, ?_⟩
      · have hl' : log' = x.log := hlog
        subst hl'
        refine Equiv.Whole.RelF4.leafConcl4_of_locals _ x _ _ _ (by simp [hst]) fun z mb aid0 hr => ?_
        rcases hkept z _ hr with h | h
        · left; rw [hst]; exact h
        · right
          intro aid ha
          obtain ⟨lb, hlb⟩ := byteRel_of_mem hbr mb h
          obtain ⟨pp, idx, rfl, hpp⟩ := mbAids_ptr hlb ha
          exact hPB _ h pp idx rfl aid hpp
      · rw [Equiv.Whole.RootsF4Walk.codeSlots_snoc]
        have hRt' : Equiv.Whole.RelF4.RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre)
            (Equiv.Sim.VInstr.locals st) ρ (s.setMem m') :=
          fun y hy v0 q0 hv0 hq0 => Equiv.Whole.RootsF4Walk.rootVal_keep (s := s) (s' := s.setMem m') (Equiv.Bridge.MemMap.Le.refl _) hk rfl
            (hRt y hy v0 q0 hv0 hq0)
        exact Equiv.Whole.RelF4.rootsF4_push_nonptr hRt' (fun q h => by cases h)
          (fun i => by simp [Equiv.Corr.slotOf]) rfl rfl
  | op h => rename_i e _; cases e <;> simp [Equiv.Whole.WalkStepF6.cls6] at hP <;> (try split at hP) <;> simp_all
  | call _ => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | alloca => simp [Equiv.Whole.WalkStepF6.cls6] at hP
  | load => simp [Equiv.Whole.WalkStepF6.cls6] at hP

/-- **`StoreStep6`** (module docstring: route and premises). -/
theorem storeStep6 (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m) (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hAS : ArgvSealedOpd p F)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hSF : Equiv.Sim.InstrF6Store.SerFragFacing) :
    StoreStep6 p ws m F genv o :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_sim p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (storeSim6 p ws m F genv o hC hc hp hrun hAS hSF)

end

end Equiv.Sim.InstrF6Mem

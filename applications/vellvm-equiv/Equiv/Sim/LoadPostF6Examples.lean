import Equiv.Sim.LoadPostF6
import Equiv.Ops.MemLoadExamples

/-!
# Rule 6 for `LoadPostF6.loadPost_livePtr6`

`loadPost_livePtr6` reads only `InvF6`'s 7th conjunct, `MemPtrsLive6`; its body is
`loadPost_livePtr6_mp`, stated at that conjunct, so the examples are at `loadPost_livePtr6_mp`.

The pair is `MemLoadExamples`' `store ptr p, q; load ptr q` (`ptrV` / `ptrL 0 0`): `p = alloca i32` is
allocation 1 at Vellvm address 4 (LLVM2Lean block 1, a stack block), `q = alloca ptr` is allocation 2
at address 8 (block 2), and `q`'s eight bytes hold `p`'s pointer `(4, some [1])`. The Vellvm
position is any `x0` with that memory (`posP`) and the log `logP` of the two `alloca`s.
* **Instance** `memPtrsLive6_ptrP`: `MemPtrsLive6 μP (posP x0 logP) (ptrL 0 0)`. Every byte of the
  memory is `p`'s `i32` slot (no pointer) or a fragment of `(4, some [1])`, whose allocation is a
  logged, visible, writable stack block (`AdmAid6`'s stack disjunct).
* **Instance** `loadPost_ptrP`: `load ptr q` (`MemLoadExamples.ldP`) returns a value with a pointer
  leaf, and `loadPost_livePtr6_mp` applies: every leaf is `LivePtr6` (here `StackPtr6`).
* **Mutation** `not_memPtrsLive6_unlogged` ((L1)): the same
  memory with an empty log. `p`'s allocation is then neither global/const, nor heap, nor logged, so
  `MemPtrsLive6` fails.
* **Mutation** `loadPost_unmapped_fails`: the map `μN` without allocation 1 (`q` still mapped). The
  load's own premises (`hι` at allocation 2, `hr`) hold, but the loaded leaf `(4, some [1])` is not
  `LivePtr6`, so the conclusion fails; `MemPtrsLive6` fails too (`not_memPtrsLive6_unmapped`). The
  invariant premise cannot be dropped.
-/

namespace Equiv.Sim.LoadPostF6Examples

open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM read_byte_raw_mem memory)
open Vellvm.Semantics.LLVMEvents (Load)
open Equiv.Bridge (MemMap VPtr PtrMap)
open Equiv.Bridge.MemExamples (final)
open Equiv.Ops (memV runMemE vptr blockPtr)
open Equiv.Ops.LoadExamples (ptrV ptrL μP tabP sizeP ldP strict_val)
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs MemPtrsLive6 MemPtrsByte6 AdmAid6 not_admAid6_unmapped)
open Equiv.Whole.GlueF4 (mbAids)
open Equiv.Whole.WalkOkF6 (LivePtr6 StackPtr6)
open Equiv.Sim.InstrF3 (PtrIn)
open LLVM2Lean.IR (Mem BlockMeta)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The position and the facts about the pair -/

/-- `x0` with Vellvm's state after `store ptr p, q` (`final ptrV`) and the log `L`. -/
def posP (x0 : VPos) (L : N → Option LogE) : VPos :=
  ⟨x0.top, x0.callers, (final ptrV, x0.st.2), L⟩

/-- The log of the two `alloca`s: allocation 1 (`i32`, at 4) and allocation 2 (`ptr`, at 8). -/
def logP : N → Option LogE := fun aid =>
  if aid = N.ofNat 1 then some ⟨Z.ofInt 4, 4, 4⟩ else if aid = N.ofNat 2 then some ⟨Z.ofInt 8, 8, 8⟩
  else none

/-- `μP` without allocation 1: only `q`'s allocation 2 is mapped (to block 2, base 8). -/
def μN : MemMap := MemMap.ofList [(N.ofNat 2, 2, Z.ofInt 8)] [(N.ofNat 2, 8)] []

/-- Every byte of Vellvm's memory carries only the pointer `(4, some [1])` and the allocation 1. -/
def ptrsOk (M : memory) : Bool :=
  (Vellvm.Utils.IntMaps.IM.elements M).all fun e =>
    (mbPtrs e.2.1).all (· == ((Z.ofInt 4, some [N.ofNat 1]) : VPtr)) && (mbAids e.2.1).all (· == N.ofNat 1)

theorem ptrsOk_final : ptrsOk (memV (final ptrV)) = true := by decide +kernel

/-- A byte read from the memory carries only `(4, some [1])` and allocation 1. -/
theorem byte_ptrsOk {a : Z} {mb : memory_byte} {o : Option N}
    (hr : read_byte_raw_mem (memV (final ptrV)) a = some (mb, o)) :
    (∀ p ∈ mbPtrs mb, p = (Z.ofInt 4, some [N.ofNat 1])) ∧ ∀ aid ∈ mbAids mb, aid = N.ofNat 1 := by
  have hm : (a, (mb, o)) ∈ Vellvm.Utils.IntMaps.IM.elements (memV (final ptrV)) :=
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some
      (t := ((memV (final ptrV)) : Std.TreeMap Vellvm.Utils.IntMaps.IM.key _
        Vellvm.Utils.IntMaps.IM.cmp))).mpr hr
  have h := List.all_eq_true.1 ptrsOk_final _ hm
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h

theorem blockOf_μP1 : μP.ι.blockOf (N.ofNat 1) = some (1, Z.ofInt 4) := by decide +kernel
theorem blockOf_μP2 : μP.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8) := by decide +kernel
theorem blockOf_μN1 : μN.ι.blockOf (N.ofNat 1) = none := by decide +kernel
theorem blockOf_μN2 : μN.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8) := by decide +kernel

/-- Block 1 of `ptrL 0 0` (`p`'s slot) is an alive, visible, writable stack block. -/
theorem meta_ptrL1 : ∃ k, (ptrL 0 0).meta? 1 = some k ∧ k.kind = .stack ∧ k.hidden = false ∧
    k.readOnly = false := by
  have h : ((ptrL 0 0).meta? 1).map (fun k => (k.kind, k.hidden, k.readOnly)) =
      some (.stack, false, false) := by decide +kernel
  cases hk : (ptrL 0 0).meta? 1 with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨k, rfl, h.1, h.2.1, h.2.2⟩

/-- The only allocation of `μP` at block 1 is allocation 1. -/
theorem aid_of_blk1 {aid : N} {base : Z} (h : μP.ι.blockOf aid = some (1, base)) : aid = N.ofNat 1 := by
  simp only [μP, MemMap.ofList, PtrMap.ofList, tabP, List.find?] at h
  by_cases h1 : (N.ofNat 1 == aid) = true
  · exact (beq_iff_eq.1 h1).symm
  · by_cases h2 : (N.ofNat 2 == aid) = true
    · simp [h1, h2] at h
    · simp [h1, h2] at h

/-- `load ptr q`: Vellvm returns `(σ', v')`, a pointer related at `μP` to LLVM2Lean's pointer to
block 1 (`MemLoadExamples.ldP`). -/
theorem load_q : ∃ σ' v', runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer)
      (vptr (Z.ofInt 8, some [N.ofNat 2])))) (final ptrV) = .raise_ret (σ', v') ∧
    Equiv.Bridge.ValRel μP.ι (.DTYPE_Base .DTYPE_Pointer) v'
      (.ptr (.val ⟨1, 0, []⟩)) := by
  have h := ldP
  unfold Equiv.Ops.LoadExamples.LoadStrict at h
  rw [show LLVM2Lean.IR.Mem.loadU (ptrL 0 0) (.ptr 0) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8 =
      .ok (.ptr (.val ⟨1, 0, []⟩)) by decide +kernel] at h
  obtain ⟨⟨σ', v'⟩, hr, -, -, hv⟩ := strict_val h
  exact ⟨σ', v', hr, hv⟩

/-- The loaded value is a pointer `(a, some [1])`: its only leaf names allocation 1. -/
theorem load_q_leaf : ∃ σ' v', runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer)
      (vptr (Z.ofInt 8, some [N.ofNat 2])))) (final ptrV) = .raise_ret (σ', v') ∧
    (∃ q, PtrIn q v') ∧ ∀ q, PtrIn q v' → q.2 = some [N.ofNat 1] := by
  obtain ⟨σ', v', hr, hv⟩ := load_q
  generalize hw : LLVM2Lean.IR.Val.ptr (.val ⟨1, 0, []⟩) = w at hv
  cases hv with
  | ptr p q hp =>
    cases hp with
    | alloc a aid b base hb =>
      injection hw with hw; injection hw with hw; injection hw with hb1
      subst hb1
      obtain rfl := aid_of_blk1 hb
      exact ⟨σ', _, hr, ⟨_, .base⟩, fun q hq => by cases hq; rfl⟩
    | nullBlock a => injection hw with hw; injection hw with hw; injection hw with hb1; cases hb1
    | noprovNil a res sole => injection hw with hw; cases hw
    | noprovWild a res sole => injection hw with hw; cases hw
    | nullBlockWild a => injection hw with hw; injection hw with hw; injection hw with hb1; cases hb1
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht
    exact absurd hw (by decide +kernel)

/-! ## Instances -/

/-- **Instance**: `MemPtrsLive6` at the pair, with the log of the two `alloca`s. -/
theorem memPtrsLive6_ptrP (x0 : VPos) : MemPtrsLive6 μP (posP x0 logP) (ptrL 0 0) := by
  intro a mb o hr _
  obtain ⟨hp, ha⟩ := byte_ptrsOk hr
  obtain ⟨k, hk, hks, hkh, hkr⟩ := meta_ptrL1
  refine ⟨fun p hpm => .inl ⟨N.ofNat 1, by rw [hp p hpm]⟩, fun aid haid => ?_⟩
  obtain rfl := ha aid haid
  refine ⟨.inr (.inr ⟨⟨Z.ofInt 4, 4, 4⟩, 1, k, by simp [posP, logP], blockOf_μP1, hk, hkh, hkr, hks,
    fun _ => rfl⟩), fun ⟨b, r, k', hb, hk', hkd⟩ => ?_⟩
  rw [blockOf_μP1] at hb; cases hb
  rw [hk] at hk'; cases hk'
  rw [hks] at hkd
  rcases hkd with h | h <;> cases h

/-- **Instance of `loadPost_livePtr6_mp`**: at the pair, `load ptr q` (allocation 2, mapped)
returns a value with a pointer leaf, and every leaf is `LivePtr6`. -/
theorem loadPost_ptrP (x0 : VPos) : ∃ σ' v',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posP x0 logP).st.1 = .raise_ret (σ', v') ∧
    (∃ q, PtrIn q v') ∧ ∀ q, PtrIn q v' → LivePtr6 μP (ptrL 0 0) q := by
  obtain ⟨σ', v', hr, hq, -⟩ := load_q_leaf
  exact ⟨σ', v', hr, hq,
    Equiv.Sim.LoadPostF6.loadPost_livePtr6_mp (memPtrsLive6_ptrP x0) blockOf_μP2 hr⟩

/-! ## Mutations -/

/-- **Mutation ((L1), unlogged)**: the same memory with an empty log. The bytes of `q` point to
allocation 1, a stack block that is neither global/const, nor heap, nor logged, so `MemPtrsLive6`
fails. -/
theorem not_memPtrsLive6_unlogged (x0 : VPos) :
    ¬ MemPtrsLive6 μP (posP x0 fun _ => none) (ptrL 0 0) := by
  intro h
  -- byte 8 of Vellvm's memory: fragment 0 of `(4, some [1])` (`μP` has no Vellvm-only allocation)
  obtain ⟨o, ho⟩ := Equiv.Ops.LoadExamples.ptr_run 0 (by decide)
  have hB := h _ _ _ ho (fun k _ hv => absurd hv.1 (by simp [μP, MemMap.ofList]))
  rcases (hB.2 (N.ofNat 1) (by simp [mbAids, Equiv.Bridge.VPtr.aid?])).1 with
    ⟨b, r, k, hb, hk, hkd⟩ | ⟨b, r, k, fam, -, -, -, -, hlog⟩ | ⟨le, b, k, hlog, -⟩
  · obtain ⟨k1, hk1, hks, -⟩ := meta_ptrL1
    rw [blockOf_μP1] at hb; cases hb
    rw [hk1] at hk; cases hk
    rw [hks] at hkd; rcases hkd with h | h <;> cases h
  · cases hlog
  · cases hlog

/-- **Mutation (unmapped pointee)**: at `μN`, which maps `q` (allocation 2) but not `p`
(allocation 1), the load's own premises hold (`hι` at allocation 2 and `hr`), but the loaded leaf
`(_, some [1])` is not `LivePtr6`: `loadPost_livePtr6_mp`'s conclusion fails, so its `MemPtrsLive6`
premise cannot be dropped. -/
theorem loadPost_unmapped_fails (x0 : VPos) : ∃ σ' v',
    runMemE (handle_memoryM (Load (.DTYPE_Base .DTYPE_Pointer) (vptr (Z.ofInt 8, some [N.ofNat 2]))))
      (posP x0 logP).st.1 = .raise_ret (σ', v') ∧ μN.ι.blockOf (N.ofNat 2) = some (2, Z.ofInt 8) ∧
    ¬ ∀ q, PtrIn q v' → LivePtr6 μN (ptrL 0 0) q := by
  obtain ⟨σ', v', hr, ⟨q, hq⟩, h1⟩ := load_q_leaf
  refine ⟨σ', v', hr, blockOf_μN2, fun h => ?_⟩
  have hq1 := h1 q hq
  rcases h q hq with ⟨a, aid, b, base, k, rfl, hb, -⟩ | ⟨a, aid, b, base, k, fam, rfl, hb, -⟩ |
      ⟨a, aid, b, base, k, rfl, hb, -⟩ | hnil
  · cases hq1; rw [blockOf_μN1] at hb; cases hb
  · cases hq1; rw [blockOf_μN1] at hb; cases hb
  · cases hq1; rw [blockOf_μN1] at hb; cases hb
  · rw [hq1] at hnil; cases hnil

/-- With `μN`, `MemPtrsLive6` fails as well: allocation 1 is not admissible. -/
theorem not_memPtrsLive6_unmapped (x0 : VPos) : ¬ MemPtrsLive6 μN (posP x0 logP) (ptrL 0 0) := by
  intro h
  obtain ⟨o, ho⟩ := Equiv.Ops.LoadExamples.ptr_run 0 (by decide)
  have hB := h _ _ _ ho (fun k _ hv => absurd hv.1 (by simp [μN, MemMap.ofList]))
  exact not_admAid6_unmapped blockOf_μN1
    (hB.2 (N.ofNat 1) (by simp [mbAids, Equiv.Bridge.VPtr.aid?])).1

end Equiv.Sim.LoadPostF6Examples

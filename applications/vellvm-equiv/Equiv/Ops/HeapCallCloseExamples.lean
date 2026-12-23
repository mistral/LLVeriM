import LLVM2Lean
import Equiv.Ops.HeapCallClose
import Equiv.Ops.HeapCallSiteExamples

/-!
# `HeapCallClose` on `heapProg` (rule 6)

* Instances: at LLVM2Lean's entry state `s0` and after `malloc(16)` (`s1`), the activations are
  plain, block 1 (`q1`) is young for them, and `hff_of_plain`/`hcut_of_plain` give the premises
  `freeSite_run` took by `decide` in `free_site_inst`. `malloc_blk` names block 1 as the one
  `malloc16_ok` made.
* Mutation: with a live `nofree` activation of mark 2 (`s1nf`), block 1 is not young
  (`young_mut`), and the whole call of `@free` is UB (`HeapCallSiteExamples.free_site_mut_ub`).
* `free(null)`: `free_null_inst`, `call void @free(ptr null)` (declaration 1) at `s0` returns
  with the memory unchanged, and Vellvm's `free` of `(0, some [])` and of `(0, none)` keeps its
  state. Mutation: at a non-null address Vellvm's `free` of an unallocated root is UB
  (`free_nonnull_mut`), so the address-0 premise is what makes it a no-op.
* `PlainActs` mutation: an activation with `inaccmem := .read` is not plain (`plain_mut`), and
  `free`'s `hK` premise fails on it. Frame shape: `PlainFrame`/`YoungFrame` instances on `s1`.
* `LiveMarks`: it holds at `s0` (no activations), after entering a definition
  on top of `s1` (`liveMarks_enter`), and gives `malloc(16)`'s block `q1` young at `s0`
  (`nofreeYoung_malloc_live`). Mutation: an activation marked one past the block count breaks it
  (`live_mut`). This mutation is about `LiveMarks` alone; `young_mut` is a different failure
  (a block older than the activation), which `LiveMarks` does not exclude and the roots rule
  handles.
* F4's `malloc(0)` exclusion: `libArgsOk` rejects `malloc(i64 0)` and `malloc(i64 2^64)`, and accepts
  `malloc(i64 16)` and `malloc(i64 2^64 + 16)`.
-/

namespace Equiv.Ops.HeapCallCloseExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Ops.HeapCallExecExamples (s0 s1 q1 s1nf)
open Equiv.Ops.HeapCallSiteExamples (malloc16_ok)

local instance : Who := Who.main

theorem plain_s0 : PlainActs s0.acts := fun _ h => by cases h
theorem plain_s1 : PlainActs s1.acts := fun _ h => by cases h
theorem young_s1 : NofreeYoung s1.acts q1.blk := fun _ h => by cases h

/-- **Instance**: the block `malloc(16)` made at `s0` is block 1, `q1`'s. -/
theorem malloc_blk_inst : q1.blk = s0.mem.blocks.size :=
  malloc_blk (by decide) malloc16_ok

/-- **Instance**: `free(q1)`'s `hff` and `hcut` at `s1` from the invariants. -/
theorem free_hff_inst : (pushed {} s1).freeForbiddenVia q1.blk (some q1) = false :=
  hff_of_plain plain_s1 rfl young_s1 (some q1)

theorem free_hcut_inst : ∀ m : Mem, ((pushed {} s1).setMem m).extFreeCut? q1.blk = none :=
  hcut_of_plain plain_s1 {} q1.blk

/-- **Instance** with inert attributes on the call (`nounwind nosync`, as clang emits): `hff`
still holds. -/
theorem free_hff_inert :
    (pushed { nounwind := true, nosync := true } s1).freeForbiddenVia q1.blk (some q1) = false :=
  hff_of_plain plain_s1 rfl young_s1 (some q1)

/-- **Mutation** for `hnf`: a `nofree` call to `free` forbids freeing block 1, made before the call
(D-0023). -/
theorem free_hff_nofree_mut :
    (pushed { nofree := true } s1).freeForbiddenVia q1.blk (some q1) = true := by decide

/-- **Mutation**: a live `nofree` activation that began after block 1 was made: block 1 is not
young, and `hff` indeed fails (`HeapCallSiteExamples.free_site_hff_mut`). -/
theorem young_mut : ¬ NofreeYoung s1nf.acts q1.blk := by
  intro h
  have := h { nofree := true, mark := 2 } (List.Mem.head _) rfl
  exact absurd this (by decide)

/-- **Mutation** for `PlainActs`: an activation that may only read inaccessible memory is not
plain, and `hK` (`s.acts.all kindsFree`) fails. -/
theorem plain_mut : ¬ PlainActs [{ inaccmem := .read }] ∧
    ([{ inaccmem := .read }] : List Act).all (·.kindsFree) = false := by
  refine ⟨fun h => ?_, by decide⟩
  have := (h _ (List.Mem.head _)).2.2
  exact absurd this (by decide)

/-- **Frame-shape instance**: `s1` with an F4 definition's activation (`{}`'s, mark 1) on top is a
plain, young frame over `s1`. -/
theorem frame_inst :
    PlainFrame s1 (s1.setActs (({} : FnAttrs).act 1 :: s1.acts)) ∧
    YoungFrame s1 (s1.setActs (({} : FnAttrs).act 1 :: s1.acts)) q1.blk :=
  ⟨plainFrame_act {} 1 rfl rfl, ⟨_, rfl, fun h => by cases h⟩⟩

theorem null_addr_s0 : (PPtr.val Ptr.null).addr? s0.mem = some 0 := by decide +kernel

open Equiv.Ops.HeapCallSiteExamples (heapProg) in
/-- **Instance**: `call void @free(ptr null)` in `heapProg` at `s0`: it returns, the memory is
unchanged. -/
theorem free_null_inst (tys : List Ty) :
    ∃ s', (Module.call {} heapProg ⟨.decl 1, [.ptr (.val Ptr.null)], tys, {}⟩ : M Ret).run
        Orc.zero s0 = .ret [] (.ok (.ret .unit), s') ∧ s'.mem = s0.mem ∧ s'.acts = s0.acts :=
  let ⟨s', h1, h2, h3, _⟩ :=
    freeSite_null_run heapProg 1 (heapProg.decls[1]!) 0 tys {} Orc.zero s0 rfl
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    (by decide +kernel) (by decide) (by decide +kernel) null_addr_s0
  ⟨s', h1, h2, h3⟩

section V
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance**: Vellvm's `free` of null (with and without provenance) keeps the state. -/
theorem vfree_null_inst (vs : VState) :
    runMemE (handle_free [.DVALUE_Pointer ((0 : Z), some [])]) vs = .raise_ret (vs, ()) ∧
    runMemE (handle_free [.DVALUE_Pointer ((0 : Z), none)]) vs = .raise_ret (vs, ()) :=
  ⟨handle_free_zero vs 0 _ rfl, handle_free_zero vs 0 _ rfl⟩

/-- **Mutation**: at address 8 with an empty heap, Vellvm's `free` is UB, not a no-op. -/
theorem free_nonnull_mut (vs : VState) (hl : Vellvm.Utils.IntMaps.lookup (8 : Z) (heapV vs) = none) :
    ∃ e, runMemE (handle_free [.DVALUE_Pointer ((8 : Z), some [])]) vs = .raise_ub e :=
  runMemE_free_none vs 8 _ (by decide) hl
end V

open Equiv.FragX Vellvm.Syntax.LLVMAst in
/-- **`malloc(0)` is outside F4**: `libArgsOk` rejects it, and accepts `malloc(16)`. -/
theorem libArgs_malloc0 :
    libArgsOk [nm "malloc"] [] (nm "malloc")
      [EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D0 Decimal.uint.Nil)))] = false ∧
    libArgsOk [nm "malloc"] [] (nm "malloc")
      [EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))] = true := by
  constructor <;> decide +kernel

open Equiv.FragX Vellvm.Syntax.LLVMAst in
/-- **Mutation: `malloc(i64 2^64)` is outside F4**: the literal is positive
but wraps to 0 in `i64` on both sides, so it is `malloc(0)` (D-0004/D-0005). `libArgsOk` rejects it:
its clause reads the literal mod `2^64`. -/
theorem libArgs_malloc_wrap :
    libArgsOk [nm "malloc"] [] (nm "malloc")
      [EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos
        (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D4 (Decimal.uint.D4 (Decimal.uint.D6 (Decimal.uint.D7 (Decimal.uint.D4 (Decimal.uint.D4 (Decimal.uint.D0 (Decimal.uint.D7 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D0 (Decimal.uint.D9 (Decimal.uint.D5 (Decimal.uint.D5 (Decimal.uint.D1 (Decimal.uint.D6 (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))))))))))))))))))))] = false := by
  decide +kernel

open Equiv.FragX Vellvm.Syntax.LLVMAst in
/-- **Instance**: `malloc(i64 2^64 + 16)` is in F4 (`libArgsOk` accepts it). It wraps to `i64 16`
on both sides, so `nb = 16` (`FragX.malloc_lit_pos`). With `libArgs_malloc_wrap` this is the rule-6
pair for the clause's `mod 2^64`. -/
theorem libArgs_malloc_wide :
    libArgsOk [nm "malloc"] [] (nm "malloc")
      [EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos
        (Decimal.uint.D1 (Decimal.uint.D8 (Decimal.uint.D4 (Decimal.uint.D4 (Decimal.uint.D6 (Decimal.uint.D7 (Decimal.uint.D4 (Decimal.uint.D4 (Decimal.uint.D0 (Decimal.uint.D7 (Decimal.uint.D3 (Decimal.uint.D7 (Decimal.uint.D0 (Decimal.uint.D9 (Decimal.uint.D5 (Decimal.uint.D5 (Decimal.uint.D1 (Decimal.uint.D6 (Decimal.uint.D3 (Decimal.uint.D2 Decimal.uint.Nil))))))))))))))))))))))] = true := by
  decide +kernel

open Equiv.FragX in
/-- `hpos` for the wide instance: its `i64` value is 16. -/
example : (BitVec.ofInt 64 (2 ^ 64 + 16)).toNat = 16 := by decide

open Equiv.FragX in
/-- `malloc_lit_pos` at the wide instance. -/
example : 0 < (BitVec.ofInt 64 (2 ^ 64 + 16)).toNat := malloc_lit_pos (by decide)

/-! ## `LiveMarks` -/

/-- **Instance**: `LiveMarks` at the entry state (no activations yet). -/
theorem live_s0 : LiveMarks s0 := liveMarks_nil rfl

/-- **Instance**: entering any definition on top of `s1` keeps `LiveMarks`, and its frame is live. -/
theorem live_enter_inst (cfg : SemCfg) (f : FnId) :
    LiveMarks (enterSt cfg f {} s1) ∧ LiveFrame s1 (enterSt cfg f {} s1) :=
  ⟨liveMarks_enter cfg f {} (liveMarks_nil rfl), liveFrame_enter cfg f {} s1⟩

/-- **Instance**: `malloc(16)`'s block is young at `s0` from `LiveMarks` alone. -/
theorem young_live_inst : NofreeYoung s0.acts q1.blk :=
  nofreeYoung_malloc_live live_s0 (by decide) malloc16_ok

/-- **Mutation**: an activation marked one past the block count. -/
theorem live_mut : ¬ LiveMarks (s1.setActs [{ mark := s1.mem.blocks.size + 1 }]) := by
  intro h
  exact Nat.not_succ_le_self _ (h _ (List.Mem.head _))

end Equiv.Ops.HeapCallCloseExamples

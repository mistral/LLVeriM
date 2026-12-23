import Equiv.Sim.InstrF3
import Equiv.Ops.MemAllocaExamples

/-!
# `CodeKeep` on a real memory: `alloca` then `store`

Rule 6 for the memory conjuncts of `CodeKeep`.
`InstrF3KeepExamples.lean` covers the locals conjunct with the memory unchanged;
this file runs LLVM2Lean's own memory operations.

The memory is `MemAllocaExamples.mPre`: `gep2.ll`'s memory on entry to `main`, with three module
blocks (block 0 of kind `.const`, block 1 `.global`, block 2 `.func`) and one empty frame. The code is
```
%1 = alloca i32
store i32 7, ptr %1
```
`mA` is `Mem.alloca mPre 4 4 false 0` (block 3, which joins the top frame), and `mS` is the
`store` of `i32 7` through it. Both steps succeed (`alloca_ok`, `store_ok`, by evaluation).

Instance (`keep_alloca_store`): `CodeKeep mPre mS allocaStore l0 l1`. It is built from
`CodeKeep.add` (the alloca) and `CodeKeep.same` (the store) composed by `CodeKeep.cons`, as
`prefix_sim3` composes them. Each step's memory conjuncts come from the LLVM2Lean laws:
`alloca_fresh`/`meta?_alloca`/`alloca_eq_ok` and `store_eq_ok`/`meta?_writeBytes`/
`frames_writeBytes`.

Mutations, each failing one memory conjunct:
* `not_keep_end`: the same code and locals, ending in a memory where `mPre`'s block 0 is dead
  (`endAll`, what `popFrame` or `llvm.lifetime.end` does to a block). An existing block record
  changed, so the second conjunct fails.
* `not_keep_push`: a memory with a new frame pushed (`pushFrame`, a call's entry). Every block
  record is kept, but block 3 is not in the new top frame, so the third conjunct fails. Only the
  third conjunct rules this out. This is not "the instance plus a push": it starts at `mA` (after
  the alloca) with empty code and unchanged locals, because `mPre`'s top frame is empty, so a push
  after the whole run from `mPre` would have no top-frame block to lose and would not fail.
* `not_keep_allocaAsNone`: the alloca's memory step `mPre → mA` attributed to alloca-free code
  (`[]`). The first three conjuncts hold (`keep3_allocaAsNone`), but the new top frame holds block 3,
  which `mPre`'s top frame does not, so the fourth conjunct (the alloca-free converse, W7c) fails.
-/

namespace Equiv.Sim.InstrF3.KeepMemExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Ops.MemAllocaExamples (mPre)
open LLVM2Lean.IR (Mem Ptr PPtr Ty Val)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory

local instance : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main

/-- `%1 = alloca i32; store i32 7, ptr %1`. -/
def allocaStore : code dtyp :=
  [((.IId (.Anon 1), .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) []), []),
   ((.IVoid 0, .INSTR_Store (.DTYPE_Base (.DTYPE_I 32), .EXP_Integer
      (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D7 Decimal.uint.Nil))))
      (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local (.Anon 1))) []), [])]

/-- LLVM2Lean's `alloca i32`, align 4, from `mPre`. -/
def allocaRes : Except LLVM2Lean.IR.Outcome (Ptr × Mem) := Mem.alloca mPre 4 4 false 0

/-- Its pointer. -/
def pA : Ptr := match allocaRes with | .ok (p, _) => p | .error _ => Ptr.null

/-- Its memory. -/
def mA : Mem := match allocaRes with | .ok (_, m) => m | .error _ => mPre

/-- The store's result. -/
def storeRes : Except LLVM2Lean.IR.Outcome Mem := mA.store (.int 32) (.val pA) (.int 32 (.val 7)) 4

/-- The memory after the store. -/
def mS : Mem := match storeRes with | .ok m => m | .error _ => mA

theorem alloca_ok : Mem.alloca mPre 4 4 false 0 = .ok (pA, mA) := by
  have h : (Mem.alloca mPre 4 4 false 0).isOk = true := by decide +kernel
  unfold pA mA allocaRes; revert h
  cases Mem.alloca mPre 4 4 false 0 with
  | ok r => intro _; rfl
  | error e => intro h; simp [Except.isOk, Except.toBool] at h

theorem store_ok : mA.store (.int 32) (.val pA) (.int 32 (.val 7)) 4 = .ok mS := by
  have h : (mA.store (.int 32) (.val pA) (.int 32 (.val 7)) 4).isOk = true := by decide +kernel
  unfold mS storeRes; revert h
  cases mA.store (.int 32) (.val pA) (.int 32 (.val 7)) 4 with
  | ok r => intro _; rfl
  | error e => intro h; simp [Except.isOk, Except.toBool] at h

/-- The alloca's block is 3, the first after `mPre`'s three globals. -/
theorem pA_blk : pA.blk = 3 := by decide +kernel

/-- The locals before: `%0` (any earlier value). -/
def l0 : local_env := Maps.add (Anon 0 : raw_id) (Equiv.Ops.vptr ((8 : Z), some [])) Maps.empty

/-- The locals after: `%1` bound to the alloca's pointer (its Vellvm value). -/
def l1 : local_env := Maps.add (Anon 1 : raw_id) (Equiv.Ops.vptr ((16 : Z), some [3])) l0

/-- The alloca step keeps every record and the top frame's blocks. -/
theorem alloca_meta : ∀ b k, mPre.meta? b = some k → mA.meta? b = some k := by
  intro b k hk
  have hb : b ≠ pA.blk := fun h => by
    rw [h, (Mem.alloca_fresh alloca_ok).2.1] at hk; cases hk
  rw [Mem.meta?_alloca alloca_ok hb]; exact hk

theorem alloca_frames :
    ∀ fr ∈ mPre.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ mA.frames.head?, b ∈ fr'.blks := by
  obtain ⟨fr, frs, x, hf, -, -, -, he⟩ := Mem.alloca_eq_ok alloca_ok
  intro fr0 h0 b hb
  rw [hf] at h0; cases h0
  refine ⟨{ fr with blks := mPre.blocks.size :: fr.blks }, ?_, List.mem_cons_of_mem _ hb⟩
  rw [he]; rfl

/-- The store step changes only contents. -/
theorem store_meta : ∀ b k, mA.meta? b = some k → mS.meta? b = some k := by
  obtain ⟨q, k, -, -, -, -, he⟩ := Mem.store_eq_ok store_ok
  intro b k0 h; rw [he, Mem.meta?_writeBytes]; exact h

theorem store_frames :
    ∀ fr ∈ mA.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ mS.frames.head?, b ∈ fr'.blks := by
  obtain ⟨q, k, -, -, -, -, he⟩ := Mem.store_eq_ok store_ok
  intro fr h b hb; rw [he, Mem.frames_writeBytes]; exact ⟨fr, h, hb⟩

theorem store_frames_back :
    ∀ fr ∈ mS.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ mA.frames.head?, b ∈ fr'.blks := by
  obtain ⟨q, k, -, -, -, -, he⟩ := Mem.store_eq_ok store_ok
  intro fr h b hb; rw [he, Mem.frames_writeBytes] at h; exact ⟨fr, h, hb⟩

/-- **Instance**: the real `alloca` then `store` run satisfies `CodeKeep`. -/
theorem keep_alloca_store : CodeKeep mPre mS allocaStore l0 l1 :=
  CodeKeep.cons (CodeKeep.add alloca_meta alloca_frames (fun h => absurd rfl (h _ _)))
    (CodeKeep.same store_meta store_frames store_frames_back)

/-- **Mutation 1**: a memory where one of `mPre`'s own blocks (block 0, of kind `.const`) has ended. Its
record changed, so the second conjunct fails, with the same code and locals as the instance. -/
theorem not_keep_end : ¬ CodeKeep mPre (mS.endAll [0]) allocaStore l0 l1 := by
  intro h
  have h0 := h.2.1 0 _ (Option.some_get (by decide +kernel : (mPre.meta? 0).isSome)).symm
  revert h0; decide +kernel

/-- **Mutation 2**: a pushed frame (a call's entry) after the alloca keeps every block record
(`push_meta`) but not the top frame's blocks: the alloca's block is not in the new top frame, so
only the third conjunct fails. It starts at `mA` with code `[]` and locals `l1`, not at `mPre`:
`mPre`'s top frame is empty, so a push after the whole run would not fail. -/
theorem push_meta : ∀ b k, mA.meta? b = some k → mS.pushFrame.meta? b = some k :=
  fun b k h => store_meta b k h

theorem not_keep_push : ¬ CodeKeep mA mS.pushFrame [] l1 l1 := by
  intro h
  have hb := (Mem.alloca_fresh alloca_ok).2.2.2
  cases hf : mA.frames.head? with
  | none => rw [hf] at hb; simp at hb
  | some fr =>
    rw [hf] at hb
    obtain ⟨fr', h', hb'⟩ := h.2.2.1 fr (by rw [hf]; rfl) pA.blk (by simpa using hb)
    simp [Mem.pushFrame] at h'
    subst h'; simp at hb'

/-- **Mutation 3** (the alloca-free converse): the alloca's memory step `mPre → mA` attributed to code
with no `alloca` (`[]`). Locals, records and the old top frame are kept (`alloca_meta`,
`alloca_frames`), so the first three conjuncts hold; only the fourth fails, since the new top frame
holds `pA.blk`, which no block of `mPre`'s top frame is. -/
theorem keep3_allocaAsNone : (∀ y, some y ∉ Equiv.Corr.codeSlots ([] : code dtyp) → Maps.lookup y l0 = Maps.lookup y l0) ∧
    (∀ b k, mPre.meta? b = some k → mA.meta? b = some k) ∧
    (∀ fr ∈ mPre.frames.head?, ∀ b ∈ fr.blks, ∃ fr' ∈ mA.frames.head?, b ∈ fr'.blks) :=
  ⟨fun _ _ => rfl, alloca_meta, alloca_frames⟩

theorem not_keep_allocaAsNone : ¬ CodeKeep mPre mA [] l0 l0 := by
  intro h
  have hb := (Mem.alloca_fresh alloca_ok).2.2.2
  cases hf : mA.frames.head? with
  | none => rw [hf] at hb; simp at hb
  | some fr =>
    rw [hf] at hb
    obtain ⟨fr0, h0, hb0⟩ := h.2.2.2 (fun _ _ _ _ h => by simp at h) fr (by rw [hf]; rfl) pA.blk
      (by simpa using hb)
    have hne : ∀ fr ∈ mPre.frames.head?, pA.blk ∉ fr.blks := by decide +kernel
    exact hne fr0 h0 hb0

end Equiv.Sim.InstrF3.KeepMemExamples

import Equiv.Whole.WalkOkF6
import Equiv.Whole.RelF6Examples

/-!
# `CodeLeaf6`'s heap and global/const disjuncts: rule-6 examples

Finding (b) on `loadSim6`: a `load` whose new local holds a
pointer to a heap block mapped **before** the step (a callee's `malloc`, stored into a slot of
`@main` and loaded back after the return, in F6a) is not an old local's, not a global's, not a
stack block's and not newly mapped. The old third disjunct of `WalkOkF6.CodeLeaf6` (stack blocks
only) is false there, so `loadSim6` could not produce `CodeOk6A`. The disjunct now also admits a
heap block of any family.

* instance `codeLeaf6_heap`: allocation 3 mapped before the step to block 1, a `malloc` heap block;
  the step adds local `%p` holding `(0, [3])`; the old locals are empty and the module has no
  global. `CodeLeaf6` holds by the heap disjunct.
* mutation `not_codeLeaf6Stack_heap`: the same step under the previous text (`CodeLeaf6Stack`,
  the stack-only disjunct, kept here verbatim) is false: every one of its four disjuncts fails.
* control `not_codeLeaf6_func`: the same step to a `func`-kind block that is no module global
  still fails `CodeLeaf6` (the disjunct admits stack, heap and alive unhidden global/const blocks).

The global/const kind (`loadSim6` (g)): a loaded
pointer whose allocation is a `GlobalConstAid` of `MemPtrsLive6` logged only in `x.log` (an `argv`
block, `.global`) is no module global by any invariant.

* instance `codeLeaf6_global`: the same step to an alive, unhidden `global`-kind block that is no
  module global (the module is empty). `CodeLeaf6` holds by the widened third disjunct.
* mutation `not_codeLeaf6Heap_global`: the same step under the leafheap text (`CodeLeaf6Heap`, kept
  here verbatim) is false.
* controls `not_codeLeaf6_deadGlobal` and `not_codeLeaf6_hiddenGlobal`: a dead, or a hidden,
  `global`-kind block still fails `CodeLeaf6`.
-/

namespace Equiv.Whole.WalkOkF6.LeafExamples

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (MemMap)
open Equiv.Ops.MemF3Examples (blk mem1)
open Equiv.Sim.InstrF3 (PtrIn)
open LLVM2Lean.IR (Mem St Module)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The stack-only form of `WalkOkF6.CodeLeaf6`. -/
def CodeLeaf6Stack (m : Module) (μ μ' : MemMap) (s s' : St) (ex : Option local_id)
    (l l' : local_env) : Prop :=
  ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ'.ι.blockOf aid = some (pl.blk, base)) ∨
    (∀ b base, μ'.ι.blockOf aid = some (b, base) →
      ∃ k, s'.mem.meta? b = some k ∧ k.kind = .stack) ∨
    μ.ι.blockOf aid = none

/-- Allocation 3 at block 1, mapped before and after the step. -/
abbrev μH : MemMap := Equiv.Whole.RelF6.Examples.μ3At 0

/-- One `malloc` heap block (block 1). -/
def sH : St := { mem := mem1 (blk (.heap .malloc)) }

/-- The loaded local `%p`. -/
def xp : local_id := .Name (string.ofString "p")

/-- The loaded pointer: allocation 3, address 0. -/
def vH : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 0, some [N.ofNat 3]))

/-- The locals after the step: only `%p`. -/
def lH : local_env := Maps.add xp vH Maps.empty

theorem lookup_empty (y : local_id) : Maps.lookup y (Maps.empty : local_env) = none := by
  simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find, Vellvm.Syntax.RawIdMaps.RM.empty]

theorem lookup_lH {y : local_id} {v : dvalue} (h : Maps.lookup y lH = some v) : v = vH := by
  unfold lH at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · exact (Option.some.inj h).symm
  · rw [lookup_empty] at h; cases h

theorem ptrIn_vH {addr : Z} {aid : N} (h : PtrIn (addr, some [aid]) vH) : aid = N.ofNat 3 := by
  cases h; rfl

theorem blockOf_μH : μH.ι.blockOf (N.ofNat 3) = some (1, Z.ofInt 0) := by decide +kernel

/-- **Instance**: a pointer to a heap block mapped before the step meets `CodeLeaf6`. -/
theorem codeLeaf6_heap : CodeLeaf6 {} μH μH sH sH none Maps.empty lH := by
  intro y v hy _ addr aid hp
  obtain rfl := lookup_lH hy
  obtain rfl := ptrIn_vH hp
  refine .inr (.inr (.inl fun b base hb => ?_))
  rw [blockOf_μH] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact ⟨_, rfl, .inr (.inl ⟨.malloc, rfl⟩)⟩

/-- **Mutation**: the previous, stack-only text is false at the same step. -/
theorem not_codeLeaf6Stack_heap : ¬ CodeLeaf6Stack {} μH μH sH sH none Maps.empty lH := by
  intro h
  rcases h xp vH (by simp [lH, Equiv.Sim.RMLaw.lookup_add_eq]) (by simp) (Z.ofInt 0) (N.ofNat 3) .base with
    ⟨y, u, -, hu, -⟩ | ⟨g, gl, -, -, hg, -⟩ | h3 | h4
  · rw [lookup_empty] at hu; cases hu
  · simp at hg
  · obtain ⟨k, hk, hs⟩ := h3 1 (Z.ofInt 0) blockOf_μH
    cases hk; cases hs
  · rw [blockOf_μH] at h4; cases h4

/-- The stack-and-heap form of `WalkOkF6.CodeLeaf6`. -/
def CodeLeaf6Heap (m : Module) (μ μ' : MemMap) (s s' : St) (ex : Option local_id)
    (l l' : local_env) : Prop :=
  ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ'.ι.blockOf aid = some (pl.blk, base)) ∨
    (∀ b base, μ'.ι.blockOf aid = some (b, base) →
      ∃ k, s'.mem.meta? b = some k ∧ (k.kind = .stack ∨ ∃ f, k.kind = .heap f)) ∨
    μ.ι.blockOf aid = none

/-- An alive, unhidden `global`-kind block 1 that is no module global (the module is empty). -/
def sG : St := { mem := mem1 (blk .global) }

/-- **Instance** (leafglobal): a pointer to an alive, unhidden global-kind block that is no module
global meets `CodeLeaf6`. -/
theorem codeLeaf6_global : CodeLeaf6 {} μH μH sG sG none Maps.empty lH := by
  intro y v hy _ addr aid hp
  obtain rfl := lookup_lH hy
  obtain rfl := ptrIn_vH hp
  refine .inr (.inr (.inl fun b base hb => ?_))
  rw [blockOf_μH] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact ⟨_, rfl, .inr (.inr ⟨.inl rfl, rfl, rfl⟩)⟩

/-- **Mutation** (leafglobal): the leafheap text is false at the same step. -/
theorem not_codeLeaf6Heap_global : ¬ CodeLeaf6Heap {} μH μH sG sG none Maps.empty lH := by
  intro h
  rcases h xp vH (by simp [lH, Equiv.Sim.RMLaw.lookup_add_eq]) (by simp) (Z.ofInt 0) (N.ofNat 3) .base with
    ⟨y, u, -, hu, -⟩ | ⟨g, gl, -, -, hg, -⟩ | h3 | h4
  · rw [lookup_empty] at hu; cases hu
  · simp at hg
  · obtain ⟨k, hk, hs⟩ := h3 1 (Z.ofInt 0) blockOf_μH
    cases hk
    rcases hs with hs | ⟨f, hs⟩ <;> cases hs
  · rw [blockOf_μH] at h4; cases h4

/-- The four disjuncts of `CodeLeaf6` at the step to block 1 of `s`, reduced to block 1's kind
clause (the module is empty and allocation 3 is mapped before the step). -/
theorem codeLeaf6_iff_kind (k : LLVM2Lean.IR.BlockMeta) :
    CodeLeaf6 {} μH μH { mem := mem1 k } { mem := mem1 k } none Maps.empty lH →
    (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
      ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false)) := by
  intro h
  rcases h xp vH (by simp [lH, Equiv.Sim.RMLaw.lookup_add_eq]) (by simp) (Z.ofInt 0) (N.ofNat 3) .base with
    ⟨y, u, -, hu, -⟩ | ⟨g, gl, -, -, hg, -⟩ | h3 | h4
  · rw [lookup_empty] at hu; cases hu
  · simp at hg
  · obtain ⟨k', hk, hs⟩ := h3 1 (Z.ofInt 0) blockOf_μH
    cases hk
    exact hs
  · rw [blockOf_μH] at h4; cases h4

/-- **Control**: a `func`-kind block 1 that is no module global still fails `CodeLeaf6`. -/
theorem not_codeLeaf6_func : ¬ CodeLeaf6 {} μH μH { mem := mem1 (blk .func) } { mem := mem1 (blk .func) }
    none Maps.empty lH := by
  intro h
  rcases codeLeaf6_iff_kind _ h with hs | ⟨f, hs⟩ | ⟨hs | hs, -⟩ <;> cases hs

/-- **Control** (leafglobal): a dead `global`-kind block still fails `CodeLeaf6`. -/
theorem not_codeLeaf6_deadGlobal :
    ¬ CodeLeaf6 {} μH μH { mem := mem1 { blk .global with live := .dead } }
      { mem := mem1 { blk .global with live := .dead } } none Maps.empty lH := by
  intro h
  rcases codeLeaf6_iff_kind _ h with hs | ⟨f, hs⟩ | ⟨-, hl, -⟩
  · cases hs
  · cases hs
  · cases hl

/-- **Control** (leafglobal): a hidden `global`-kind block still fails `CodeLeaf6`. -/
theorem not_codeLeaf6_hiddenGlobal :
    ¬ CodeLeaf6 {} μH μH { mem := mem1 { blk .global with hidden := true } }
      { mem := mem1 { blk .global with hidden := true } } none Maps.empty lH := by
  intro h
  rcases codeLeaf6_iff_kind _ h with hs | ⟨f, hs⟩ | ⟨-, -, hh⟩
  · cases hs
  · cases hs
  · cases hh

end Equiv.Whole.WalkOkF6.LeafExamples

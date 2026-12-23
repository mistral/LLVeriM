import Equiv.Whole.RelF4

/-!
# `LocalsInLogG` (instances and mutations)

`RelF4.LocalsInLogG q x ex`, the new conjunct of `AtBlockF4`/`MidBlockF4`/`AtTermF4`: every
allocation id held by a local other than `ex` (`argv`) has an entry in `GlueF4.logG q x`, Vellvm's
log overlaid with the globals' genv entries.

* **Instance** `localsInLogG_of_log`: locals whose aids are all in Vellvm's log (stack and heap
  pointers: `StackLogged`, `HeapLogged`).
* **Instance** `localsInLogG_global`: a local holding a pointer into `@g` (same aid as `@g`'s genv
  pointer, any offset) has its entry from `globalLogE`, although Vellvm never logs it.
* **Mutation** `not_localsInLogG_unlogged`: a local with an aid in neither the log nor the globals
  breaks it, so the conjunct is not vacuous.
* **Mutation/instance pair** `localsInLogG_argv` / `not_localsInLogG_argv_none`: `argv`'s own
  aid (LLVM2Lean's `argvSetupL` block, in neither) is exempt only because of `ex`.
* **Instance** `memInLogG_noPtr`: a memory whose bytes carry no pointer (`GlueF4.MemInLogG`, the
  memory half: `load ptr` from a `logG` block yields `logG` aids).
* **Instance** `memInLogG_logged`: a logged block holding a pointer into a logged block.
* **Mutation** `not_memInLogG_unlogged`: a logged block holding a pointer whose aid is in neither
  the log nor the globals breaks it.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.LocalsInLogGExamples

open Equiv.Whole.RelF4 Equiv.Whole.RunHypF3 Equiv.Sim.VInstr
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Instance: aids that are all in Vellvm's log. -/
theorem localsInLogG_of_log (q : mcfg dtyp) (x : VPos) (ex : Option local_id)
    (h : ∀ i v, Maps.lookup i (locals x.st) = some v → ∀ aid ∈ RelF3.dvAids v,
      (x.log aid).isSome = true) :
    LocalsInLogG q x ex := by
  intro i v hv _ aid ha
  obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (h i v hv aid ha)
  simp [GlueF4.logG, hle]

/-- `@g`'s genv aid has a `globalLogE` entry (the module's only global). -/
theorem globalLogE_some (q : mcfg dtyp) (x : VPos) (g : global dtyp) (hq : q.m_globals = [g])
    (a : Z) (aid : N) (hg : Maps.lookup g.g_ident (globals x.st) = some (Equiv.Ops.vptr (a, some [aid]))) :
    (GlueF4.globalLogE q x aid).isSome = true := by
  simp [GlueF4.globalLogE, hq, hg, ptrOf, Equiv.Bridge.VPtr.aid?]

/-- Instance: a local pointing into `@g` (Vellvm's log has no entry for it). -/
theorem localsInLogG_global (q : mcfg dtyp) (x : VPos) (ex : Option local_id) (g : global dtyp)
    (hq : q.m_globals = [g]) (a : Z) (aid : N)
    (hg : Maps.lookup g.g_ident (globals x.st) = some (Equiv.Ops.vptr (a, some [aid])))
    (hl : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a', v = Equiv.Ops.vptr (a', some [aid])) :
    LocalsInLogG q x ex := by
  intro i v hv _ aid' ha
  obtain ⟨a', rfl⟩ := hl i v hv
  simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?] at ha
  subst ha
  have := globalLogE_some q x g hq a _ hg
  simp only [GlueF4.logG]
  cases x.log aid' <;> simp [this]

/-- Mutation: a non-`argv` local whose aid is neither logged nor a global's. -/
theorem not_localsInLogG_unlogged (q : mcfg dtyp) (x : VPos) (ex : Option local_id)
    (hq : q.m_globals = []) (i : local_id) (hi : ex ≠ some i) (a : Z) (aid : N)
    (hl : Maps.lookup i (locals x.st) = some (Equiv.Ops.vptr (a, some [aid])))
    (hlog : x.log aid = none) :
    ¬ LocalsInLogG q x ex := by
  intro h
  have := h i _ hl hi aid (by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?])
  simp [GlueF4.logG, hlog, GlueF4.globalLogE, hq] at this

/-- Instance: `argv` alone, holding an aid in neither, is exempt as `ex`. -/
theorem localsInLogG_argv (q : mcfg dtyp) (x : VPos) (i : local_id)
    (hl : ∀ j v, Maps.lookup j (locals x.st) = some v → j = i) :
    LocalsInLogG q x (some i) := by
  intro j v hv hj
  exact absurd (congrArg some (hl j v hv)).symm hj

/-- Mutation: the same position without the exemption (`ex := none`) fails. -/
theorem not_localsInLogG_argv_none (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    (i : local_id) (a : Z) (aid : N)
    (hl : Maps.lookup i (locals x.st) = some (Equiv.Ops.vptr (a, some [aid])))
    (hlog : x.log aid = none) :
    ¬ LocalsInLogG q x none :=
  not_localsInLogG_unlogged q x none hq i (by simp) a aid hl hlog

open Vellvm.Semantics.Implementations.Memory in
/-- Instance: no byte of memory carries a pointer. -/
theorem memInLogG_noPtr (q : mcfg dtyp) (x : VPos)
    (h : ∀ a mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) → GlueF4.mbAids mb = []) :
    GlueF4.MemInLogG q x := by
  intro a mb aid0 hr _ aid ha
  rw [h a mb aid0 hr] at ha; cases ha

open Vellvm.Semantics.Implementations.Memory in
/-- Instance: every stored pointer byte carries a logged aid. -/
theorem memInLogG_logged (q : mcfg dtyp) (x : VPos)
    (h : ∀ a mb aid0, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a =
      some (mb, some aid0) → ∀ aid ∈ GlueF4.mbAids mb, (x.log aid).isSome = true) :
    GlueF4.MemInLogG q x := by
  intro a mb aid0 hr _ aid ha
  obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 (h a mb aid0 hr aid ha)
  simp [GlueF4.logG, hle]

open Vellvm.Semantics.Implementations.Memory in
/-- Mutation: a logged block (`aid0`) holds a pointer byte whose aid is neither logged nor a
global's. -/
theorem not_memInLogG_unlogged (q : mcfg dtyp) (x : VPos) (hq : q.m_globals = [])
    (a a' : Z) (j : N) (aid0 aid : N)
    (hr : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a =
      some (BYTE_Pointer (a', some [aid]) j, some aid0))
    (h0 : (x.log aid0).isSome = true) (hlog : x.log aid = none) :
    ¬ GlueF4.MemInLogG q x := by
  intro h
  have := h a _ aid0 hr (by
    obtain ⟨le, hle⟩ := Option.isSome_iff_exists.1 h0
    simp [GlueF4.logG, hle]) aid (by simp [GlueF4.mbAids, Equiv.Bridge.VPtr.aid?])
  simp [GlueF4.logG, hlog, GlueF4.globalLogE, hq] at this

end Equiv.Whole.LocalsInLogGExamples

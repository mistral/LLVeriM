import Equiv.Whole.GlueF4

/-!
# `GlueF4.ConstGlobals` (instances and mutations)

`GlueF4.ConstGlobals μ q genv mem`, the new `q`/`genv`-indexed conjunct of
`AtBlockF4`/`MidBlockF4`/`AtTermF4`: every mapped `.const` block of LLVM2Lean's memory is the block
of a `constant` global's genv pointer. `excused4_global` uses it to turn LLVM2Lean's write to a
`.const` block into Vellvm's `BadConstWrite`.

* **Instance** `constGlobals_noConst`: a memory with no mapped `.const` block (every module
  without `constant` globals, e.g. `global_rw.ll`).
* **Instance** `constGlobals_one`: one `constant` global `@k` (as `global_const.ll`'s
  `@k = constant [4 x i16]`), whose genv pointer carries the aid mapped to the only `.const` block.
* **Mutation** `not_constGlobals_noGlobal`: a mapped `.const` block in a module without globals.
* **Bridge** `constGlobals_iff_cbg`: `ConstGlobals` is `ConstBlocksGlobalE`'s body, whose
  real-run instance `memF3_C_const` (`argc_const_f4.ll`) and mutation `not_constBlocksGlobal_Cm`
  give the corresponding `ConstGlobals` instance and mutation.
* **Mutation** `not_constGlobals_rw`: the same block, with `@k` not `constant`, so the conjunct
  reads `g_constant` and is not vacuous.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.ConstGlobalsExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps
open LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- Instance: no mapped block is `.const`. -/
theorem constGlobals_noConst (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem)
    (h : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind ≠ .const) :
    GlueF4.ConstGlobals μ q genv mem :=
  fun aid b r k hb hk hc => absurd hc (h aid b r k hb hk)

/-- Instance: one `constant` global, bound in `genv` to a pointer with the aid of the only mapped
`.const` block. -/
theorem constGlobals_one (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem)
    (g : global dtyp) (hq : q.m_globals = [g]) (hc : g.g_constant = true) (a : Z) (aid0 : N)
    (hg : RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer (a, some [aid0]))))
    (h : ∀ aid b r k, μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
      aid = aid0) :
    GlueF4.ConstGlobals μ q genv mem := by
  intro aid b r k hb hk hk'
  obtain rfl := h aid b r k hb hk hk'
  exact ⟨g, by simp [hq], (a, some [aid]), hg, by simp [Equiv.Bridge.VPtr.aid?], hc⟩

/-- Mutation: a mapped `.const` block in a module without globals. -/
theorem not_constGlobals_noGlobal (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem)
    (hq : q.m_globals = []) (aid : N) (b : BlockId) (r : Z) (k : BlockMeta)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hc : k.kind = .const) :
    ¬ GlueF4.ConstGlobals μ q genv mem := by
  intro h
  obtain ⟨g, hg, -⟩ := h aid b r k hb hk hc
  simp [hq] at hg

/-- Mutation: the only global is not `constant`, yet its block is `.const`. -/
theorem not_constGlobals_rw (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem)
    (g : global dtyp) (hq : q.m_globals = [g]) (hc : g.g_constant = false)
    (aid : N) (b : BlockId) (r : Z) (k : BlockMeta)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hck : k.kind = .const) :
    ¬ GlueF4.ConstGlobals μ q genv mem := by
  intro h
  obtain ⟨g', hg', -, -, -, hc'⟩ := h aid b r k hb hk hck
  simp [hq] at hg'
  subst hg'
  rw [hc] at hc'; cases hc'

/-- **`ConstGlobals` is `ConstBlocksGlobalE`/`RelF4.ConstBlocksGlobal`**: the body of
`MemF3InitF4Const.ConstBlocksGlobalE`, verbatim `RelF4.ConstBlocksGlobal`. Both directions hold, so
`memF3_C_const` (`argc_const_f4.ll`'s real zero-oracle entry, with a mapped `.const` block) is an
instance of `ConstGlobals` and `not_constBlocksGlobal_Cm` its mutation. -/
theorem constGlobals_iff_cbg (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem) :
    GlueF4.ConstGlobals μ q genv mem ↔
      ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
        μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → k.kind = .const →
        ∃ (g : global dtyp) (gv : dvalue) (gaddr : Z),
          g ∈ q.m_globals ∧ g.g_constant = true ∧ Maps.lookup g.g_ident genv = some gv ∧
          Equiv.Whole.RunHypF3.ptrOf gv = some (gaddr, aid) := by
  constructor
  · intro h aid b r k hb hk hc
    obtain ⟨g, hg, pv, hf, ha, hgc⟩ := h aid b r k hb hk hc
    exact ⟨g, _, pv.1, hg, hgc, hf, by simp [Equiv.Whole.RunHypF3.ptrOf, ha]⟩
  · intro h aid b r k hb hk hc
    obtain ⟨g, gv, gaddr, hg, hgc, hf, hp⟩ := h aid b r k hb hk hc
    match gv, hp with
    | DVALUE_Base (DVALUE_Pointer pv), hp =>
      simp only [Equiv.Whole.RunHypF3.ptrOf, Option.map_eq_some_iff, Prod.mk.injEq] at hp
      obtain ⟨a, ha, -, rfl⟩ := hp
      exact ⟨g, hg, pv, hf, ha, hgc⟩

end Equiv.Whole.ConstGlobalsExamples

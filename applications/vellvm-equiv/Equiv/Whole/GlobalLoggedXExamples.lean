import Equiv.Whole.RelF4Walk
import Equiv.Sim.LocalsLive4Examples
import Equiv.Whole.RelF4Examples

/-!
# Rule 6 for `RelF4.GlobalLoggedX`

`GlobalLoggedX` asks a `GlueF4.logG` entry with LLVM2Lean's base and Vellvm's size only at a global or
const allocation that has one. The old form (`GlobalLoggedXOld`: every global or const
allocation has a `logG` entry) is false on `argc` runs, on the real zero-oracle `mainSetupL` run of
`argc_f4.ll` (`LocalsLive4Examples.argcRun`):

* `argv`'s array is block 5, made by `allocGlobal`, so its kind is `.global` (`argc_block5_global`);
* under `μ5`, which relates Vellvm's `argv` allocation (aid 1) to block 5 (as `memInv_init_F4_argc`'s
  `PtrRel` does), aid 1 has no `logG` entry when Vellvm's log has none and no module global's `genv`
  pointer has aid 1 (`globalLogE` covers `q.m_globals` only);
* **mutation** `not_globalLoggedXOld_argc`: the old form fails at that position;
* **instance** `globalLoggedX_argc`: the new form holds there, for every `q`/`x` meeting the same
  premises (aid 1 is the only aid `μ5` maps, and it has no entry).

The new form loses nothing for `memIntrExcusedI_bad`: the aid it reads is an operand's, which has an
entry by `OpdsInLogG` (proved along the walk from `LocalsInLogG`, `WalkLibF4.opdsInLogG_memIntr`).
* **positive instance** `globalLoggedX_global1`/`logG_global1`: on Vellvm's
  `global1.ll` (`@gbl = global i64 12`) with `RelF4Examples.μ1` (allocation 3 at block 1, base 16,
  size 8), at any position whose `genv` binds `@gbl` to allocation 3 at address 16, `logG` has an entry
  at aid 3 (the antecedent holds) and `GlobalLoggedX` gives it base 16 and size 8, LLVM2Lean's.

Standard axioms only.
-/

namespace Equiv.Whole.GlobalLoggedXExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Sim.LocalsLive4Examples (mA o0 μ5)
open Equiv.Sim.VInstr (globals)
open Vellvm.Semantics.DynamicValues (DVALUE_Base DVALUE_Pointer)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The old form: every global or const allocation has a `logG` entry with LLVM2Lean's base
and Vellvm's size. -/
def GlobalLoggedXOld (q : mcfg dtyp) (μ : Equiv.Bridge.MemMap) (mem : Mem) (x : VPos) : Prop :=
  ∀ (aid : N) (b : BlockId) (r : Z) (k : BlockMeta),
    μ.ι.blockOf aid = some (b, r) → mem.meta? b = some k → (k.kind = .global ∨ k.kind = .const) →
    ∃ le, GlueF4.logG q x aid = some le ∧ le.base = r ∧ le.size.toNat = μ.size aid

/-- The argc run of `argc_f4.ll`: `argv`'s array, block 5, has kind `.global`. -/
theorem argc_block5_global : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧ pl.blk = 5) ∧
    ∃ k, sL.mem.meta? 5 = some k ∧ k.kind = .global := by
  have h : (match (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val p)], [], fa⟩, s) =>
        decide (v = 1) && decide (fa = {}) && decide (p.blk = 5) &&
          (match s.mem.meta? 5 with | some k => decide (k.kind = .global) | none => false)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v p fa s heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hp⟩, hk⟩ := h
    refine ⟨s, ⟨p, heq, hp⟩, ?_⟩
    revert hk
    cases s.mem.meta? 5 with
    | none => simp
    | some k => intro hk; exact ⟨k, rfl, by simpa using hk⟩
  · cases h

theorem μ5_blockOf : μ5.ι.blockOf (N.ofNat 1) = some (5, 0) := by
  simp [μ5]

theorem logG_none {q : mcfg dtyp} {x : VPos} (hl : x.log (N.ofNat 1) = none)
    (hgl : GlueF4.globalLogE q x (N.ofNat 1) = none) : GlueF4.logG q x (N.ofNat 1) = none := by
  simp [GlueF4.logG, hl, hgl]

/-- **Mutation**: on the argc run, the old form fails at any position whose log has no entry at
`argv`'s aid and whose module globals do not point to it. -/
theorem not_globalLoggedXOld_argc : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧ pl.blk = 5) ∧
    ∀ (q : mcfg dtyp) (x : VPos), x.log (N.ofNat 1) = none →
      GlueF4.globalLogE q x (N.ofNat 1) = none → ¬ GlobalLoggedXOld q μ5 sL.mem x := by
  obtain ⟨sL, hrun, k, hk, hg⟩ := argc_block5_global
  refine ⟨sL, hrun, fun q x hl hgl h => ?_⟩
  obtain ⟨le, hle, -⟩ := h _ _ _ k μ5_blockOf hk (.inl hg)
  rw [logG_none hl hgl] at hle; cases hle

/-- **Instance**: the new form holds at the same positions. -/
theorem globalLoggedX_argc : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧ pl.blk = 5) ∧
    ∀ (q : mcfg dtyp) (x : VPos), x.log (N.ofNat 1) = none →
      GlueF4.globalLogE q x (N.ofNat 1) = none → RelF4.GlobalLoggedX q μ5 sL.mem x := by
  obtain ⟨sL, hrun, -⟩ := argc_block5_global
  refine ⟨sL, hrun, fun q x hl hgl aid b r k hb _ _ hs => ?_⟩
  by_cases ha : aid = N.ofNat 1
  · subst ha; rw [logG_none hl hgl] at hs; cases hs
  · simp [μ5, ha] at hb

/-- `global1.ll`'s `@gbl` entry in `globalLogE`: address 16, size 8 (`i64`), alignment 8. -/
theorem globalLogE_global1 (x : VPos)
    (hg : Maps.lookup RelF4Examples.gbl (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3])))) :
    GlueF4.globalLogE Equiv.Corr.ExamplesF4.global1V x (N.ofNat 3) = some ⟨Z.ofInt 16, 8, 8⟩ := by
  obtain ⟨g, hq, hid, hsz, hal⟩ : ∃ g, Equiv.Corr.ExamplesF4.global1V.m_globals = [g] ∧
      g.g_ident = RelF4Examples.gbl ∧
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ = 8 ∧
      Equiv.Whole.RunHypF3.declAlign g.g_typ [] = 8 := by
    have h : (match Equiv.Corr.ExamplesF4.global1V.m_globals with
      | [g] => decide (g.g_ident = RelF4Examples.gbl) &&
          decide (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ = 8) &&
          decide (Equiv.Whole.RunHypF3.declAlign g.g_typ [] = 8)
      | _ => false) = true := by decide +kernel
    split at h
    · rename_i g heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨g, heq, h.1.1, h.1.2, h.2⟩
    · cases h
  simp only [GlueF4.globalLogE, hq, List.findSome?_cons, List.findSome?_nil, hid, hg]
  simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, hsz, hal]

/-- **Positive instance**: the antecedent holds at `@gbl`'s allocation. -/
theorem logG_global1 (x : VPos) (hl : x.log (N.ofNat 3) = none)
    (hg : Maps.lookup RelF4Examples.gbl (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3])))) :
    GlueF4.logG Equiv.Corr.ExamplesF4.global1V x (N.ofNat 3) = some ⟨Z.ofInt 16, 8, 8⟩ := by
  simp [GlueF4.logG, hl, globalLogE_global1 x hg]

/-- **Positive instance**: `GlobalLoggedX` on `global1.ll` under `μ1`, with the entry's base and size
LLVM2Lean's (block 1 at base 16, 8 bytes). -/
theorem globalLoggedX_global1 (x : VPos) (mem : Mem) (hl : x.log (N.ofNat 3) = none)
    (hg : Maps.lookup RelF4Examples.gbl (globals x.st) =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 3])))) :
    RelF4.GlobalLoggedX Equiv.Corr.ExamplesF4.global1V RelF4Examples.μ1 mem x := by
  intro aid b r k hb _ _ _
  have ha : aid = N.ofNat 3 := by
    simp only [RelF4Examples.μ1, Equiv.Bridge.MemMap.ofList, Equiv.Bridge.PtrMap.ofList,
      List.find?_cons, List.find?_nil] at hb
    split at hb
    · rename_i h; exact (beq_iff_eq.1 h).symm
    · cases hb
  subst ha
  have hb3 : RelF4Examples.μ1.ι.blockOf (N.ofNat 3) = some (1, Z.ofInt 16) := by decide +kernel
  rw [hb3] at hb; cases hb
  refine ⟨_, logG_global1 x hl hg, rfl, ?_⟩
  decide +kernel

end Equiv.Whole.GlobalLoggedXExamples

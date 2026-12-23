import Equiv.Whole.GlueF4
import Equiv.Corr.FragmentF4Low

/-!
# `Reach4.entryBound`: the F4 entry memory is bounded by the module

`Reach4`'s entry pin `EntryPinF4` has two alternatives, with different bounds:
* F3's `EntryPin` on a module without globals: keys below `16 · prov` and `VLive ≤ 8 · prov`
  (`EntryBound`), with `prov ≤ 2 + |defs| + |decls| + |globals|`;
* F4's `EntryPin4` (with `VPre`): keys in `(0, lowBound q)` and `VLive < lowBound q`.

Both are relative to the module, so one bound covers both: `entryB q`, the larger of
`lowBound q` and `16 · (2 + |defs| + |decls| + |globals|)`.
* `EntryPinF4.entryBound`, `Reach4.entryBound`: some `B ≤ entryB q` bounds every key of the
  entry memory from above and its live bytes. Keys are bounded from
  above only: F3's `EntryBound` says nothing about negative keys, so the lower bound `0 < key`
  (`KeysBelow`'s) is only available on the `EntryPin4` side (`EntryPin4.bounds`).
* `Reach4.entryBound_small`: below `2^62`. With a global, `InF4D`'s `globalsSmallD` gives
  `lowBound q < 2^21` and the pin is `EntryPin4` (`EntryPinF4.vpre`), so `InF4D` is the only
  premise. Without globals the pin may be F3's, whose bound `16 · (2 + |defs| + |decls|)` no clause
  of `InF4D` bounds (F3 never needed it: `RunHypF3` is assumed, not derived from the pin), so
  that case takes it as a named premise `hn`.
* Rule 6 (`Reach4EntryBoundExamples`): on `global_array.ll` every entry state meets the bound
  below `entryB = 64` and below `2^62` from `InF4D` alone; a memory with a byte at `≥ 64` meets no
  such bound (`not_keysLt_far`).
-/

namespace Equiv.Whole.GlueF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VMainEntry)

/-- Every key of Vellvm's memory `M` is below `B` (the upper half of `MemInvInitF4.KeysBelow`). -/
def KeysLt (M : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV) (B : Nat) : Prop :=
  ∀ z b, read_byte_raw_mem M z = some b → z.toInt < B

theorem KeysLt.mono {M : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV} {B B' : Nat}
    (h : KeysLt M B) (hB : B ≤ B') : KeysLt M B' :=
  fun z b hz => by have := h z b hz; omega

/-- The module size bound of both entry pins. -/
def entryB (q : mcfg dtyp) : Nat :=
  max (Equiv.Ops.MemInvInitF4.lowBound q)
    (16 * (2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length))

/-- **The entry bound of `Reach4`'s pin**: some `B ≤ entryB q` bounds the entry memory's keys
(from above) and its live bytes. -/
theorem EntryPinF4.entryBound {q : mcfg dtyp} {s0 : FusedS} (h : EntryPinF4 q s0) :
    ∃ B, B ≤ entryB q ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B := by
  rcases h with ⟨hp, -⟩ | ⟨hp, -⟩
  · refine ⟨16 * (2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length),
      Nat.le_max_right _ _, fun z b hz => ?_, ?_⟩
    · have := hp.key_lt z (by
        show Vellvm.Utils.IntMaps.IM.find z _ ≠ none
        have e : read_byte_raw_mem _ z = _ := hz
        unfold read_byte_raw_mem at e; rw [e]; exact Option.some_ne_none _)
      exact_mod_cast this
    · obtain ⟨⟨_, hV⟩, hpr⟩ := hp
      have := hV.bound.live
      omega
  · obtain ⟨hk, hl⟩ := hp.bounds
    exact ⟨_, Nat.le_max_left _ _, fun z b hz => (hk z b hz).2, hl⟩

/-- **`Reach4.entryBound`**: a position of `p`'s F4
run starts from an entry state whose keys and live bytes are below some `B ≤ entryB (lower p)`. -/
theorem Reach4.entryBound {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x) :
    ∃ fv a s0 x0, VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧
      VSteps4 (Equiv.Corr.lower p) F x0 x ∧ GenvPin (Equiv.Corr.lower p) s0 ∧
      ∃ B, B ≤ entryB (Equiv.Corr.lower p) ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧
        Equiv.Ops.LiveBound.VLive s0.1 < B :=
  let ⟨fv, a, s0, x0, _, he, hs, hp, hg, _⟩ := h
  ⟨fv, a, s0, x0, he, hs, hg, hp.entryBound⟩

/-- **Below `2^62`**: with a global, `InF4D` alone (the pin is `EntryPin4`, at
`lowBound < 2^21`); without globals, F3's slot bound `hn`. -/
theorem EntryPinF4.entryBound_small {q : mcfg dtyp} {s0 : FusedS} (h : EntryPinF4 q s0)
    (hD : Equiv.Corr.InF4D q)
    (hn : q.m_globals = [] →
      16 * (2 + q.m_definitions.length + q.m_declarations.length) < 2 ^ 62) :
    ∃ B, B < 2 ^ 62 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B := by
  by_cases hg : q.m_globals = []
  · obtain ⟨B, hB, hk, hl⟩ := h.entryBound
    have hn := hn hg
    have hlb : Equiv.Ops.MemInvInitF4.lowBound q ≤
        16 * (2 + q.m_definitions.length + q.m_declarations.length) := by
      unfold Equiv.Ops.MemInvInitF4.lowBound
      rw [hg]
      have : (Equiv.Ops.MainEntryF4.declTab
          (q.m_declarations ++ q.m_definitions.map df_prototype)).length ≤
          q.m_declarations.length + q.m_definitions.length := by
        unfold Equiv.Ops.MainEntryF4.declTab
        simp only [List.length_map]
        exact Nat.le_trans (List.length_filter_le _ _) (by simp)
      simp only [List.map_nil, List.sum_nil]
      omega
    refine ⟨B, ?_, hk, hl⟩
    unfold entryB at hB; rw [hg] at hB
    simp only [List.length_nil, Nat.add_zero] at hB
    omega
  · have hs := Equiv.Corr.globalsSmallD_bound (Equiv.Corr.globalsSmallD_of_inF4D hD) hg
    rw [Equiv.Corr.lowBoundD_eq] at hs
    obtain ⟨hk, hl⟩ := (h.elim (fun h => absurd h.2 hg) (fun h => h.1)).bounds
    exact ⟨_, Nat.lt_trans hs (by decide), fun z b hz => (hk z b hz).2, hl⟩

/-- **`Reach4.entryBound` below `2^62`** on an `InF4D` module (`hn` only without globals). -/
theorem Reach4.entryBound_small {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} (h : Reach4 p F x)
    (hD : Equiv.Corr.InF4D (Equiv.Corr.lower p))
    (hn : (Equiv.Corr.lower p).m_globals = [] →
      16 * (2 + (Equiv.Corr.lower p).m_definitions.length +
        (Equiv.Corr.lower p).m_declarations.length) < 2 ^ 62) :
    ∃ fv a s0 x0, VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 ∧
      VSteps4 (Equiv.Corr.lower p) F x0 x ∧ GenvPin (Equiv.Corr.lower p) s0 ∧
      ∃ B, B < 2 ^ 62 ∧ KeysLt (Equiv.Ops.memV s0.1) B ∧ Equiv.Ops.LiveBound.VLive s0.1 < B :=
  let ⟨fv, a, s0, x0, _, he, hs, hp, hg, _⟩ := h
  ⟨fv, a, s0, x0, he, hs, hg, hp.entryBound_small hD hn⟩

/-- **Mutation**: a memory with a byte at `B` is not below `B`. -/
theorem not_keysLt_far {M : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV} {B : Nat}
    (z : Z) {b} (hz : read_byte_raw_mem M z = some b) (hfar : (B : Int) ≤ z.toInt) : ¬ KeysLt M B :=
  fun h => by have := h z b hz; omega

end Equiv.Whole.GlueF4

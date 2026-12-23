import Equiv.Sim.LoadPostF6
import Equiv.Sim.LoadPtrsPostF6

/-!
# A loaded value's leaves at `MemPtrsLive6 … true` (G7 read side)

G7 widens `MemPtrsLive6` with `wild`: at `wild := true` (L0) at a stored
pointer is `MemLeafProv6 true`, which adds Vellvm's wildcard provenance `p.2 = none` (an `inttoptr`
result stored to memory) to F6a's `some [aid]` / `some []`. A wildcard pointer carries no allocation
id (`VPtr.aid?`), so (L1) asks nothing more of it. The four read-side facts `loadSim6`'s `post` reads
from `MemPtrsLive6` (`LoadPostF6.loadPost_livePtr6_mp`, `LoadPtrsPostF6.load_leaf`,
`load_leaf_kind`, `load_aids_logG`) hold at `true` with one change each:

| F6a fact (at `false`) | here (at `true`) | the `p.2 = none` leaf |
|---|---|---|
| `loadPost_livePtr6_mp` (`LivePtr6 … false`) | `loadPost_livePtr6_mpW` (`LivePtr6 … true`) | `NullOrWild6 true`'s 2nd disjunct |
| `load_leaf` (`p.2 = some [] ∨ ∃ a, …`) | `load_leafW` (`NullOrWild6 true p ∨ ∃ a, …`) | the new disjunct |
| `load_leaf_kind` | `load_leaf_kindW` (same conclusion) | not a `(_, some [aid'])` leaf |
| `load_aids_logG` | `load_aids_logGW` (same conclusion) | no allocation id (`dvAids`) |

Each proof is the F6a one with (L0)'s third case added. Rule 6 is in `LoadPostF6WExamples`: the reload
of `PtrFragCanonRangeWildExamples.wildV`'s stored `inttoptr 16` gives a `(16, none)` leaf, which only
the `true` texts admit.

Not here: `InstrF6LoadNoprov.load_valNoprov6` (`loadSim6`'s (f)) is false at `MemF6 … true`. A
wildcard byte faces LLVM2Lean's `.bits` (`PtrBytesFrag … true`), so the reload's LLVM2Lean value is
`.ptr (.noprov 16)` (`LoadPostF6WExamples.ld_wild_noprov`). Its replacement belongs to the
`loadSim6W` delta at `CodeStep6`'s `MemF6 … wild` input (G3), not to these lemmas.
-/

namespace Equiv.Sim.LoadPostF6W

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.LLVMEvents
open Equiv.Bridge (MemMap VPtr)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs mbitPtrs MemPtrsByte6 MemPtrsLive6 AdmAid6)
open Equiv.Whole.GlueF4 (mbAids mbitAids)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.WalkOkF6 (LivePtr6 NullOrWild6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **(e) at `MemPtrsLive6 … true`** (`LoadPostF6.loadPost_livePtr6_mp` at `wild := true`): through
a mapped `(addr, some [aid])`, every pointer leaf of the loaded value is `LivePtr6 … true`. A
wildcard leaf (`p.2 = none`, (L0)'s third case) is `NullOrWild6 true`'s second disjunct. -/
theorem loadPost_livePtr6_mpW {μ : MemMap} {x : VPos} {mem : LLVM2Lean.IR.Mem}
    (hMP : MemPtrsLive6 μ x mem true)
    {dt : dtyp} {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    {σ' : Equiv.Bridge.VState} {v' : dvalue}
    (hι : μ.ι.blockOf aid = some (b, base))
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v')) :
    ∀ q, Equiv.Sim.InstrF3.PtrIn q v' → LivePtr6 μ mem q true := by
  intro q hq
  obtain ⟨bs, hd, hbs⟩ := Equiv.Sim.LoadPtrsF6.load_bytes hr
  rcases Equiv.Sim.LoadPtrsF6.deser_ptrs hd q (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hq) with
    ⟨mb, hmb, hqm⟩ | hnil
  rotate_left
  · exact .inr (.inr (.inr (.inl hnil)))
  obtain ⟨z, o, hz, hac⟩ := hbs mb hmb
  have hB : MemPtrsByte6 μ x mem mb true := by
    refine hMP z mb o hz ?_
    intro k hk hvo
    subst hk
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    have e : k = aid := by
      rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac; exact Equiv.Bridge.Num.N_toNat_inj hac
    subst e
    rw [hvo.2] at hι; cases hι
  obtain ⟨hL0, hL1⟩ := hB
  rcases hL0 q hqm with ⟨a', ha'⟩ | hnil | hwild
  · obtain ⟨hadm, hgc⟩ := hL1 a' (Equiv.Sim.LoadPostF6.mem_mbAids ha' hqm)
    obtain ⟨z', pr⟩ := q
    simp only at ha'; subst ha'
    rcases hadm with hg | hh | ⟨le, b1, k, -, hb1, hk, hhid, -, hkind, hpad⟩
    · obtain ⟨b1, r, k, hb1, hk, hkk⟩ := hg
      obtain ⟨b2, r2, k2, hb2, hk2, hlive, hhid, hpad⟩ := hgc ⟨b1, r, k, hb1, hk, hkk⟩
      rw [hb1] at hb2; cases hb2
      rw [hk] at hk2; cases hk2
      exact .inr (.inr (.inl ⟨z', a', b1, r, k, rfl, hb1, hk, hkk, hlive, hhid, hpad⟩))
    · obtain ⟨b1, r, k, fam, hb1, hk, hkk, hpad, -⟩ := hh
      exact .inr (.inl ⟨z', a', b1, r, k, fam, rfl, hb1, hk, hkk, hpad⟩)
    · exact .inl ⟨z', a', b1, le.base, k, rfl, hb1, hk, hkind, hhid, hpad⟩
  · exact .inr (.inr (.inr (.inl hnil)))
  · exact .inr (.inr (.inr (.inr hwild)))

/-- **A loaded value's pointer leaves at `MemPtrsLive6 … true`** (`LoadPtrsPostF6.load_leaf` at
`wild := true`): through a mapped `(addr, some [aid])`, each leaf has empty or wildcard provenance
(`NullOrWild6 true`), or is `(_, some [a])` for an allocation `a` of a byte owned by `aid`, with
`MemPtrsByte6`'s facts at `a`. -/
theorem load_leafW {μ : MemMap} {x : VPos} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {addr : Z} {aid : N}
    {e} {σ' : Equiv.Bridge.VState} {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m true)
    (hι : μ.ι.blockOf aid = some e)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ p ∈ dvPtrs v, NullOrWild6 true p ∨ ∃ a, p.2 = some [a] ∧
      (AdmAid6 μ x m a ∧ (Equiv.Whole.RelF4.GlobalConstAid μ m a →
        ∃ b r k, μ.ι.blockOf a = some (b, r) ∧ m.meta? b = some k ∧ k.live = .alive ∧
          k.hidden = false ∧ ∀ o, μ.pad b o = false)) ∧
      ∃ z mb, read_byte_raw_mem (Equiv.Ops.memV x.st.1) z = some (mb, some aid) ∧ a ∈ mbAids mb := by
  obtain ⟨bs, hd, hbs⟩ := Equiv.Sim.LoadPtrsF6.load_bytes hr
  intro p hp
  rcases Equiv.Sim.LoadPtrsF6.deser_ptrs hd p hp with ⟨mb, hmb, hpm⟩ | h
  · obtain ⟨z, o, hz, hac⟩ := hbs mb hmb
    have ho : o = some aid := Equiv.Sim.LoadPtrsPostF6.owner_of_access hR hz hac
    subst ho
    have hB : MemPtrsByte6 μ x m mb true :=
      hMP z mb (some aid) hz (fun k hk => by cases hk; exact Equiv.Bridge.VOnly.not_mapped hι)
    rcases hB.1 p hpm with ⟨a, ha⟩ | h | h
    · have hma := Equiv.Sim.LoadPtrsPostF6.mem_mbAids_of_mem_mbPtrs ha hpm
      exact .inr ⟨a, ha, hB.2 a hma, z, mb, hz, hma⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
  · exact .inl (.inl h)

/-- **(g) at `MemPtrsLive6 … true`** (`LoadPtrsPostF6.load_leaf_kind` at `wild := true`, the same
conclusion): the block of a loaded `(_, some [aid'])` leaf's allocation is a stack or heap block, or
an alive, visible global/const block. -/
theorem load_leaf_kindW {μ : MemMap} {x : VPos} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {addr : Z}
    {aid : N} {e} {σ' : Equiv.Bridge.VState} {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m true)
    (hι : μ.ι.blockOf aid = some e)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ addr' aid', Equiv.Sim.InstrF3.PtrIn (addr', some [aid']) v →
      ∀ b base, μ.ι.blockOf aid' = some (b, base) → ∃ k, m.meta? b = some k ∧
        (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
          ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false)) := by
  intro addr' aid' hq b0 base0 hb0
  rcases load_leafW hR hMP hι hr _ (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hq) with
    h | ⟨a, ha, ⟨hadm, hgc⟩, -⟩
  · rcases h with h | h <;> simp at h
  simp only [Option.some.injEq, List.cons.injEq, and_true] at ha; subst ha
  rcases hadm with hG | ⟨b, r, k, fam, hb, hk, hkind, -, -⟩ | ⟨le, b, k, -, hb, hk, -, -, hkind, -⟩
  · obtain ⟨b, r, k, hb, hk, hkind⟩ := hG
    obtain ⟨b', r', k', hb', hk', hl', hh', -⟩ := hgc ⟨b, r, k, hb, hk, hkind⟩
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inr (.inr ⟨hkind, hl', hh'⟩)⟩
  · rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inr (.inl ⟨fam, hkind⟩)⟩
  · rw [hb] at hb0; cases hb0
    exact ⟨k, hk, .inl hkind⟩

/-- **(h) at `MemPtrsLive6 … true`** (`LoadPtrsPostF6.load_aids_logG` at `wild := true`, the same
conclusion): a loaded value's allocations are in `logG` when the operand's allocation is. A wildcard
leaf has no allocation id, so it adds none. -/
theorem load_aids_logGW {μ : MemMap} {q : Vellvm.Syntax.CFG.mcfg dtyp} {x : VPos}
    {m : LLVM2Lean.IR.Mem} {dt : dtyp} {addr : Z} {aid : N} {e} {σ' : Equiv.Bridge.VState}
    {v : dvalue}
    (hR : Equiv.Bridge.MemRel μ x.st.1 m) (hMP : MemPtrsLive6 μ x m true)
    (hMIL : Equiv.Whole.GlueF4.MemInLogG q x)
    (hι : μ.ι.blockOf aid = some e) (hlog : (Equiv.Whole.GlueF4.logG q x aid).isSome = true)
    (hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) x.st.1 =
      .raise_ret (σ', v)) :
    ∀ aid' ∈ dvAids v, (Equiv.Whole.GlueF4.logG q x aid').isSome = true := by
  intro aid' ha
  obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
  rcases load_leafW hR hMP hι hr p hp with h | ⟨a, ha', -, z, mb, hz, hma⟩
  · rcases h with h | h <;> rw [hpa] at h <;> cases h
  rw [hpa] at ha'
  simp only [Option.some.injEq, List.cons.injEq, and_true] at ha'; subst ha'
  exact hMIL z mb aid hz hlog aid' hma

end Equiv.Sim.LoadPostF6W

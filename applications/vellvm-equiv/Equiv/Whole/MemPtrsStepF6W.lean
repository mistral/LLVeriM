import Equiv.Whole.MemPtrsStepF6

/-!
# Store case: `MemPtrsLive6 … wild` across a step

`MemPtrsStepF6` proves that one `VStep6` keeps
`MemPtrsF6Defs.MemPtrsLive6` at `wild := false`. `MemPtrsLive6` has a flag: at `wild := true` a
stored pointer may carry Vellvm's wildcard provenance
(`MemLeafProv6 true`, `p.2 = none`). This file is the same argument at every `wild`, for the parts a
`store` uses: the generic step skeleton (`memKeepsBytes_step` over `MemQ6W`), the stored value's
admissibility (`StoreOk6W`), and its discharge from `RelF6.LocalsLiveF6 … wild`.

* `MemLeafProv6.one` / `.nil`: the two F6a arms hold at every `wild`.
* `memPtrsByte6_monoW` / `MemPtrsLive6.monoW`: `MemPtrsStepF6.memPtrsByte6_mono` / `.mono` at
  `wild` ((L0) is untouched by the side facts).
* `ValOk6W` / `StoreOk6W` / `MemQ6W`: `ValOk6` / `StoreOk6` / `MemQ6` with (L0) at `MemLeafProv6
  wild`. At `wild := false` they reduce definitionally (`valOk6W_false`, `storeOk6W_false`,
  `memQ6W_false`, all `Iff.rfl`).
* `memKeepsBytes_memQ6W`: the `MemKeepsBytes` instance at `MemQ6W … wild`, given `StoreOk6W … wild`
  and `CopyOk6`. The store arm reads the serialised bytes' pointers and aids from the value
  (`ser_ptrs`, `ser_aids`).
* `memPtrsLive6_stepW`: one `VStep6` keeps `MemPtrsLive6 … wild`, given `StoreOk6W … wild` and
  `CopyOk6` (the latter is the memcpy/memmove copy case, not this file's).
* `valOk6_of_atomW` / `storeOk6_ofW`: `StoreOk6W … wild` at a reached F6 position from
  `LocalsLiveF6 … wild`'s (L0)/(L1), `ArgvOnly4` and the globals' `GlobalPtr`s, as `storeOk6_of`. A
  local's wildcard leaf (`LeafProv6 true`'s `p.2 = none`) carries no allocation id, so it adds an
  (L0) disjunct and no (L1) obligation.

No named premise and no new statement of a G3/G7 definition: every definition here is local to this
file and its `false` instance is `MemPtrsStepF6`'s text.

Examples: `ValOk6W` accepts a wildcard pointer value at `true` and refuses it at `false`;
`StoreOk6W` at `true` is not implied by an empty hypothesis (a value with two aids fails it).
-/

namespace Equiv.Whole.MemPtrsStepF6W

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VOnly)
open Equiv.Whole.RelF4 (GlobalConstAid HeapAid)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (mbAids)
open Equiv.Whole.RelF3 (dvAids dvPtrs)
open Equiv.Whole.F6MemTyping
open Equiv.Whole.MemPtrsF6Defs (AdmAid6 mbPtrs MemPtrsByte6 MemPtrsLive6 MemLeafProv6)
open Equiv.Whole.MemPtrsStepF6 (AidMetaKept admAid6_mono CopyOk6 owner_not_vonly mbPtrs_fillB
  mbAids_fillB)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. (L0) at every `wild` -/

/-- A pointer with one allocation id meets (L0) at every `wild`. -/
theorem MemLeafProv6.one {wild : Bool} {p : Equiv.Bridge.VPtr} (h : ∃ aid, p.2 = some [aid]) :
    MemLeafProv6 wild p := by
  cases wild
  · exact .inl h
  · exact .inl h

/-- A pointer with the empty provenance meets (L0) at every `wild`. -/
theorem MemLeafProv6.nil {wild : Bool} {p : Equiv.Bridge.VPtr} (h : p.2 = some []) :
    MemLeafProv6 wild p := by
  cases wild
  · exact .inr h
  · exact .inr (.inl h)

/-- A local's (L0) (`RelF6.LeafProv6 wild`) is the memory's (`MemLeafProv6 wild`). -/
theorem memLeafProv6_of_leafProv6 {wild : Bool} {p : Equiv.Bridge.VPtr}
    (h : Equiv.Whole.RelF6.LeafProv6 wild p) : MemLeafProv6 wild p :=
  (Equiv.Whole.RelF6.memLeafProv6_eq wild p) ▸ h

/-! ## 2. Stability at `wild` -/

/-- **`MemPtrsByte6 … wild` is stable** (`MemPtrsStepF6.memPtrsByte6_mono` at `wild`, the same
proof): (L0) does not read `μ`, `x` or `mem`, and the (L1) part is unchanged. -/
theorem memPtrsByte6_monoW {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem} {mb : memory_byte}
    {wild : Bool} (hle : μ.Le μ') (hm : AidMetaKept mem mem')
    (hg : Equiv.Whole.GlueF4.GlobsKept mem mem') (hl : LogExt x.log x'.log)
    (h : MemPtrsByte6 μ x mem mb wild) : MemPtrsByte6 μ' x' mem' mb wild := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨h0, fun aid ha => ?_⟩
  obtain ⟨hA, hG⟩ := h1 aid ha
  refine ⟨admAid6_mono hle hm hl hA, fun ⟨b', r', k', hb', hk', hkd'⟩ => ?_⟩
  rcases hA with ⟨b0, r0, k0, hb0, hk0, hkd0⟩ | ⟨b, r, k, fam, hb, hk, hkind, -⟩ |
      ⟨le, b, k, -, hb, hk, -, -, hs, -⟩
  · obtain ⟨b, r, k, hb, hk, hlv, hh, hp⟩ := hG ⟨b0, r0, k0, hb0, hk0, hkd0⟩
    rw [hb] at hb0; cases hb0
    rw [hk] at hk0; cases hk0
    obtain ⟨k2, hk2, -, hl2, hh2⟩ := hg _ _ hk hkd0 hlv hh
    exact ⟨_, _, k2, hle.ι _ _ hb, hk2, hl2, hh2, fun o => by rw [hle.pad]; exact hp o⟩
  · rw [hle.ι _ _ hb] at hb'; cases hb'
    rw [hm.kind hk hk', hkind] at hkd'
    rcases hkd' with h | h <;> cases h
  · rw [hle.ι _ _ hb] at hb'; cases hb'
    rw [hm.kind hk hk', hs] at hkd'
    rcases hkd' with h | h <;> cases h

/-- **`MemPtrsLive6 … wild` is stable** (`MemPtrsStepF6.MemPtrsLive6.mono` at `wild`). -/
theorem MemPtrsLive6.monoW {μ μ' : MemMap} {x y : VPos} {mem mem' : Mem} {wild : Bool}
    (hv : Equiv.Whole.F6.vmem y.st.1 = Equiv.Whole.F6.vmem x.st.1)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem wild) : MemPtrsLive6 μ' y mem' wild := by
  intro a mb o hr hn
  rw [hv] at hr
  exact memPtrsByte6_monoW hle hm hg hl (h a mb o hr fun k hk hvo => hn k hk (hle.vo k hvo))

/-! ## 3. The byte predicate and the stored value at `wild` -/

/-- **The memptrs byte predicate at `wild`**: a byte whose owner is not Vellvm-only meets
`MemPtrsByte6 … wild` (`MemPtrsStepF6.MemQ6` at `false`). -/
def MemQ6W (μ : MemMap) (x : VPos) (mem : Mem) (wild : Bool) : memory_byte → Option N → Prop :=
  fun mb o => (∀ k, o = some k → ¬ VOnly μ.ι μ.vo k) → MemPtrsByte6 μ x mem mb wild

theorem memQ6W_false (μ : MemMap) (x : VPos) (mem : Mem) (mb : memory_byte) (o : Option N) :
    MemQ6W μ x mem false mb o ↔ Equiv.Whole.MemPtrsStepF6.MemQ6 μ x mem mb o := Iff.rfl

/-- `MemPtrsLive6 … wild` is `AllBytes` at `MemQ6W … wild`. -/
theorem allBytes_memQ6W_iff (μ : MemMap) (x : VPos) (mem : Mem) (wild : Bool) :
    AllBytes (MemQ6W μ x mem wild) (Equiv.Whole.F6.vmem x.st.1) ↔ MemPtrsLive6 μ x mem wild :=
  Iff.rfl

/-- **A value's pointers and aids are admissible at `wild`** (`MemPtrsStepF6.ValOk6` with (L0) at
`MemLeafProv6 wild`). -/
def ValOk6W (μ : MemMap) (x : VPos) (mem : Mem) (wild : Bool) (v : dvalue) : Prop :=
  (∀ p ∈ dvPtrs v, MemLeafProv6 wild p) ∧
  ∀ aid ∈ dvAids v, AdmAid6 μ x mem aid ∧
    (GlobalConstAid μ mem aid →
      ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
        k.hidden = false ∧ ∀ o, μ.pad b o = false)

theorem valOk6W_false (μ : MemMap) (x : VPos) (mem : Mem) (v : dvalue) :
    ValOk6W μ x mem false v ↔ Equiv.Whole.MemPtrsStepF6.ValOk6 μ x mem v := Iff.rfl

/-- **The stored value is admissible at `wild`** (`MemPtrsStepF6.StoreOk6` at `ValOk6W`). -/
def StoreOk6W (μ : MemMap) (F : FTab) (x : VPos) (mem : Mem) (wild : Bool) : Prop :=
  ∀ (t : dtyp) (ev : Vellvm.Syntax.LLVMAst.exp dtyp) (v : dvalue), StoreSrc F x t ev v →
    F6Typing.noBV v = true ∧ ValOk6W μ x mem wild v

theorem storeOk6W_false (μ : MemMap) (F : FTab) (x : VPos) (mem : Mem) :
    StoreOk6W μ F x mem false ↔ Equiv.Whole.MemPtrsStepF6.StoreOk6 μ F x mem := Iff.rfl

/-- **The `MemKeepsBytes` instance at `MemQ6W … wild`**: a fill byte has no pointer and no aid; a
copied byte's old owner is not Vellvm-only (`CopyOk6`), so it met the predicate; a stored byte's
pointers and aids are the stored value's (`ser_ptrs`, `ser_aids`), which `StoreOk6W … wild`
bounds. -/
theorem memKeepsBytes_memQ6W {μ : MemMap} {F : FTab} {x : VPos} {mem : Mem} {wild : Bool}
    (hS : StoreOk6W μ F x mem wild) (hC : CopyOk6 μ F x) :
    MemKeepsBytes F x (MemQ6W μ x mem wild) := by
  refine ⟨fun mb o hf _ => Equiv.Whole.MemPtrsF6Defs.memPtrsByte6_int μ x mem (mbPtrs_fillB hf)
      (mbAids_fillB hf), fun sp mb o o' hc ha h _ => h (owner_not_vonly (hC sp hc) ha), ?_⟩
  intro t ev v bs mb o hst hbs hm _
  obtain ⟨hn, h0, h1⟩ := hS t ev v hst
  exact ⟨fun q hq => h0 q (ser_ptrs hn hbs mb hm q hq),
    fun aid ha => h1 aid (ser_aids hn hbs mb hm aid ha)⟩

/-- **One `VStep6` keeps `MemPtrsLive6 … wild`** (`MemPtrsStepF6.memPtrsLive6_step` at `wild`): from
a reached position of an `InF6` program whose stored value (if any) is admissible at `wild`
(`StoreOk6W`) and whose copy source (if any) names no Vellvm-only block (`CopyOk6`). -/
theorem memPtrsLive6_stepW {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    {μ μ' : MemMap} {mem mem' : Mem} {wild : Bool}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hxy : Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x y)
    (hS : StoreOk6W μ F x mem wild) (hC : CopyOk6 μ F x)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem wild) : MemPtrsLive6 μ' y mem' wild := by
  have h' : AllBytes (MemQ6W μ x mem wild) (Equiv.Whole.F6.vmem y.st.1) :=
    memKeepsBytes_step (memKeepsBytes_memQ6W hS hC) (memStep_bytes hp hx hxy) h
  intro a mb o hr hn
  exact memPtrsByte6_monoW hle hm hg hl (h' a mb o hr fun k hk hv => hn k hk (hle.vo k hv))

/-! ## 4. `StoreOk6W` at a reached position -/

section StoreAids
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (EvalTo)

/-- **An F5 atom's value is admissible at `wild`** (`MemPtrsStepF6.valOk6_of_atom` with the locals'
(L0) at `LeafProv6 wild`): each pointer leaf is `null`'s (empty provenance), a global's (one aid) or
a local's ((L0) at `wild`; (L1); `ArgvOnly4`'s block facts). -/
theorem valOk6_of_atomW {gl : List global_id} {μ : MemMap} {x : VPos} {mem : Mem} {wild : Bool}
    {t : Option dtyp} {e : exp dtyp} {v : dvalue} (ha : Equiv.Corr.atomD5 gl e = true)
    (hv : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st) t e = some v)
    (hL0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v → ∀ p ∈ dvPtrs v,
      Equiv.Whole.RelF6.LeafProv6 wild p)
    (hL1 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v → ∀ aid ∈ dvAids v,
      AdmAid6 μ x mem aid)
    (hAO : ∀ i v, Equiv.Corr.mentionsD i e = true → Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v →
      ∀ aid ∈ dvAids v, GlobalConstAid μ mem aid →
      ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
        k.hidden = false ∧ ∀ o, μ.pad b o = false)
    (hG : ∀ g ∈ gl, ∀ gv, Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    ValOk6W μ x mem wild v := by
  have hO := Equiv.Whole.WalkCallF5.ptrOrigin_atomVal5 _ _ _ e v ha hv
  refine ⟨fun q hq => ?_, fun aid hk => ?_⟩
  · rcases hO q hq with h | ⟨g, gv, hgm, hg, hq'⟩ | ⟨y, v', -, hy, hq'⟩
    · exact MemLeafProv6.nil h
    · obtain ⟨pv, rfl, addr, aid, -, -, -, rfl, -⟩ := hG g hgm gv hg
      have : q = (addr, some [aid]) := by simpa [dvPtrs] using hq'
      subst this
      exact MemLeafProv6.one ⟨aid, rfl⟩
    · exact memLeafProv6_of_leafProv6 (hL0 y v' hy q hq')
  · obtain ⟨q, hq, hqa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids hk
    rcases hO q hq with h | ⟨g, gv, hgm, hg, hq'⟩ | ⟨y, v', hm, hy, hq'⟩
    · rw [hqa] at h; cases h
    · obtain ⟨pv, rfl, hgp⟩ := hG g hgm gv hg
      obtain ⟨b, r, k, hb, hk', hkind, hlv, hh, hpd⟩ :=
        Equiv.Whole.MemPtrsStepF6.globalLiveAid_of_globalPtr hgp
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hqa hq')
      exact ⟨.inl ⟨b, r, k, hb, hk', hkind⟩, fun _ => ⟨b, r, k, hb, hk', hlv, hh, hpd⟩⟩
    · have hk' := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hqa hq'
      exact ⟨hL1 y v' hy aid hk', hAO y v' hm hy aid hk'⟩

/-- **`StoreOk6W … wild` at a reached F6 position** (`MemPtrsStepF6.storeOk6_of` at `wild`): from
`F6Typing.StoreNoBVAt`, `RelF6.LocalsLiveF6 … wild`'s (L0)/(L1), `ArgvOnly4` at the frame's `argv`
(`ArgvFrame`) and the globals' `GlobalPtr`s. -/
theorem storeOk6_ofW {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem}
    {ρ : LLVM2Lean.IR.Env} {ex : Option local_id} {wild : Bool}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x) (hB : F6Typing.StoreNoBVAt F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem wild) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : Equiv.Whole.MemPtrsStepF6.ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    StoreOk6W μ F x mem wild := by
  intro t ev v hst
  obtain ⟨id, pa, anns, md, c, hc, hev⟩ := hst
  refine ⟨hB id t ev pa anns md c v hc hev, ?_⟩
  have ha := Equiv.Whole.MemPtrsStepF6.store_atomD5 hp hx hc
  have hv := F6MemTyping.atomVal5_of_vrun _ _ t ev ha _ _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
  refine valOk6_of_atomW ha hv hL.1 hL.2.2.1 (fun y v' hm hy => hAO y v' hy fun he => ?_) hG
  obtain ⟨d, hd, hbm, hy'⟩ := hex y he
  have := Equiv.Whole.MemPtrsStepF6.head_not_mentions_argv hp hx hc hd hbm hy'
  simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
  rw [this.1] at hm; cases hm

end StoreAids

/-! ## 5. Rule 6 -/

namespace Examples

/-- A wildcard pointer value. -/
def wildV : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, none))

/-- Instance: at `wild := true`, a stored wildcard pointer meets (L0) (it has no aid, so (L1) is
vacuous). -/
example (μ : MemMap) (x : VPos) (mem : Mem) : ValOk6W μ x mem true wildV :=
  ⟨fun q hq => by simp [wildV, dvPtrs] at hq; subst hq; exact .inr (.inr rfl),
    fun aid ha => by simp [wildV, dvAids, Equiv.Bridge.VPtr.aid?] at ha⟩

/-- Mutation: at `wild := false` the same value fails (L0), so the flag is load-bearing. -/
example (μ : MemMap) (x : VPos) (mem : Mem) : ¬ ValOk6W μ x mem false wildV := by
  rintro ⟨h0, -⟩
  rcases h0 (Z.ofInt 16, none) (by simp [wildV, dvPtrs]) with ⟨aid, h⟩ | h <;> cases h

/-- Mutation: a pointer naming two allocations fails (L0) at `wild := true` too. -/
example (μ : MemMap) (x : VPos) (mem : Mem) :
    ¬ ValOk6W μ x mem true (DVALUE_Base (DVALUE_Pointer (Z.ofInt 16, some [N.ofNat 1, N.ofNat 2]))) := by
  rintro ⟨h0, -⟩
  rcases h0 (Z.ofInt 16, some [N.ofNat 1, N.ofNat 2]) (by simp [dvPtrs]) with ⟨aid, h⟩ | h | h <;>
    simp at h

end Examples

end Equiv.Whole.MemPtrsStepF6W

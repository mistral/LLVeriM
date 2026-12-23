import Equiv.Whole.F6MemTypingPtrs
import Equiv.Whole.MemPtrsEntryF6
import Equiv.Whole.CallDefF5Aux
import Equiv.Whole.RelF6
import Equiv.Corr.FactsF6
import Equiv.Whole.GlueF6Step

/-!
# Step half: `MemPtrsLive6` is kept by every `VStep6`

The memory half of `R_F6`'s pointer invariant: `MemPtrsF6Defs.MemPtrsLive6`
(every Vellvm memory byte whose owner is not Vellvm-only has (L0)-shaped pointers and admissible
allocation ids, `AdmAid6`, with `ArgvOnly4`'s block facts for a global/const one) is an instance of
the generic memory-keeping split (`F6MemTyping.memKeepsBytes_step` / `memStep_bytes`).

* `admAid6_mono`: `AdmAid6` is kept when `μ` grows (`MemMap.Le`), the log grows (`LogExt`) and every
  old block keeps its fixed fields and its `hidden` flag (`AidMetaKept`).
* `memPtrsByte6_mono`: so is `MemPtrsByte6`, given also `GlueF4.GlobsKept` (a global/const block stays
  alive and visible).
* `MemQ6 μ x mem mb o`: the byte predicate, "if `o` is not Vellvm-only then `MemPtrsByte6`".
  `AllBytes (MemQ6 μ x mem) (vmem x.st.1)` is `MemPtrsLive6 μ x mem` (`allBytes_memQ6_iff`, `Iff.rfl`).
  Its owner premise is kept when `μ` grows because `MemMap.Le.vo` keeps `VOnly`.
* `memKeepsBytes_memQ6`: the `MemKeepsBytes` instance. A fill byte carries no pointer; a copied byte
  keeps the predicate because its source pointer's provenance (`CopyOk6`: empty, or one non-Vellvm-only
  aid) lets it access only bytes of non-Vellvm-only owners; a stored byte's pointers and aids are the
  stored value's (`ser_ptrs`, `ser_aids`), which `StoreOk6` bounds (`ValOk6`).
* `memPtrsLive6_step`: one `VStep6` from a reached position of an `InF6` program keeps
  `MemPtrsLive6` and moves it to `y`, `μ'` and `mem'`, given `StoreOk6`, `CopyOk6` and the side facts.
* `storeOk6_of` / `copyOk6_of`: `StoreOk6` and `CopyOk6` at a reached F6 position from `R_F6`'s
  conjuncts: `F6Typing.StoreNoBVAt` (the stored value has no `DVALUE_B` leaf), `RelF6.LocalsLiveF6`,
  `RelF4.ArgvOnly4` at the frame's `argvOf d` (the stored operand does not mention `argv`,
  `FragX.argvUnused`) and the globals' `GlobalPtr`s.
* `memPtrsLive6_step'`: the step with `StoreOk6`/`CopyOk6` discharged.
* Section 2: `AidMetaKept` and `GlobsKept` across each LLVM2Lean memory operation of F6's steps.
-/

namespace Equiv.Whole.MemPtrsStepF6

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VOnly)
open Equiv.Whole.RelF4 (GlobalConstAid HeapAid)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt)
open Equiv.Whole.GlueF4 (mbAids)
open Equiv.Whole.RelF3 (dvAids dvPtrs)
open Equiv.Whole.F6MemTyping
open Equiv.Whole.MemPtrsF6Defs (AdmAid6 mbPtrs MemPtrsByte6 MemPtrsLive6)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. `AdmAid6` and its stability -/

/-- **Every old block keeps its fixed fields and its `hidden` flag** (what `AidOk` reads). -/
def AidMetaKept (mem mem' : Mem) : Prop :=
  ∀ b k, mem.meta? b = some k → ∃ k', mem'.meta? b = some k' ∧ k'.fixed = k.fixed ∧ k'.hidden = k.hidden

theorem AidMetaKept.of_metaKept {mem mem' : Mem} (h : Equiv.Whole.RelF3.MetaKept mem mem') :
    AidMetaKept mem mem' :=
  fun b k hk => ⟨k, h.1 b k hk, rfl, rfl⟩

theorem AidMetaKept.refl (mem : Mem) : AidMetaKept mem mem := fun _ k hk => ⟨k, hk, rfl, rfl⟩

theorem AidMetaKept.trans {m1 m2 m3 : Mem} (h1 : AidMetaKept m1 m2) (h2 : AidMetaKept m2 m3) :
    AidMetaKept m1 m3 := by
  intro b k hk
  obtain ⟨k2, hk2, hf2, hh2⟩ := h1 b k hk
  obtain ⟨k3, hk3, hf3, hh3⟩ := h2 b k2 hk2
  exact ⟨k3, hk3, hf3.trans hf2, hh3.trans hh2⟩

/-- **An F6 code step's record keep keeps the aid metadata** (`WalkOkF6`'s `hmeta`): `RecKeep6` changes
only `escaped`, and `live` for a freed heap block, so `fixed` and `hidden` are kept (the pattern of
`GlueF6Step.RecKeep6.fixedKept`). -/
theorem aidMetaKept_of_recKeep6 {m m' : Mem} (h : Equiv.Whole.GlueF6Step.RecKeep6 m m') : AidMetaKept m m' := by
  intro b k hk
  obtain ⟨k', hk', e⟩ := h b k hk
  refine ⟨k', hk', ?_, ?_⟩
  · rcases e with e | ⟨-, -, e⟩
    · exact (congrArg LLVM2Lean.IR.BlockMeta.fixed e : _)
    · exact (congrArg LLVM2Lean.IR.BlockMeta.fixed e : _)
  · rcases e with e | ⟨-, -, e⟩
    · exact (congrArg LLVM2Lean.IR.BlockMeta.hidden e : _)
    · exact (congrArg LLVM2Lean.IR.BlockMeta.hidden e : _)

/-- An old block's kind is kept (`AidMetaKept` keeps the fixed fields). -/
theorem AidMetaKept.kind {mem mem' : Mem} (h : AidMetaKept mem mem') {b : LLVM2Lean.IR.BlockId}
    {k k' : LLVM2Lean.IR.BlockMeta} (hk : mem.meta? b = some k) (hk' : mem'.meta? b = some k') :
    k'.kind = k.kind := by
  obtain ⟨k'', hk'', hf, -⟩ := h b k hk
  rw [hk'] at hk''; cases hk''
  rw [← hf]

/-- **`AdmAid6` is stable**: `μ` grows, the log grows, and every old block
keeps its fixed fields (kind) and its `hidden` flag. -/
theorem admAid6_mono {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : AidMetaKept mem mem') (hl : LogExt x.log x'.log) (h : AdmAid6 μ x mem aid) :
    AdmAid6 μ' x' mem' aid := by
  rcases h with ⟨b, r, k, hb, hk, hkind⟩ | ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ |
      ⟨le, b, k, hlg, hb, hk, hh, hro, hs, hpad⟩
  · obtain ⟨k', hk', hf, -⟩ := hm b k hk
    have : k'.kind = k.kind := by show k'.fixed.kind = k.fixed.kind; rw [hf]
    exact .inl ⟨b, r, k', hle.ι _ _ hb, hk', this ▸ hkind⟩
  · obtain ⟨k', hk', hf, -⟩ := hm b k hk
    have : k'.kind = k.kind := by show k'.fixed.kind = k.fixed.kind; rw [hf]
    obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.mp hlog
    exact .inr (.inl ⟨b, r, k', fam, hle.ι _ _ hb, hk', this.trans hkind, by rw [hle.pad]; exact hpad,
      by rw [hl aid le hle']; rfl⟩)
  · obtain ⟨k', hk', hf, hh'⟩ := hm b k hk
    have : k'.kind = k.kind := by show k'.fixed.kind = k.fixed.kind; rw [hf]
    refine .inr (.inr ⟨le, b, k', hl aid le hlg, hle.ι _ _ hb, hk', hh'.trans hh, ?_, this.trans hs,
      by rw [hle.pad]; exact hpad⟩)
    simp only [LLVM2Lean.IR.BlockMeta.readOnly] at hro ⊢
    rw [this]; exact hro

/-! ## 2. The side facts across LLVM2Lean's memory operations

`AidMetaKept` (fixed fields and `hidden` of every old block) and `GlueF4.GlobsKept` hold across each
memory operation F6's steps perform: a write of bytes, a function entry (`pushFrame`) and exit
(`popFrame`: only `live` changes), `alloca`/`malloc` (a new block, the others unchanged) and `free`
(only `live` changes). -/

/-- **Only `live` changes**: every old block is still there with the same fixed fields and `hidden`. -/
theorem AidMetaKept.of_live {mem mem' : Mem}
    (h : ∀ b k, mem.meta? b = some k → ∃ l, mem'.meta? b = some { k with live := l } ∨ mem'.meta? b = some k) :
    AidMetaKept mem mem' := by
  intro b k hk
  obtain ⟨l, h | h⟩ := h b k hk
  · exact ⟨_, h, rfl, rfl⟩
  · exact ⟨k, h, rfl, rfl⟩

theorem AidMetaKept.of_meta {mem mem' : Mem} (h : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) :
    AidMetaKept mem mem' := fun b k hk => ⟨k, h b k hk, rfl, rfl⟩

theorem AidMetaKept.writeBytes (mem : Mem) (b : LLVM2Lean.IR.BlockId) (o : Nat) (bs : List LLVM2Lean.IR.Byte) :
    AidMetaKept mem (mem.writeBytes b o bs) :=
  .of_meta fun b' k hk => by rw [LLVM2Lean.IR.Mem.meta?_writeBytes]; exact hk

theorem AidMetaKept.pushFrame (mem : Mem) : AidMetaKept mem mem.pushFrame :=
  .of_meta fun _ _ hk => hk

theorem AidMetaKept.popFrame {mem mem' : Mem} (hp : mem.popFrame = .ok mem') : AidMetaKept mem mem' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro b k hk
  rw [← Option.mem_def] at hk
  have := LLVM2Lean.IR.Mem.meta?_popFrame hf hp b
  rw [Option.mem_def.mp hk] at this
  by_cases hb : b ∈ fr.blks
  · simp only [hb, ↓reduceIte, Option.map_some] at this
    exact ⟨_, this, rfl, rfl⟩
  · simp only [hb, ↓reduceIte, Option.map_some] at this
    exact ⟨k, this, rfl, rfl⟩

theorem AidMetaKept.setLive (mem : Mem) (b0 : LLVM2Lean.IR.BlockId) (l : LLVM2Lean.IR.Live) :
    AidMetaKept mem (mem.setLive b0 l) := by
  intro b k hk
  rw [LLVM2Lean.IR.Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta]
  split
  · rw [hk]; exact ⟨_, rfl, rfl, rfl⟩
  · exact ⟨k, hk, rfl, rfl⟩

theorem AidMetaKept.alloca {mem mem' : Mem} {size align c : Nat} {d : Bool} {p : LLVM2Lean.IR.Ptr}
    (hA : mem.alloca size align d c = .ok (p, mem')) : AidMetaKept mem mem' := by
  refine .of_meta fun b k hk => ?_
  have hne : b ≠ p.blk := fun e => by
    rw [e, (LLVM2Lean.IR.Mem.alloca_fresh hA).2.1] at hk; cases hk
  rw [LLVM2Lean.IR.Mem.meta?_alloca hA hne]; exact hk

theorem AidMetaKept.malloc {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {size align c : Nat} {s : Bool}
    {p : LLVM2Lean.IR.Ptr} (hw : 0 < mem.blocks.size) (hM : mem.malloc fam size align s c = .ok (p, mem')) :
    AidMetaKept mem mem' := by
  by_cases hp : p = LLVM2Lean.IR.Ptr.null
  · subst hp; rw [LLVM2Lean.IR.Mem.malloc_null hM hw]; exact .refl _
  obtain ⟨-, hnone, -, hold, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hM hp
  refine .of_meta fun b k hk => ?_
  have hne : b ≠ p.blk := fun e => by rw [e, hnone] at hk; cases hk
  rw [hold b hne]; exact hk

theorem AidMetaKept.free {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hF : mem.free fam p = .ok mem') : AidMetaKept mem mem' := by
  rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact .refl _
  · exact .setLive _ _ _

section GlobsKept
open Equiv.Whole.GlueF4 (GlobsKept)

theorem globsKept_of_meta {mem mem' : Mem} (h : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) :
    GlobsKept mem mem' := fun b k hk _ hl hh => ⟨k, h b k hk, rfl, hl, hh⟩

theorem globsKept_writeBytes (mem : Mem) (b : LLVM2Lean.IR.BlockId) (o : Nat) (bs : List LLVM2Lean.IR.Byte) :
    GlobsKept mem (mem.writeBytes b o bs) :=
  globsKept_of_meta fun b' k hk => by rw [LLVM2Lean.IR.Mem.meta?_writeBytes]; exact hk

theorem globsKept_pushFrame (mem : Mem) : GlobsKept mem mem.pushFrame := globsKept_of_meta fun _ _ hk => hk

theorem globsKept_alloca {mem mem' : Mem} {size align c : Nat} {d : Bool} {p : LLVM2Lean.IR.Ptr}
    (hA : mem.alloca size align d c = .ok (p, mem')) : GlobsKept mem mem' := by
  refine globsKept_of_meta fun b k hk => ?_
  have hne : b ≠ p.blk := fun e => by
    rw [e, (LLVM2Lean.IR.Mem.alloca_fresh hA).2.1] at hk; cases hk
  rw [LLVM2Lean.IR.Mem.meta?_alloca hA hne]; exact hk

theorem globsKept_malloc {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {size align c : Nat} {s : Bool}
    {p : LLVM2Lean.IR.Ptr} (hw : 0 < mem.blocks.size) (hM : mem.malloc fam size align s c = .ok (p, mem')) :
    GlobsKept mem mem' := by
  by_cases hp : p = LLVM2Lean.IR.Ptr.null
  · subst hp; rw [LLVM2Lean.IR.Mem.malloc_null hM hw]; exact GlobsKept.refl _
  obtain ⟨-, hnone, -, hold, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hM hp
  refine globsKept_of_meta fun b k hk => ?_
  have hne : b ≠ p.blk := fun e => by rw [e, hnone] at hk; cases hk
  rw [hold b hne]; exact hk

/-- **`setLive` of a block that is not global/const** keeps `GlobsKept`. -/
theorem globsKept_setLive {mem : Mem} {b0 : LLVM2Lean.IR.BlockId} {l : LLVM2Lean.IR.Live}
    (hb0 : ∀ k, mem.meta? b0 = some k → k.kind ≠ .global ∧ k.kind ≠ .const) :
    GlobsKept mem (mem.setLive b0 l) := by
  intro b k hk hg hl hh
  rw [LLVM2Lean.IR.Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta]
  split
  · rename_i e; subst e
    obtain ⟨h1, h2⟩ := hb0 k hk
    rcases hg with hg | hg
    · exact absurd hg h1
    · exact absurd hg h2
  · exact ⟨k, hk, rfl, hl, hh⟩

/-- **`free`** (only a heap block becomes `freed`). -/
theorem globsKept_free {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hF : mem.free fam p = .ok mem') : GlobsKept mem mem' := by
  cases p with
  | val q =>
    by_cases hq : q = LLVM2Lean.IR.Ptr.null
    · subst hq; rw [LLVM2Lean.IR.Mem.free_null] at hF; cases hF; exact GlobsKept.refl _
    · obtain ⟨k, hk, -, -, hheap, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hF hq
      exact globsKept_setLive fun k' hk' => by
        rw [hk] at hk'; cases hk'; rw [hheap]; exact ⟨nofun, nofun⟩
  | _ =>
    rcases LLVM2Lean.IR.MemInst.free_ok hF with rfl | ⟨q, k, he, -⟩
    · exact GlobsKept.refl _
    · cases he

/-- **`popFrame`**, when no block of the popped frame is global/const (`StackOwned`'s frames own
stack blocks only). -/
theorem globsKept_popFrame {mem mem' : Mem} (hp : mem.popFrame = .ok mem')
    (hfr : ∀ fr frs, mem.frames = fr :: frs → ∀ b ∈ fr.blks, ∀ k, mem.meta? b = some k →
      k.kind ≠ .global ∧ k.kind ≠ .const) :
    GlobsKept mem mem' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro b k hk hg hl hh
  have := LLVM2Lean.IR.Mem.meta?_popFrame hf hp b
  rw [hk] at this
  by_cases hb : b ∈ fr.blks
  · obtain ⟨h1, h2⟩ := hfr fr frs hf b hb k hk
    rcases hg with hg | hg
    · exact absurd hg h1
    · exact absurd hg h2
  · simp only [hb, ↓reduceIte, Option.map_some] at this
    exact ⟨k, this, rfl, hl, hh⟩

end GlobsKept

/-! ## 3. The global/const disjunct with liveness (the final `AdmAid6`'s form)

The final def (`MemPtrsF6Defs`) asks of a global/const aid that its block is also alive, visible
and unpadded (`argv`'s blocks are of this kind, so no exemption is needed). Global and const blocks
are never freed or hidden: `GlueF4.GlobsKept` (kind, `alive`, `hidden = false` kept for every alive,
visible global/const block) is `CalleeKeep6`'s second conjunct, and every memory operation keeps it
. -/

/-- **A live, visible, unpadded global/const block** (`LocalsLive4.GlobalPtr`'s block facts). -/
def GlobalLiveAid (μ : MemMap) (mem : Mem) (aid : N) : Prop :=
  ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ (k.kind = .global ∨ k.kind = .const) ∧
    k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false

theorem globalLiveAid_mono {μ μ' : MemMap} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : Equiv.Whole.GlueF4.GlobsKept mem mem') (h : GlobalLiveAid μ mem aid) :
    GlobalLiveAid μ' mem' aid := by
  obtain ⟨b, r, k, hb, hk, hkind, hl, hh, hp⟩ := h
  obtain ⟨k', hk', hkk, hl', hh'⟩ := hm b k hk hkind hl hh
  exact ⟨b, r, k', hle.ι _ _ hb, hk', hkk ▸ hkind, hl', hh', fun o => by rw [hle.pad]; exact hp o⟩

theorem GlobalLiveAid.globalConstAid {μ : MemMap} {mem : Mem} {aid : N} (h : GlobalLiveAid μ mem aid) :
    GlobalConstAid μ mem aid := by
  obtain ⟨b, r, k, hb, hk, hkind, -⟩ := h
  exact ⟨b, r, k, hb, hk, hkind⟩

/-- **A `GlobalPtr`'s aid is a `GlobalLiveAid`.** -/
theorem globalLiveAid_of_globalPtr {μ : MemMap} {mem : Mem} {pv : Equiv.Bridge.VPtr} {aid : N}
    (h : Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) (ha : aid ∈ dvAids (DVALUE_Base (DVALUE_Pointer pv))) :
    GlobalLiveAid μ mem aid := by
  obtain ⟨addr, aid', b, base, k, rfl, hb, hk, hkind, hl, hh, hp⟩ := h
  have : aid = aid' := by simpa [dvAids, Equiv.Bridge.VPtr.aid?] using ha
  subst this
  exact ⟨b, base, k, hb, hk, hkind, hl, hh, hp⟩

/-! ## 4. The byte predicate, the `MemKeepsBytes` instance and the step -/

/-- **`MemPtrsByte6` is stable**: `AdmAid6` by `admAid6_mono`; a global/const block stays alive,
visible and unpadded (`GlobsKept`, `MemMap.Le.pad`), and a heap or stack block does not become one
(`AidMetaKept` keeps the kind, `μ` keeps the block). -/
theorem memPtrsByte6_mono {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem} {mb : memory_byte}
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log x'.log) (h : MemPtrsByte6 μ x mem mb) : MemPtrsByte6 μ' x' mem' mb := by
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

/-- **`MemPtrsLive6` is stable**: over the same Vellvm memory, when `μ`
grows (`MemMap.Le`, whose `vo` part keeps a non-Vellvm-only owner so), every old block keeps its kind
and `hidden` flag (`AidMetaKept`), global/const blocks stay alive and visible (`GlobsKept`) and the
log grows. -/
theorem MemPtrsLive6.mono {μ μ' : MemMap} {x y : VPos} {mem mem' : Mem}
    (hv : Equiv.Whole.F6.vmem y.st.1 = Equiv.Whole.F6.vmem x.st.1)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem) : MemPtrsLive6 μ' y mem' := by
  intro a mb o hr hn
  rw [hv] at hr
  exact memPtrsByte6_mono hle hm hg hl (h a mb o hr fun k hk hvo => hn k hk (hle.vo k hvo))

/-- An admissible aid is mapped (each `AdmAid6` disjunct names its block). -/
theorem AdmAid6.mapped {μ : MemMap} {x : VPos} {mem : Mem} {aid : N} (h : AdmAid6 μ x mem aid) :
    ∃ e, μ.ι.blockOf aid = some e := by
  rcases h with ⟨b, r, -, hb, -⟩ | ⟨b, r, -, -, hb, -⟩ | ⟨le, b, -, -, hb, -⟩
  · exact ⟨_, hb⟩
  · exact ⟨_, hb⟩
  · exact ⟨_, hb⟩

/-- **The memptrs byte predicate**: a byte whose owner is not Vellvm-only meets `MemPtrsByte6`. -/
def MemQ6 (μ : MemMap) (x : VPos) (mem : Mem) : memory_byte → Option N → Prop :=
  fun mb o => (∀ k, o = some k → ¬ VOnly μ.ι μ.vo k) → MemPtrsByte6 μ x mem mb

/-- `MemPtrsLive6` is `AllBytes` at `MemQ6`. -/
theorem allBytes_memQ6_iff (μ : MemMap) (x : VPos) (mem : Mem) :
    AllBytes (MemQ6 μ x mem) (Equiv.Whole.F6.vmem x.st.1) ↔ MemPtrsLive6 μ x mem := Iff.rfl

/-- **A value's pointers and aids are admissible**: what `MemPtrsByte6` asks of every byte of the
value's serialisation ((L0), `AdmAid6`, `ArgvOnly4`'s block facts). -/
def ValOk6 (μ : MemMap) (x : VPos) (mem : Mem) (v : dvalue) : Prop :=
  (∀ p ∈ dvPtrs v, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  ∀ aid ∈ dvAids v, AdmAid6 μ x mem aid ∧
    (GlobalConstAid μ mem aid →
      ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
        k.hidden = false ∧ ∀ o, μ.pad b o = false)

/-- **The stored value is admissible** (if `x`'s head is a `store`): no `DVALUE_B` leaf, and
`ValOk6`. -/
def StoreOk6 (μ : MemMap) (F : FTab) (x : VPos) (mem : Mem) : Prop :=
  ∀ (t : dtyp) (ev : Vellvm.Syntax.LLVMAst.exp dtyp) (v : dvalue), StoreSrc F x t ev v →
    F6Typing.noBV v = true ∧ ValOk6 μ x mem v

/-- **The copy source names no Vellvm-only block** (if `x`'s head is a `memcpy`/`memmove`): its
provenance is empty or one allocation id that is not Vellvm-only. -/
def CopyOk6 (μ : MemMap) (F : FTab) (x : VPos) : Prop :=
  ∀ sp, CopySrc F x sp → sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ ¬ VOnly μ.ι μ.vo aid

/-- A fill byte has no pointer. -/
theorem mbPtrs_fillB {mb : memory_byte} (h : Equiv.Whole.RelF4.LibInv.FillB mb) : mbPtrs mb = [] := by
  rcases h with ⟨v, rfl⟩ | rfl
  · rfl
  · exact mbPtrs_poison

/-- A fill byte has no allocation id. -/
theorem mbAids_fillB {mb : memory_byte} (h : Equiv.Whole.RelF4.LibInv.FillB mb) : mbAids mb = [] := by
  rcases h with ⟨v, rfl⟩ | rfl
  · rfl
  · exact mbAids_poison

/-- **The owner of a byte a `CopyOk6` source may access is not Vellvm-only.** -/
theorem owner_not_vonly {μ : MemMap} {sp : Equiv.Bridge.VPtr} {o : Option N}
    (hs : sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ ¬ VOnly μ.ι μ.vo aid)
    (hac : Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true) :
    ∀ k, o = some k → ¬ VOnly μ.ι μ.vo k := by
  rintro k rfl
  rcases hs with h | ⟨aid, h, hv⟩
  · rw [h] at hac
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
  · rw [h] at hac
    simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    have e : k = aid := by
      rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac; exact Equiv.Bridge.Num.N_toNat_inj hac
    exact e ▸ hv

/-- **The `MemKeepsBytes` instance at `MemQ6`**: a fill byte has no pointer
and no aid; a copied byte's old owner is not Vellvm-only (`CopyOk6`, `owner_not_vonly`), so it met
`MemPtrsByte6`; a stored byte's pointers and aids are the stored value's (`ser_ptrs`, `ser_aids`),
which `StoreOk6` bounds. -/
theorem memKeepsBytes_memQ6 {μ : MemMap} {F : FTab} {x : VPos} {mem : Mem}
    (hS : StoreOk6 μ F x mem) (hC : CopyOk6 μ F x) : MemKeepsBytes F x (MemQ6 μ x mem) := by
  refine ⟨fun mb o hf _ => Equiv.Whole.MemPtrsF6Defs.memPtrsByte6_int μ x mem (mbPtrs_fillB hf)
      (mbAids_fillB hf), fun sp mb o o' hc ha h _ => h (owner_not_vonly (hC sp hc) ha), ?_⟩
  intro t ev v bs mb o hst hbs hm _
  obtain ⟨hn, h0, h1⟩ := hS t ev v hst
  exact ⟨fun q hq => h0 q (ser_ptrs hn hbs mb hm q hq), fun aid ha => h1 aid (ser_aids hn hbs mb hm aid ha)⟩

/-- **One `VStep6` keeps `MemPtrsLive6`**: from a reached
position of an `InF6` program whose stored value (if any) is admissible (`StoreOk6`) and whose copy
source (if any) names no Vellvm-only block (`CopyOk6`), across a step that extends `μ`, keeps every
old block's kind and `hidden` flag (`AidMetaKept`), keeps global/const blocks alive and visible
(`GlobsKept`) and extends the log. -/
theorem memPtrsLive6_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    {μ μ' : MemMap} {mem mem' : Mem}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hxy : Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x y)
    (hS : StoreOk6 μ F x mem) (hC : CopyOk6 μ F x)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem) : MemPtrsLive6 μ' y mem' := by
  have h' : AllBytes (MemQ6 μ x mem) (Equiv.Whole.F6.vmem y.st.1) :=
    memKeepsBytes_step (memKeepsBytes_memQ6 hS hC) (memStep_bytes hp hx hxy) h
  intro a mb o hr hn
  exact memPtrsByte6_mono hle hm hg hl (h' a mb o hr fun k hk hv => hn k hk (hle.vo k hv))

section StoreAids
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (EvalTo)

/-! ## 5. `StoreOk6` and `CopyOk6` at a reached position -/

open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Equiv.Fragment Equiv.FragX Equiv.Corr Equiv.Corr.Lower in
/-- **An instruction of a block of `lower p`** is the lowering of an F`k` instruction, checked in
`fxfr?`'s environment, whose globals are `p`'s (`F6MemTyping.lower_head_instrX` with `envX.gl`). -/
theorem lower_head_instrX_gl {k : Nat} {fr : Bool} {p : Equiv.Fragment.Prog} (h : Equiv.FragX.fxfr? k fr p = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {b : block dtyp}
    (hb : b ∈ d.df_instrs.blks) {i : (instr_id × instr dtyp) × List (metadata dtyp)}
    (hi : i ∈ b.blk_code) :
    ∃ (env : List (ident × typ)) (G : Equiv.Corr.Lower.GR) (C : Equiv.Corr.Lower.CA) (envX : Equiv.FragX.Env)
      (ha : Bool) (id : instr_id) (ins : instr typ),
      i.1 = (id, Vellvm.Syntax.Traversal.tfmap (T := instr) (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)
        (Vellvm.Syntax.ModuleRefs.resolve_instr G C ins)) ∧
      Equiv.FragX.instrX k fr envX ha (id, ins) = true ∧ envX.gl = Equiv.Corr.globNamesD (Equiv.Corr.lower p) := by
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  unfold Equiv.FragX.fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := h
  rw [Equiv.Corr.Lower.lower_defs] at hd
  simp only [List.mem_map] at hd
  obtain ⟨d0, hd0, rfl⟩ := hd
  rw [Equiv.Whole.BaFX.lowerDef_blks] at hb
  simp only [List.map_map, List.mem_map, Function.comp] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hX := hdefs d0 hd0
  unfold Equiv.FragX.defX at hX
  simp only at hX
  generalize (if Equiv.Fragment.isMain d0.df_prototype.dc_name = true then _ else _) = rt? at hX
  rcases rt? with _ | rt
  · simp at hX
  simp only [Bool.and_eq_true, List.all_eq_true] at hX
  have hbX := hX.1.1.2 b0 hb0
  rw [Equiv.Whole.BaFX.annotate_eq _ _ (by
    have := Equiv.Whole.BaFX.blockX_not_ibr hbX
    intro v brs fn
    exact Equiv.Whole.BaFX.resolve_term_ibr _ _ _ (by simpa [Vellvm.Syntax.ModuleRefs.resolve_block] using this) v brs fn)] at hi
  rcases b0 with ⟨bid, phis, code, tm, cm⟩
  simp only [Equiv.FragX.blockX, Bool.and_eq_true, List.all_eq_true] at hbX
  simp only [Vellvm.Syntax.ModuleRefs.resolve_block, Vellvm.Syntax.Traversal.tfmap, List.map_map,
    List.mem_map] at hi
  obtain ⟨⟨⟨id, ins⟩, md⟩, hm, rfl⟩ := hi
  refine ⟨(resolve_module_refs p).flatMap type_defs_of, attribute_groups p, callee_attrs p, _, _, id, ins, ?_,
    (hbX.1.2 _ hm).1, rfl⟩
  simp only [endo_iid]
  rfl

/-- **The value operand of a reached F6 `store` is an F5 atom over `lower p`'s globals** (`atomD5`,
from `instrX 6`). -/
theorem store_atomD5 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    {id : instr_id} {t : dtyp} {ev : exp dtyp} {pa : dtyp × exp dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c) :
    Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) ev = true := by
  obtain ⟨d, hd, b, hb, hi⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  obtain ⟨env, G, C, envX, ha, id', ins, hi1, hX, hgl⟩ := lower_head_instrX_gl hp hd hb hi
  rw [← hgl]
  simp only [Prod.mk.injEq] at hi1
  obtain ⟨rfl, hins⟩ := hi1
  simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
  cases ins with
  | INSTR_Store v pa0 anns0 =>
    rcases v with ⟨t0, v0⟩
    simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap,
      instr.INSTR_Store.injEq, Prod.mk.injEq] at hins
    obtain ⟨⟨-, rfl⟩, -, -⟩ := hins
    cases id with
    | IId _ => rcases hX with (h | h) | ⟨-, h⟩ <;> simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
    | IVoid n =>
      rcases hX with (h | h) | ⟨-, h⟩
      · simp [Equiv.Fragment.instrOk] at h
      · simp at h
      simp only [Equiv.FragX.instrF3, Bool.and_eq_true] at h
      exact Equiv.Corr.LowerF5.atomD5_ft env envX.gl v0 (F6MemTyping.atomX6_5 _ _ h.1.1.1.2)
  | _ => simp [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap] at hins

/-- **An F5 atom's value is admissible** (`ptrOrigin_atomVal5`): each pointer leaf is `null`'s, a
global's (`GlobalPtr`, so a live visible unpadded global/const block) or a local's ((L0), (L1), and
`ArgvOnly4`'s block facts for a local the operand mentions). -/
theorem valOk6_of_atom {gl : List global_id} {μ : MemMap} {x : VPos} {mem : Mem} {t : Option dtyp}
    {e : exp dtyp} {v : dvalue} (ha : Equiv.Corr.atomD5 gl e = true)
    (hv : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st) t e = some v)
    (hL0 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v → ∀ p ∈ dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hL1 : ∀ i v, Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v → ∀ aid ∈ dvAids v,
      AdmAid6 μ x mem aid)
    (hAO : ∀ i v, Equiv.Corr.mentionsD i e = true → Maps.lookup i (Equiv.Sim.VInstr.locals x.st) = some v →
      ∀ aid ∈ dvAids v, GlobalConstAid μ mem aid →
      ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.live = .alive ∧
        k.hidden = false ∧ ∀ o, μ.pad b o = false)
    (hG : ∀ g ∈ gl, ∀ gv, Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    ValOk6 μ x mem v := by
  have hO := Equiv.Whole.WalkCallF5.ptrOrigin_atomVal5 _ _ _ e v ha hv
  refine ⟨fun q hq => ?_, fun aid hk => ?_⟩
  · rcases hO q hq with h | ⟨g, gv, hgm, hg, hq'⟩ | ⟨y, v', -, hy, hq'⟩
    · exact .inr h
    · obtain ⟨pv, rfl, addr, aid, -, -, -, rfl, -⟩ := hG g hgm gv hg
      have : q = (addr, some [aid]) := by simpa [dvPtrs] using hq'
      subst this
      exact .inl ⟨aid, rfl⟩
    · exact hL0 y v' hy q hq'
  · obtain ⟨q, hq, hqa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids hk
    rcases hO q hq with h | ⟨g, gv, hgm, hg, hq'⟩ | ⟨y, v', hm, hy, hq'⟩
    · rw [hqa] at h; cases h
    · obtain ⟨pv, rfl, hgp⟩ := hG g hgm gv hg
      obtain ⟨b, r, k, hb, hk', hkind, hlv, hh, hpd⟩ :=
        globalLiveAid_of_globalPtr hgp (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hqa hq')
      exact ⟨.inl ⟨b, r, k, hb, hk', hkind⟩, fun _ => ⟨b, r, k, hb, hk', hlv, hh, hpd⟩⟩
    · have hk' := Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hqa hq'
      exact ⟨hL1 y v' hy aid hk', hAO y v' hm hy aid hk'⟩

/-- **The head of a reached F6 position does not mention `argv`** (`FragX.argvUnused`): when the top
frame runs a definition `d` (its block map), `d`'s `argv` parameter is in none of its instructions. -/
theorem head_not_mentions_argv {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    {d : Equiv.Corr.VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    (hbm : x.top.bmap = ocfg_map (blks (df_instrs d))) {y : local_id}
    (hy : Equiv.Corr.argvOf d = some y) : Equiv.Corr.instrMentionsD y i.1.2 = false := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  obtain ⟨b, pre, hb, hbc⟩ :=
    (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (Equiv.Whole.F6.reach4_of_reach6 hx)).1
  rw [hbm] at hb
  have hbd := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb
  have hi : ((iid, ins), md) ∈ b.blk_code := by
    rw [hbc, hc]; exact List.mem_append_right _ List.mem_cons_self
  exact Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hd) hy hbd hi

/-- The frame of `x` runs a definition whose `argv` parameter is `ex`'s local (when `ex` names one):
how `R_F6` ties `ArgvOnly4`'s exception `argvOf d` to the top frame. -/
def ArgvFrame (p : Equiv.Fragment.Prog) (x : VPos) (ex : Option local_id) : Prop :=
  ∀ i, ex = some i → ∃ d ∈ (Equiv.Corr.lower p).m_definitions,
    x.top.bmap = ocfg_map (blks (df_instrs d)) ∧ Equiv.Corr.argvOf d = some i

/-- **`StoreOk6` at a reached F6 position** from `R_F6`'s conjuncts: `F6Typing.StoreNoBVAt` (no
`DVALUE_B` leaf), `RelF6.LocalsLiveF6`'s (L0)/(L1), `ArgvOnly4` at the frame's `argv`
(`ArgvFrame`; the stored operand does not mention `argv`) and the globals' `GlobalPtr`s. -/
theorem storeOk6_of {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem} {ρ : _}
    {ex : Option local_id}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x) (hB : F6Typing.StoreNoBVAt F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    StoreOk6 μ F x mem := by
  intro t ev v hst
  obtain ⟨id, pa, anns, md, c, hc, hev⟩ := hst
  refine ⟨hB id t ev pa anns md c v hc hev, ?_⟩
  have ha := store_atomD5 hp hx hc
  have hv := F6MemTyping.atomVal5_of_vrun _ _ t ev ha _ _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
  refine valOk6_of_atom ha hv hL.1 hL.2.2.1 (fun y v' hm hy => hAO y v' hy fun he => ?_) hG
  obtain ⟨d, hd, hbm, hy'⟩ := hex y he
  have := head_not_mentions_argv hp hx hc hd hbm hy'
  simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
  rw [this.1] at hm; cases hm

/-- **`CopyOk6` at a reached F6 position**: the copy source is an F5 atom argument of the call
(`callOkD5`), so `valOk6_of_atom` applies, and an admissible aid is mapped, so not Vellvm-only. -/
theorem copyOk6_of {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {μ : MemMap} {mem : Mem} {ρ : _}
    {ex : Option local_id}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) :
    CopyOk6 μ F x := by
  rintro sp ⟨id, dt, n, args, anns, md, c, a, hc, -, ha1, hev⟩
  obtain ⟨d0, hd0, b0, hb0, hi0⟩ :=
    Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  have hco := (callOkD5_of_inF6' hp hd0 hb0 hi0 ⟨_, _, _, _, rfl⟩).1
  have hargs := (Equiv.Whole.InF5Facts.callOkD5_parts hco).argsOk
  rw [List.all_eq_true] at hargs
  have hmem := List.mem_of_getElem? ha1
  obtain ⟨⟨t0, e0⟩, attrs⟩ := a
  have hta := hargs _ hmem
  simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hta
  have hv := F6MemTyping.atomVal5_of_vrun _ _ t0 e0 hta.1.2 _ _ _ hev
  have hok := valOk6_of_atom hta.1.2 hv hL.1 hL.2.2.1
    (fun y v' hm hy => hAO y v' hy fun he => by
      obtain ⟨d, hd, hbm, hy'⟩ := hex y he
      have := head_not_mentions_argv hp hx hc hd hbm hy'
      simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
      have := this.2 _ hmem
      simp only at this
      rw [hm] at this; exact this rfl) hG
  have hsp : sp ∈ dvPtrs (DVALUE_Base (DVALUE_Pointer sp)) := by simp [dvPtrs]
  rcases hok.1 sp hsp with ⟨aid, h⟩ | h
  · obtain ⟨e, he⟩ := AdmAid6.mapped (hok.2 aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs h hsp)).1
    exact .inr ⟨aid, h, Equiv.Bridge.VOnly.not_mapped he⟩
  · exact .inl h

/-- **The step half with `StoreOk6`/`CopyOk6` discharged** from `R_F6`'s conjuncts at `x`. -/
theorem memPtrsLive6_step' {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos}
    {μ μ' : MemMap} {mem mem' : Mem} {ρ : _} {ex : Option local_id}
    (hp : Equiv.Fragment.InF6 p) (hx : Equiv.Whole.F6.Reach6 p F x)
    (hxy : Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x y) (hB : F6Typing.StoreNoBVAt F x)
    (hL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem) (hAO : Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem)
    (hex : ArgvFrame p x ex)
    (hG : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv)
    (hle : μ.Le μ') (hm : AidMetaKept mem mem') (hg : Equiv.Whole.GlueF4.GlobsKept mem mem')
    (hl : LogExt x.log y.log) (h : MemPtrsLive6 μ x mem) : MemPtrsLive6 μ' y mem' :=
  memPtrsLive6_step hp hx hxy (storeOk6_of hp hx hB hL hAO hex hG) (copyOk6_of hp hx hL hAO hex hG)
    hle hm hg hl h

end StoreAids

end Equiv.Whole.MemPtrsStepF6

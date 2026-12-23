import LLVM2Lean.IR.Memory.Model.Instance
import FVM.Core.Memory.Settled

/-!
# Which reads of LLVM's global part the rely settles

The semantics reads the global part outside the handler (the record reads `fixedOf` and `liveOf`
of `IR/Spec/MemModel/Coverage.lean`). Under a pool of threads such a read is
unsynchronised, unless no other thread's operation can change it: the read is **settled**
(`FVM.Memory.Settled`), and then it needs no switch point once defined: unknown code makes it
as `readSettled`, an error where it is undefined (`ViaRunOk.settled`). The rest, and a read that
goes on from the undefined case, go through the handler as the operation `readGlob`
(`IR/Spec/MemModel/Global.lean`).

**Settled** (the rely `GRel` fixes the static fields `stat` of an existing block and keeps
`escaped` once set):
* `settled_statRd`: any function of a block's static fields (`statRd`, its `Fixed` record): its
  size, alignment, address, kind, home space, region and the `unnamed`, `label` and `copy` flags
  (`settled_size`, `settled_addrOf`, `settled_unnamed`, `settled_label`, `settled_aligns`,
  `settled_space`, `settled_region`);
* `settled_escapedRd`: that a block has escaped.

The semantics' reads factor through these (`meta?_map_stat`, `addrOf_glob`, `unnamedAt_glob`,
`labelAt_glob`, `alignedAt_glob`; the address-space check and cast read the home space,
`space_glob`, and the region check the region, `regionAt_glob`). Only defined values are settled: a read of a block that does not
exist is `none` and becomes defined when another thread allocates it. The semantics reads the
flags as Booleans with a default (`unnamedAt`, `labelAt`, `alignedAt`: `getD false`), which are
settled only for a block that exists (`statRd_getD_kept`): of a block that does not exist yet the
read is `false`, then `true` (`not_settled_unnamedBool`). That a pointer a thread holds names a
block that exists (blocks are never removed and the count only grows) is not proved: it is an
invariant over every place a pointer is held (registers, memory, the caught exceptions, the held
set), and the settledness of these Boolean reads at the semantics' sites rests on it.

Escape read as a Boolean (`Mem.isEscaped`, the branches on it of `StG.noteHeld` and of the
environment's pointers) is **not** settled, even for a block that exists: `false` becomes `true`
within the rely (`not_settled_escapedBool`). Only its defined case, "has escaped", is
(`escapedRd`).

**Not settled**, with a pair of global parts the rely relates and the read tells apart:
* the alive set (`not_settled_live`): `free`, `lifetime` and `stackrestore` move it;
* the block count (`not_settled_count`): every allocation moves it;
* the frames (`not_settled_frames`), the stack use (`not_settled_used`) and its peak
  (`not_settled_peak`): every call moves them. These are one thread's own state, not shared
  state: the split moves them to the thread state (docs: what LLVM2Lean takes from FVM, "A stack per
  thread beside the shared part").
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR FVM.Memory

/-- The static fields of a record, as `stat` gives them: its `Fixed` record. -/
abbrev Stat := Fixed

/-- A function `q` of block `b`'s static fields, read off the global part (`none` when the block
does not exist). -/
def statRd {γ : Type} (q : Stat → γ) (b : BlockId) (g : Glob) : Option γ :=
  (g.blocks[b]?).map (q ∘ stat)

/-- **A function of a block's static fields is settled**: the rely keeps every existing block's
static fields (`GRel.static`). -/
theorem settled_statRd {γ : Type} (q : Stat → γ) (b : BlockId) : Settled Mem (statRd q b) := by
  intro g g' c hr h
  have hr : MemInst.GRel g g' := hr
  simp only [statRd, Option.map_eq_some_iff] at h ⊢
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨k', hk', hs, -⟩ := hr.static b k hk
  exact ⟨k', hk', by simp [hs]⟩

/-- `normLive` keeps the static fields. -/
@[simp] theorem stat_normLive (k : BlockMeta) : stat (normLive k) = stat k := rfl

/-- **A memory's static reads are the global part's**: `meta?` mapped by a function of the static
fields. -/
theorem meta?_map_stat {γ : Type} (m : Mem) (q : Stat → γ) (b : BlockId) :
    (m.meta? b).map (q ∘ stat) = statRd q b (globOf m) :=
  map_meta?_glob m b _ fun _ => rfl

/-! ## The settled reads of the semantics -/

/-- A block's size (`IR/Sem/Gep.lean`, `blockSize`). -/
theorem size_glob (m : Mem) (b : BlockId) :
    (m.meta? b).map (·.size) = statRd (·.size) b (globOf m) :=
  meta?_map_stat m (·.size) b

theorem settled_size (b : BlockId) : Settled Mem (statRd (·.size) b) := settled_statRd _ b

/-- A pointer's address (`Mem.addrOf`, hence `PPtr.addr?`, `ptrtoint` and the address reads of
`icmp`, value metadata and the intrinsics). -/
theorem addrOf_glob (m : Mem) (p : Ptr) :
    m.addrOf p = statRd (fun s => s.addr + p.off) p.blk (globOf m) :=
  meta?_map_stat m (fun s => s.addr + p.off) p.blk

theorem settled_addrOf (p : Ptr) : Settled Mem (statRd (fun s => s.addr + p.off) p.blk) :=
  settled_statRd _ _

/-- The `unnamed_addr` flag (`Mem.unnamedAt`). -/
theorem unnamedAt_glob (m : Mem) (b : BlockId) :
    m.unnamedAt b = (statRd (·.unnamed) b (globOf m)).getD false := by
  rw [← meta?_map_stat]; rfl

theorem settled_unnamed (b : BlockId) : Settled Mem (statRd (·.unnamed) b) :=
  settled_statRd _ b

/-- The label flag (`Mem.labelAt`). -/
theorem labelAt_glob (m : Mem) (b : BlockId) :
    m.labelAt b = (statRd (·.label) b (globOf m)).getD false := by
  rw [← meta?_map_stat]; rfl

theorem settled_label (b : BlockId) : Settled Mem (statRd (·.label) b) :=
  settled_statRd _ b

/-- A block's home space (`Fixed.space`): what the address-space check (`Mem.spaceCheck`) and
`addrspacecast` (`Mem.castAS`) read. -/
theorem space_glob (m : Mem) (b : BlockId) :
    (m.meta? b).map (·.space) = statRd (·.space) b (globOf m) :=
  meta?_map_stat m (·.space) b

theorem settled_space (b : BlockId) : Settled Mem (statRd (·.space) b) := settled_statRd _ b

/-- A block's region (`Mem.regionAt`, `Fixed.region`): what the region check of a GPU launch
(`Mem.regionCheck`) reads. -/
theorem regionAt_glob (m : Mem) (b : BlockId) :
    m.regionAt b = (statRd (·.region) b (globOf m)).getD .all := by
  rw [← meta?_map_stat]; rfl

theorem settled_region (b : BlockId) : Settled Mem (statRd (·.region) b) := settled_statRd _ b

/-- Whether an offset in a block is `k`-aligned, from the block's alignment and the offset
(`BlockMeta.alignsAt`, which reads no address). -/
def alignsRd (off : BitVec 64) (k : Nat) (s : Stat) : Bool :=
  decide (({ s with live := .alive } : BlockMeta).alignsAt off k)

/-- The alignment rule (`Mem.alignedAt`: `assume align`, and the first test of value metadata's
`alignedRun`) on a pointer into a block other than null. -/
theorem alignedAt_glob (m : Mem) (q : Ptr) (k : Nat) (hq : q.blk ≠ 0) :
    m.alignedAt (.val q) k = (statRd (alignsRd q.off k) q.blk (globOf m)).getD false := by
  rw [← meta?_map_stat]
  simp only [Mem.alignedAt, hq, ↓reduceIte]
  cases m.meta? q.blk <;> rfl

theorem settled_aligns (q : Ptr) (k : Nat) : Settled Mem (statRd (alignsRd q.off k) q.blk) :=
  settled_statRd _ _

/-- That block `b` has escaped. -/
def escapedRd (b : BlockId) (g : Glob) : Option Unit :=
  (g.blocks[b]?).bind fun k => if k.escaped then some () else none

/-- **Escape is settled**: the rely keeps `escaped` once set (`GRel.static`). -/
theorem settled_escapedRd (b : BlockId) : Settled Mem (escapedRd b) := by
  intro g g' c hr h
  have hr : MemInst.GRel g g' := hr
  simp only [escapedRd, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨k, hk, he⟩ := h
  obtain ⟨k', hk', -, hesc⟩ := hr.static b k hk
  refine ⟨k', hk', ?_⟩
  by_cases hke : k.escaped = true
  · simp [hesc hke]
  · simp [hke] at he

/-- A block that exists has its static fields defined. -/
theorem statRd_isSome {γ : Type} (q : Stat → γ) {b : BlockId} {g : Glob} (h : b < g.blocks.size) :
    (statRd q b g).isSome := by
  simp [statRd, h]

/-- **A read with a default of an existing block's static fields is settled**: the Boolean reads
of the flags and of the alignment (`unnamedAt_glob`, `labelAt_glob`, `alignedAt_glob`: `getD
false`) keep their value across the rely once block `b` exists (`settled_getD`). -/
theorem statRd_getD_kept {γ : Type} (q : Stat → γ) {b : BlockId} {g g' : Glob}
    (hr : MemInst.GRel g g') (h : b < g.blocks.size) (d : γ) :
    (statRd q b g').getD d = (statRd q b g).getD d :=
  settled_getD (μ := Mem) (settled_statRd q b) hr (statRd_isSome q h) d

/-! ## The reads that are not settled -/

/-- **Escape read as a Boolean is not settled**, even of a block that exists: `false` becomes
`true` within the rely (an `escape`). The branches on `Mem.isEscaped` read it so. -/
theorem not_settled_escapedBool :
    ¬ Settled Mem (fun g : Glob => (g.blocks[0]?).map (·.escaped)) := by
  intro h
  have hr : MemInst.GRel ⟨#[BlockMeta.null], [], 0, 0, []⟩
      ⟨#[{ BlockMeta.null with escaped := true }], [], 0, 0, []⟩ :=
    { count := Nat.le_refl _
      static := fun i k hk => by
        cases i with
        | zero =>
          simp at hk; subst hk
          exact ⟨_, rfl, rfl, fun _ => rfl⟩
        | succ i => simp at hk
      peak := Nat.le_refl _
      unowned := fun _ _ h => by simp [Glob.owned] }
  have := h _ _ false hr rfl
  simp at this

/-- **A flag read with a default is not settled for a block that does not exist yet**: `unnamedAt`
of block `1` reads `false`, then `true` once the block is allocated. -/
theorem not_settled_unnamedBool :
    ¬ Settled Mem (fun g : Glob => some ((statRd (·.unnamed) 1 g).getD false)) := by
  intro h
  have hr : MemInst.GRel ⟨#[BlockMeta.null], [], 0, 0, []⟩
      ⟨#[BlockMeta.null, { BlockMeta.null with unnamed := true }], [], 0, 0, []⟩ :=
    { count := by decide
      static := fun i k hk => by
        cases i with
        | zero =>
          simp at hk; subst hk
          exact ⟨_, rfl, rfl, id⟩
        | succ i => simp at hk
      peak := Nat.le_refl _
      unowned := fun _ _ h => by simp [Glob.owned] }
  have := h _ _ false hr (by simp [statRd])
  simp [statRd, stat] at this

/-- The null record in lifecycle state `l`: the witnesses below differ only in liveness. -/
private def blank (l : Live) : BlockMeta := { BlockMeta.null with live := l }

/-- **The alive set is not settled**: freeing a block moves it within the rely. -/
theorem not_settled_live (b : BlockId) :
    ¬ Settled Mem (fun g => (g.blocks[b]?).map (·.live)) := by
  intro h
  have hr : MemInst.GRel ⟨Array.replicate (b + 1) (blank .alive), [], 0, 0, []⟩
      ⟨(Array.replicate b (blank .alive)).push (blank .freed), [], 0, 0, []⟩ :=
    { count := by simp
      static := fun i k hk => by
        simp only [Array.getElem?_replicate] at hk
        split at hk
        · rename_i hib
          cases hk
          refine ⟨if i = b then blank .freed else blank .alive, ?_, by split <;> rfl,
            fun he => by split <;> exact he⟩
          by_cases hi : i = b
          · subst hi; simp [Array.getElem_push]
          · have : i < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hib) hi
            simp [Array.getElem?_push, hi, this]
        · cases hk
      peak := Nat.le_refl _
      unowned := fun _ _ h => h }
  have := h _ _ .alive hr (by simp [blank])
  simp [Array.getElem_push, blank] at this

/-- **The block count is not settled**: an allocation moves it within the rely. -/
theorem not_settled_count : ¬ Settled Mem (fun g => some g.blocks.size) := by
  intro h
  have hr : MemInst.GRel ⟨#[], [], 0, 0, []⟩ ⟨#[blank .alive], [], 0, 0, []⟩ :=
    ⟨by decide, fun b k hk => by simp at hk, Nat.le_refl _, fun _ hb => absurd hb (by simp)⟩
  exact absurd (h _ _ 0 hr rfl) (by decide)

/-- **The frames are not settled**: a call pushes one within the rely. -/
theorem not_settled_frames : ¬ Settled Mem (fun g => some g.frames) := by
  intro h
  have hr : MemInst.GRel ⟨#[], [], 0, 0, []⟩ ⟨#[], [{ usedAt := 0 }], 0, 0, []⟩ :=
    ⟨Nat.le_refl _, fun b k hk => by simp at hk, Nat.le_refl _, fun _ hb => absurd hb (by simp)⟩
  exact absurd (h _ _ [] hr rfl) (by simp)

/-- **The stack use is not settled.** -/
theorem not_settled_used : ¬ Settled Mem (fun g => some g.used) := by
  intro h
  have hr : MemInst.GRel ⟨#[], [], 0, 0, []⟩ ⟨#[], [], 1, 0, []⟩ :=
    ⟨Nat.le_refl _, fun b k hk => by simp at hk, Nat.le_refl _, fun _ hb => absurd hb (by simp)⟩
  exact absurd (h _ _ 0 hr rfl) (by decide)

/-- **The stack peak is not settled** (it only grows, but a read of its value is not kept). -/
theorem not_settled_peak : ¬ Settled Mem (fun g => some g.peak) := by
  intro h
  have hr : MemInst.GRel ⟨#[], [], 0, 0, []⟩ ⟨#[], [], 0, 1, []⟩ :=
    ⟨Nat.le_refl _, fun b k hk => by simp at hk, by decide, fun _ hb => absurd hb (by simp)⟩
  exact absurd (h _ _ 0 hr rfl) (by decide)

end LLVM2Lean.IR.MemInst

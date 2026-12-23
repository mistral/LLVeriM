import Equiv.Whole.UBFreeOracleIndepAAuxGlob
import Equiv.Whole.UBFreeOracleIndepAPop
import Equiv.Whole.UBFreeOracleIndepAMem

/-!
# Memory operations keep `MemGlobKeep`

`GlobMemStep` (`UBFreeOracleIndepAAuxGlob.lean`) asks that one
machine step keep every block that is live (`BlkLive`: exists, not `.dead`) and owned by no frame.
This file gives the memory-level leaves, one per `Mem` operation a step runs:

| operation | lemma | why |
|---|---|---|
| a byte write | `memGlobKeep_writeBytes` | metadata and frames unchanged |
| `free` | `memGlobKeep_free` | `.freed` is not `.dead` (`BlkLive` keeps a freed block) |
| `lifetime` start/end | `memGlobKeep_lifetime` | `.dead` only on a block of the top frame |
| `alloca` | `memGlobKeep_alloca` | a fresh block, pushed to the top frame |
| `malloc` | `memGlobKeep_malloc` | a fresh block, frames unchanged |
| `pushFrame` | `memGlobKeep_pushFrame` | the new frame owns nothing |
| `popFrame` | `memGlobKeep_popFrame` | `.dead` only on the popped frame's blocks |
| `endAll bs`, `bs` frame-owned | `memGlobKeep_endAll` | |

They compose (`MemGlobKeep.trans`), and a step that keeps metadata and frames keeps it
(`memGlobKeep_of_meta`). The step lemmas already proved for `InvOwn4` give it directly:
`memGlobKeep_of_memKeeps` (environment frames, built-ins, `beginCall`) and
`memGlobKeep_of_memCopyOk` (load/store/memory intrinsics).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepAFrame

set_option autoImplicit false

theorem memGlobKeep_refl (mm : Mem) : MemGlobKeep mm mm := fun _ hl hf => ⟨hl, hf⟩

theorem MemGlobKeep.trans {m1 m2 m3 : Mem} (h1 : MemGlobKeep m1 m2) (h2 : MemGlobKeep m2 m3) :
    MemGlobKeep m1 m3 := fun b hl hf =>
  let ⟨hl2, hf2⟩ := h1 b hl hf
  h2 b hl2 hf2

/-- **Unchanged metadata and frames keep `MemGlobKeep`.** -/
theorem memGlobKeep_of_meta {mm mm' : Mem} (hm : ∀ b, mm'.meta? b = mm.meta? b)
    (hf : mm'.frames = mm.frames) : MemGlobKeep mm mm' := fun b ⟨k, hk, hd⟩ hn =>
  ⟨⟨k, by rw [hm, hk], hd⟩, by rw [hf]; exact hn⟩

/-- **The generic form**: the frames only lose owners of the kept blocks or gain blocks that did
not exist, and a block outside every frame keeps its metadata or stays non-dead. -/
theorem memGlobKeep_of {mm mm' : Mem}
    (hl : ∀ b, BlkLive mm b → (∀ fr ∈ mm.frames, b ∉ fr.blks) → BlkLive mm' b)
    (hf : ∀ b, BlkLive mm b → (∀ fr ∈ mm.frames, b ∉ fr.blks) → ∀ fr ∈ mm'.frames, b ∉ fr.blks) :
    MemGlobKeep mm mm' := fun b h1 h2 => ⟨hl b h1 h2, hf b h1 h2⟩

theorem memGlobKeep_writeBytes (mm : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    MemGlobKeep mm (mm.writeBytes b o bs) :=
  memGlobKeep_of_meta (fun _ => rfl) rfl

theorem blkLive_setLive {mm : Mem} {b c : BlockId} {l : Live} (h : BlkLive mm b)
    (hc : c = b → l ≠ .dead) : BlkLive (mm.setLive c l) b := by
  obtain ⟨k, hk, hd⟩ := h
  rw [BlkLive, UBFreeOracleIndepAPop.meta?_setLive]
  split
  · rename_i he
    exact ⟨{ k with live := l }, by rw [hk]; rfl, hc he⟩
  · exact ⟨k, hk, hd⟩

/-- **A `setLive` to a non-dead state keeps `MemGlobKeep`.** -/
theorem memGlobKeep_setLive (mm : Mem) (c : BlockId) {l : Live} (hl : l ≠ .dead) :
    MemGlobKeep mm (mm.setLive c l) := fun _ h hf =>
  ⟨blkLive_setLive h fun _ => hl, by simpa [Mem.setLive] using hf⟩

/-- **A `setLive .dead` of a frame-owned block keeps `MemGlobKeep`.** -/
theorem memGlobKeep_setLive_owned (mm : Mem) {c : BlockId} (l : Live)
    (hc : ∃ fr ∈ mm.frames, c ∈ fr.blks) : MemGlobKeep mm (mm.setLive c l) := fun b h hf =>
  ⟨blkLive_setLive h fun he => by
      subst he; obtain ⟨fr, hfr, hb⟩ := hc; exact absurd hb (hf fr hfr),
    by simpa [Mem.setLive] using hf⟩

/-- **`endAll` of frame-owned blocks keeps `MemGlobKeep`.** -/
theorem memGlobKeep_endAll : ∀ (bs : List BlockId) (mm : Mem),
    (∀ c ∈ bs, ∃ fr ∈ mm.frames, c ∈ fr.blks) → MemGlobKeep mm (mm.endAll bs)
  | [], mm, _ => memGlobKeep_refl mm
  | c :: cs, mm, h => by
    show MemGlobKeep mm ((mm.setLive c .dead).endAll cs)
    refine (memGlobKeep_setLive_owned mm .dead (h c List.mem_cons_self)).trans
      (memGlobKeep_endAll cs _ fun c' hc' => ?_)
    simpa [Mem.setLive] using h c' (List.mem_cons_of_mem _ hc')

/-- **`free` keeps `MemGlobKeep`**: it writes `.freed`, which `BlkLive` counts as not dead. -/
theorem memGlobKeep_free {mm mm' : Mem} {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    MemGlobKeep mm mm' := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; exact memGlobKeep_refl _
    · cases h
  · split at h
    · cases h; exact memGlobKeep_refl _
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; exact memGlobKeep_setLive _ _ (by decide)

/-- **`lifetime` keeps `MemGlobKeep`**: start writes `.alive` (and contents), end writes `.dead` only
on a block of the top frame. -/
theorem memGlobKeep_lifetime {mm mm' : Mem} {st : Bool} {p : PPtr}
    (h : mm.lifetime st p = .ok mm') : MemGlobKeep mm mm' := by
  unfold Mem.lifetime at h
  split at h
  · cases h; exact memGlobKeep_refl _
  · cases h
  · rename_i q
    split at h
    · rename_i fr frs k hfr hk
      split at h
      · rename_i hin
        split at h
        · split at h
          · cases h
            exact (memGlobKeep_setLive mm q.blk (by decide)).trans
              (memGlobKeep_of_meta (fun _ => rfl) rfl)
          · cases h
        · cases h
          exact memGlobKeep_setLive_owned mm .dead ⟨fr, by rw [hfr]; exact List.mem_cons_self, hin.1⟩
      · split at h
        · split at h
          · cases h
          · cases h; exact memGlobKeep_refl _
        · cases h
    · cases h

/-- **`alloca` keeps `MemGlobKeep`**: a fresh block, pushed to the top frame. -/
theorem memGlobKeep_alloca {mm mm' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : mm.alloca size align d c = .ok (p, mm')) : MemGlobKeep mm mm' := by
  have hfr := Mem.alloca_fresh h
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok h
  intro b ⟨k, hk, hd⟩ hn
  have hb : b ≠ mm.blocks.size := by
    rintro rfl; simp [Mem.meta?] at hk
  refine ⟨⟨k, by simpa [Mem.meta?, Array.getElem?_push, hb] using hk, hd⟩, ?_⟩
  intro fr' hfr' hbin
  simp only [List.mem_cons] at hfr'
  rcases hfr' with rfl | hfr'
  · simp only [List.mem_cons] at hbin
    rcases hbin with rfl | hbin
    · exact hb rfl
    · exact hn fr (by rw [hf]; exact List.mem_cons_self) hbin
  · exact hn fr' (by rw [hf]; exact List.mem_cons_of_mem _ hfr') hbin

/-- **`malloc` keeps `MemGlobKeep`**: a fresh block, or nothing. -/
theorem memGlobKeep_malloc {mm mm' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : mm.malloc fam size align s c = .ok (p, mm')) : MemGlobKeep mm mm' := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact memGlobKeep_refl _
  · obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    intro b ⟨k, hk, hd⟩ hn
    have hb : b ≠ mm.blocks.size := by
      rintro rfl; simp [Mem.meta?] at hk
    exact ⟨⟨k, by simpa [Mem.meta?, Array.getElem?_push, hb] using hk, hd⟩, hn⟩

/-- **`pushFrame` keeps `MemGlobKeep`**: the new frame owns no block. -/
theorem memGlobKeep_pushFrame (mm : Mem) : MemGlobKeep mm mm.pushFrame := by
  intro b hl hn
  refine ⟨hl, fun fr hfr hb => ?_⟩
  simp only [Mem.pushFrame, List.mem_cons] at hfr
  rcases hfr with rfl | hfr
  · simp at hb
  · exact hn fr hfr hb

/-- **`popFrame` keeps `MemGlobKeep`**: it ends the popped frame's blocks, and the remaining
frames are among the old ones. -/
theorem memGlobKeep_popFrame {mm mm' : Mem} (h : mm.popFrame = .ok mm') : MemGlobKeep mm mm' := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · rename_i fr frs hf
    cases h
    have hE := memGlobKeep_endAll fr.blks mm fun c hc => ⟨fr, by rw [hf]; exact List.mem_cons_self, hc⟩
    intro b hl hn
    obtain ⟨hl', -⟩ := hE b hl hn
    refine ⟨hl', fun fr' hfr' hb => hn fr' (by rw [hf]; exact List.mem_cons_of_mem _ hfr') hb⟩

/-! ## From the step facts already proved

The `InvOwn4` step lemmas state their memory effect as `MemKeeps` (environment frames, built-ins,
`beginCall`, `UBFreeOracleIndepAFrame`) or `MemCopyOk` (load/store/memory intrinsics,
`UBFreeOracleIndepAMem`). Both keep `MemGlobKeep`. -/

/-- **`MemKeeps` keeps `MemGlobKeep`**: same frames, every live block stays live. -/
theorem memGlobKeep_of_memKeeps {mm mm' : Mem} (h : MemKeeps mm mm') : MemGlobKeep mm mm' :=
  fun b hl hn => ⟨h.live b hl, by rw [h.frames]; exact hn⟩

/-- **`MemCopyOk` keeps `MemGlobKeep`**: same frames and metadata. -/
theorem memGlobKeep_of_memCopyOk {mm mm' : Mem}
    (h : UBFreeOracleIndepAMem.MemCopyOk mm mm') : MemGlobKeep mm mm' :=
  memGlobKeep_of_meta h.metaEq h.frames

/-! ## Rule 6

On `Mem.empty`, block 0 (`BlockMeta.null`, `.alive`) is live and owned by no frame (there are no
frames). Marking it `.freed` (what `free` does) keeps `MemGlobKeep`. Marking it `.dead` (what
`lifetime`/`popFrame` do, but only to a frame-owned block) breaks it, so `memGlobKeep_setLive`'s
`l ≠ .dead` premise and `memGlobKeep_setLive_owned`'s ownership premise carry content. -/

theorem blkLive_empty_zero : BlkLive Mem.empty 0 :=
  ⟨BlockMeta.null, rfl, by decide⟩

example : MemGlobKeep Mem.empty (Mem.empty.setLive 0 .freed) :=
  memGlobKeep_setLive _ _ (by decide)

example : ¬ MemGlobKeep Mem.empty (Mem.empty.setLive 0 .dead) := by
  intro h
  obtain ⟨⟨k, hk, hd⟩, -⟩ := h 0 blkLive_empty_zero (by simp [Mem.empty])
  rw [UBFreeOracleIndepAPop.meta?_setLive] at hk
  simp [Mem.empty, Mem.meta?] at hk
  subst hk
  exact hd rfl

end Equiv.Whole.UBFreeOracleIndepAAux

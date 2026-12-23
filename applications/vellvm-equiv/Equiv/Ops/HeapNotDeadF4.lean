import Equiv.Ops.HeapNotDead
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# No heap block is dead: the F4 operations and the step lemma

`HeapNotDead.lean` proves `HeapNotDead` preserved by `pushFrame`, `malloc`, `free`, `store`,
`memset`, `memcpy`, `alloca` and, under `Mem.Wf`, `popFrame` and `lifetime`. This file adds the
remaining operations of LLVM2Lean's memory model (`MemInst.Op`,
`../../llvm2lean/LLVM2Lean/IR/Memory/Model/Instance.lean`) and one lemma over all of
them, `heapNotDead_step`, the form consumed by chaining.

Two operations write `.dead` besides those of `HeapNotDead.lean`:

* `stackrestore` ends the blocks the innermost frame registered after the token
  (`MemInst.restoreBlks`): owned blocks, so stack blocks by `Mem.Wf.owned`;
* `freeCopy` ends a block marked as a `byval` copy (`Mem.copyAt`). `Mem.Wf` does not say that such
  a block is a stack block, so the step lemma carries a second invariant, **`CopyStack`**: every
  copy-marked block is a stack block. Only `allocCopy` makes a copy-marked block, of kind `.stack`;
  every other operation keeps the kind and the mark of an existing block. Without it the lemma is
  false (`HeapNotDeadF4Examples.not_heapNotDead_freeCopy_heap`).

One operation can create a dead heap block: `MemInst.Op.alloc` takes the kind and the liveness as
arguments. No LLVM2Lean instruction issues an `Op.alloc` of a dead heap block (module
initialisation allocates through `Mem.allocGlobal`/`allocFunc`, and the other allocations fix their
kind: `alloca` stack, `malloc` alive heap, `allocCopy` alive stack); the step lemma takes that as the
named side condition **`AllocNotDeadHeap kind live`** (`OpAllocOk`), which initialisation's
allocations satisfy anyway (`allocNotDeadHeap_allocGlobal`, `allocNotDeadHeap_allocFunc`). Without
it the lemma is false
(`HeapNotDeadF4Examples.not_heapNotDead_alloc_deadHeap`).

The other operations change no liveness to `.dead`: `stacksave` and `allocCopy` append an alive
stack block, `calloc` and `realloc` an alive heap block (`realloc` also frees the old one),
`setFrameHidden`, `escape`, `setHidden` and `setNoModRef` change only the `hidden`, `escaped` and
`noModRef` flags, and the poison writes, `memmove`, `charge` and `initGlobal` change no record.
`calloc` and `realloc` are not among the library declarations; they are proved here because the
step lemma ranges over every operation.

`CopyStack` holds at the start of the run: `HeapNotDeadF4Init.lean`.
-/

namespace Equiv.Ops
open LLVM2Lean.IR

/-- **Every `byval` copy is a stack block** (LLVM2Lean side): the second invariant of
`heapNotDead_step`, which `freeCopy` needs. -/
def CopyStack (m : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → k.copy = true → k.kind = .stack

/-- **An allocation of kind `kind` and liveness `live` is not a dead heap block**: the side condition
of `MemInst.Op.alloc` in `heapNotDead_step`. -/
def AllocNotDeadHeap (kind : Kind) (live : Live) : Prop :=
  ∀ fam, kind = .heap fam → live ≠ .dead

/-- The side condition of an operation: `AllocNotDeadHeap` for `alloc`, nothing for the others. -/
def OpAllocOk : {β : Type} → MemInst.Op β → Prop
  | _, .alloc _ _ kind live _ _ _ _ _ => AllocNotDeadHeap kind live
  | _, _ => True

theorem allocNotDeadHeap_allocGlobal (ro : Bool) :
    AllocNotDeadHeap (if ro then .const else .global) .alive := by
  intro fam h; cases ro <;> simp at h

theorem allocNotDeadHeap_allocFunc : AllocNotDeadHeap .func .alive := by
  intro fam h; cases h

/-- `modifyMeta` as a map over the records. -/
theorem meta?_modifyMeta_map (m : Mem) (b : BlockId) (f : BlockMeta → BlockMeta) (b' : BlockId) :
    (m.modifyMeta b f).meta? b' = (m.meta? b').map (fun k => if b = b' then f k else k) := by
  rw [Mem.meta?_modifyMeta]
  by_cases h : b = b'
  · simp [h]
  · simp [h]

/-- The blocks `stackrestore` ends belong to a frame. -/
theorem mem_restoreBlks {fs : List Frame} {t b : BlockId} (h : b ∈ MemInst.restoreBlks fs t) :
    ∃ fr ∈ fs, b ∈ fr.blks := by
  unfold MemInst.restoreBlks at h
  match fs, h with
  | fr :: _, h =>
    refine ⟨fr, List.mem_cons_self .., ?_⟩
    dsimp only at h
    cases hi : fr.blks.idxOf? t with
    | none => rw [hi] at h; cases h
    | some i => rw [hi] at h; exact List.mem_of_mem_take h

theorem blocks_poisonArg (m : Mem) (n : Option Nat) (v : Val) :
    (m.poisonArg n v).blocks = m.blocks := by
  match v with
  | .ptr (.val p) => exact (MemInst.erases_poisonArg m n p).blocks
  | .ptr .poison | .ptr (.noprov ..) | .int .. | .byte _ | .vec .. | .agg .. | .unit => rfl

theorem blocks_poisonFrom (m : Mem) (b : BlockId) (o : Nat) :
    (m.poisonFrom b o).blocks = m.blocks := by
  unfold Mem.poisonFrom; split <;> rfl

/-! ## `HeapNotDead` -/

namespace HeapNotDead
variable {m m' : Mem}

/-- The records change pointwise by a map that keeps each block's kind and liveness. -/
theorem of_meta_map (h : HeapNotDead m) {g : BlockId → BlockMeta → BlockMeta}
    (he : ∀ b, m'.meta? b = (m.meta? b).map (g b))
    (hg : ∀ b k, (g b k).kind = k.kind ∧ (g b k).live = k.live) : HeapNotDead m' := by
  intro b k fam hk hkind
  rw [he] at hk
  cases h0 : m.meta? b with
  | none => rw [h0] at hk; cases hk
  | some k0 =>
    rw [h0] at hk; cases hk
    rw [(hg b k0).2]
    exact h b k0 fam h0 ((hg b k0).1 ▸ hkind)

theorem modifyMeta (h : HeapNotDead m) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).kind = k.kind ∧ (f k).live = k.live) : HeapNotDead (m.modifyMeta b f) :=
  h.of_meta_map (meta?_modifyMeta_map m b f) fun b' k => by
    split
    · exact hf k
    · exact ⟨rfl, rfl⟩

/-- Appending a block that is not a dead heap block. -/
theorem push (h : HeapNotDead m) {K : BlockMeta} (hK : AllocNotDeadHeap K.kind K.live)
    (hb : m'.blocks = m.blocks.push K) : HeapNotDead m' := by
  intro b k fam hk hkind
  rw [MemInst.meta?_of_push hb] at hk
  split at hk
  · cases hk; exact hK fam hkind
  · exact h b k fam hk hkind

/-- Ending (dead) a list of stack blocks. -/
theorem endAll (h : HeapNotDead m) {bs : List BlockId}
    (hs : ∀ b ∈ bs, ∀ k, m.meta? b = some k → k.kind = .stack) : HeapNotDead (m.endAll bs) := by
  intro b k fam hk hkind
  rw [Mem.meta?_endAll] at hk
  cases h0 : m.meta? b with
  | none => rw [h0] at hk; cases hk
  | some k0 =>
    rw [h0] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    by_cases hb : b ∈ bs
    · simp only [hb, ite_true] at hk; subst hk
      rw [hs b hb k0 h0] at hkind; cases hkind
    · simp only [hb, ite_false] at hk; subst hk
      exact h b _ fam h0 hkind

theorem setLive_dead (h : HeapNotDead m) {b : BlockId}
    (hs : ∀ k, m.meta? b = some k → k.kind = .stack) : HeapNotDead (m.setLive b .dead) :=
  h.endAll (bs := [b]) (by simpa using hs)

theorem charge (h : HeapNotDead m) {B : Option Nat} {n : Nat} (hm : m.charge B n = .ok m') :
    HeapNotDead m' := by
  rw [MemInst.charge_ok hm]; exact h.of_meta fun _ => rfl

theorem rmw (h : HeapNotDead m) {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {r : Val}
    (hm : m.rmw t p a f = .ok (r, m')) : HeapNotDead m' := by
  rcases Mem.rmw_mem hm with rfl | ⟨x, hs⟩
  · exact h
  · exact h.store hs

theorem memmove (h : HeapNotDead m) {d s : PPtr} {len : Nat} (hm : m.memmove d s len = .ok m') :
    HeapNotDead m' := by
  rcases MemInst.memmove_ok hm with rfl | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact h
  · exact h.writeBytes _ _ _

theorem initGlobal (h : HeapNotDead m) {b : BlockId} {t : Ty} {v : Val}
    (hm : m.initGlobal b t v = .ok m') : HeapNotDead m' := by
  obtain ⟨k, -, -, rfl⟩ := MemInst.initGlobal_ok hm
  exact h.writeBytes _ _ _

/-- `MemInst.Op.alloc` under its side condition. -/
theorem alloc (h : HeapNotDead m) {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (ha : AllocNotDeadHeap kind live)
    (hm : m.alloc size align kind live c u l sp r cp = .ok (p, m')) : HeapNotDead m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hm
  exact h.push ha rfl

/-- `llvm.stacksave`: an alive zero-size stack block. -/
theorem stacksave (h : HeapNotDead m) {c : Nat} {p : Ptr} (hm : m.stacksave c = .ok (p, m')) :
    HeapNotDead m' := by
  obtain ⟨x, fr, frs, -, rfl⟩ := MemInst.stacksave_ok hm
  exact h.push (fun _ h => by cases h) rfl

/-- **`llvm.stackrestore`**: the blocks it ends belong to the innermost frame, so they are stack
blocks (`Mem.Wf.owned`). -/
theorem stackrestore (h : HeapNotDead m) (hw : m.Wf) {tok : PPtr} (hm : m.stackrestore tok = .ok m') :
    HeapNotDead m' := by
  obtain ⟨t, F, u, -, rfl, -⟩ := MemInst.stackrestore_ok hm
  refine (h.endAll ?_).of_meta fun _ => rfl
  intro b hb k hk
  obtain ⟨fr, hfr, hb'⟩ := mem_restoreBlks hb
  obtain ⟨k1, hk1, hs, -⟩ := hw.owned fr hfr b hb'
  rw [hk] at hk1; cases hk1; exact hs

/-- A `byval` copy: an alive stack block, then its bytes. -/
theorem allocCopy (h : HeapNotDead m) {size align c : Nat} {bs : List Byte} {r : Ptr × Mem}
    (hm : MemInst.allocCopyRun m size align bs c = .ok r) : HeapNotDead r.2 := by
  obtain ⟨-, hm⟩ := MemInst.allocCopyRun_eq_ok hm
  obtain ⟨x, -, -, he⟩ := Mem.allocCopy_eq_ok hm
  rw [he]
  exact (h.push (fun _ h => by cases h) rfl).writeBytes _ _ _

/-- **The end of a `byval` copy**: the block is marked as a copy, so a stack block (`CopyStack`). -/
theorem freeCopy (h : HeapNotDead m) (hc : CopyStack m) {v : Val} {u : Unit}
    (hm : MemInst.freeCopyRun m v = .ok (u, m')) : HeapNotDead m' := by
  rcases MemInst.freeCopy_ok hm with rfl | ⟨q, -, hcp, rfl⟩
  · exact h
  · refine h.setLive_dead fun k hk => hc q.blk k hk ?_
    simpa [Mem.copyAt, hk] using hcp

theorem calloc (h : HeapNotDead m) (hw : m.Wf) {k n c : Nat} {s : Bool} {p : Ptr}
    (hm : m.calloc k n s c = .ok (p, m')) : HeapNotDead m' := by
  rcases MemInst.calloc_ok hw.nonnull hm with rfl | ⟨x, rfl⟩
  · exact h
  · exact (h.push (fun _ _ => by simp) rfl).writeBytes _ _ _

theorem realloc (h : HeapNotDead m) {p : PPtr} {n c : Nat} {s : Bool} {r : Ptr}
    (hm : m.realloc p n s c = .ok (r, m')) : HeapNotDead m' := by
  rcases MemInst.realloc_ok hm with ⟨-, hm⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · exact h.malloc hm
  · exact h
  · exact ((h.setLive q.blk (l := .freed) (by simp)).push (fun _ _ => by simp) rfl).writeBytes _ _ _

theorem setFrameHidden (h : HeapNotDead m) (hd : Bool) : HeapNotDead (m.setFrameHidden hd) := by
  rw [MemInst.setFrameHidden_eq]
  split
  · exact h
  · exact h.of_meta_map (MemInst.meta?_hideAll _ hd m) fun b k => by
      split <;> exact ⟨rfl, rfl⟩

theorem escape (h : HeapNotDead m) (b : BlockId) : HeapNotDead (m.escape b) :=
  h.modifyMeta b fun _ => ⟨rfl, rfl⟩

theorem setHidden (h : HeapNotDead m) (b : BlockId) (hd : Bool) :
    HeapNotDead (m.setHidden b hd) :=
  h.modifyMeta b fun _ => ⟨rfl, rfl⟩

theorem setNoModRef (h : HeapNotDead m) (bs : List BlockId) (v : Bool) :
    HeapNotDead (m.setNoModRef bs v) := by
  induction bs generalizing m with
  | nil => exact h
  | cons b bs ih =>
    rw [MemInst.setNoModRef_cons]
    exact ih (h.modifyMeta b fun _ => ⟨rfl, rfl⟩)

theorem poisonRange (h : HeapNotDead m) (b : BlockId) (o n : Nat) :
    HeapNotDead (m.poisonRange b o n) := h.of_meta fun _ => rfl

theorem poisonFrom (h : HeapNotDead m) (b : BlockId) (o : Nat) :
    HeapNotDead (m.poisonFrom b o) :=
  h.of_meta fun b' => by simp only [Mem.meta?, blocks_poisonFrom]

theorem poisonArg (h : HeapNotDead m) (n : Option Nat) (v : Val) :
    HeapNotDead (m.poisonArg n v) :=
  h.of_meta fun b' => by simp only [Mem.meta?, blocks_poisonArg]

end HeapNotDead

/-! ## `CopyStack` -/

namespace CopyStack
variable {m m' : Mem}

theorem of_meta (h : CopyStack m) (he : ∀ b, m'.meta? b = m.meta? b) : CopyStack m' :=
  fun b k hk => h b k (by rw [← he]; exact hk)

theorem empty : CopyStack Mem.empty := by
  intro b k hk hc
  simp only [Mem.empty, Mem.meta?] at hk
  match b, hk with
  | 0, hk => cases hk; simp [BlockMeta.null] at hc

/-- The records change pointwise by a map that keeps each block's kind and copy mark. -/
theorem of_meta_map (h : CopyStack m) {g : BlockId → BlockMeta → BlockMeta}
    (he : ∀ b, m'.meta? b = (m.meta? b).map (g b))
    (hg : ∀ b k, (g b k).kind = k.kind ∧ (g b k).copy = k.copy) : CopyStack m' := by
  intro b k hk hc
  rw [he] at hk
  cases h0 : m.meta? b with
  | none => rw [h0] at hk; cases hk
  | some k0 =>
    rw [h0] at hk; cases hk
    rw [(hg b k0).1]
    exact h b k0 h0 ((hg b k0).2 ▸ hc)

theorem modifyMeta (h : CopyStack m) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).kind = k.kind ∧ (f k).copy = k.copy) : CopyStack (m.modifyMeta b f) :=
  h.of_meta_map (meta?_modifyMeta_map m b f) fun b' k => by
    split
    · exact hf k
    · exact ⟨rfl, rfl⟩

theorem setLive (h : CopyStack m) (b : BlockId) (l : Live) : CopyStack (m.setLive b l) :=
  h.modifyMeta b fun _ => ⟨rfl, rfl⟩

theorem endAll (h : CopyStack m) (bs : List BlockId) : CopyStack (m.endAll bs) :=
  h.of_meta_map (Mem.meta?_endAll m bs) fun b k => by split <;> exact ⟨rfl, rfl⟩

theorem writeBytes (h : CopyStack m) (b : BlockId) (o : Nat) (bs : List Byte) :
    CopyStack (m.writeBytes b o bs) := h.of_meta fun _ => rfl

/-- Appending a block that is a stack block if marked as a copy. -/
theorem push (h : CopyStack m) {K : BlockMeta} (hK : K.copy = true → K.kind = .stack)
    (hb : m'.blocks = m.blocks.push K) : CopyStack m' := by
  intro b k hk hc
  rw [MemInst.meta?_of_push hb] at hk
  split at hk
  · cases hk; exact hK hc
  · exact h b k hk hc

theorem pushFrame (h : CopyStack m) : CopyStack m.pushFrame := h.of_meta fun _ => rfl

theorem popFrame (h : CopyStack m) (hm : m.popFrame = .ok m') : CopyStack m' := by
  unfold Mem.popFrame at hm
  split at hm
  · cases hm
  · cases hm; exact (h.endAll _).of_meta fun _ => rfl

theorem store (h : CopyStack m) {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (hm : m.store t p v a = .ok m') : CopyStack m' := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := Mem.store_eq_ok hm
  exact h.writeBytes _ _ _

theorem rmw (h : CopyStack m) {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {r : Val}
    (hm : m.rmw t p a f = .ok (r, m')) : CopyStack m' := by
  rcases Mem.rmw_mem hm with rfl | ⟨x, hs⟩
  · exact h
  · exact h.store hs

theorem alloca (h : CopyStack m) {size align c : Nat} {d : Bool} {p : Ptr}
    (hm : m.alloca size align d c = .ok (p, m')) : CopyStack m' := by
  obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok hm
  exact h.push (fun _ => rfl) rfl

theorem malloc (h : CopyStack m) {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (hm : m.malloc fam size align s c = .ok (p, m')) : CopyStack m' := by
  rcases MemInst.malloc_ok hm with rfl | ⟨x, rfl⟩
  · exact h
  · exact h.push (fun hc => by cases hc) rfl

theorem free (h : CopyStack m) {fam : Fam} {p : PPtr} (hm : m.free fam p = .ok m') :
    CopyStack m' := by
  rcases MemInst.free_ok hm with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

theorem lifetime (h : CopyStack m) {start : Bool} {p : PPtr} (hm : m.lifetime start p = .ok m') :
    CopyStack m' := by
  rcases MemInst.lifetime_ok hm with rfl | ⟨q, k, -, -, rfl⟩
  · exact h
  · unfold MemInst.lifeStep
    split
    · exact (h.setLive q.blk .alive).of_meta fun _ => rfl
    · exact h.setLive q.blk .dead

theorem memcpy (h : CopyStack m) {d s : PPtr} {len : Nat} (hm : m.memcpy d s len = .ok m') :
    CopyStack m' := by
  rcases MemInst.memcpy_ok hm with rfl | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact h
  · exact h.writeBytes _ _ _

theorem memset (h : CopyStack m) {d : PPtr} {v : PVal 8} {len : Nat}
    (hm : m.memset d v len = .ok m') : CopyStack m' := by
  rcases MemInst.memset_ok hm with rfl | ⟨_, _, -, -, -, rfl⟩
  · exact h
  · exact h.writeBytes _ _ _

theorem memmove (h : CopyStack m) {d s : PPtr} {len : Nat} (hm : m.memmove d s len = .ok m') :
    CopyStack m' := by
  rcases MemInst.memmove_ok hm with rfl | ⟨_, _, _, _, -, -, -, -, -, rfl⟩
  · exact h
  · exact h.writeBytes _ _ _

theorem charge (h : CopyStack m) {B : Option Nat} {n : Nat} (hm : m.charge B n = .ok m') :
    CopyStack m' := by
  rw [MemInst.charge_ok hm]; exact h.of_meta fun _ => rfl

theorem initGlobal (h : CopyStack m) {b : BlockId} {t : Ty} {v : Val}
    (hm : m.initGlobal b t v = .ok m') : CopyStack m' := by
  obtain ⟨k, -, -, rfl⟩ := MemInst.initGlobal_ok hm
  exact h.writeBytes _ _ _

/-- `alloc` makes a block that is not marked as a copy (`Op.alloc` leaves `copy` at `false`). -/
theorem alloc (h : CopyStack m) {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {p : Ptr}
    (hm : m.alloc size align kind live c u l sp r = .ok (p, m')) : CopyStack m' := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok hm
  exact h.push (fun hc => by cases hc) rfl

theorem stacksave (h : CopyStack m) {c : Nat} {p : Ptr} (hm : m.stacksave c = .ok (p, m')) :
    CopyStack m' := by
  obtain ⟨x, fr, frs, -, rfl⟩ := MemInst.stacksave_ok hm
  exact h.push (fun _ => rfl) rfl

theorem stackrestore (h : CopyStack m) {tok : PPtr} (hm : m.stackrestore tok = .ok m') :
    CopyStack m' := by
  obtain ⟨t, F, u, -, rfl, -⟩ := MemInst.stackrestore_ok hm
  exact (h.endAll _).of_meta fun _ => rfl

/-- The only block marked as a copy: a stack block. -/
theorem allocCopy (h : CopyStack m) {size align c : Nat} {bs : List Byte} {r : Ptr × Mem}
    (hm : MemInst.allocCopyRun m size align bs c = .ok r) : CopyStack r.2 := by
  obtain ⟨-, hm⟩ := MemInst.allocCopyRun_eq_ok hm
  obtain ⟨x, -, -, he⟩ := Mem.allocCopy_eq_ok hm
  rw [he]
  exact (h.push (fun _ => rfl) rfl).writeBytes _ _ _

theorem freeCopy (h : CopyStack m) {v : Val} {u : Unit}
    (hm : MemInst.freeCopyRun m v = .ok (u, m')) : CopyStack m' := by
  rcases MemInst.freeCopy_ok hm with rfl | ⟨q, -, -, rfl⟩
  · exact h
  · exact h.setLive _ _

theorem calloc (h : CopyStack m) (hw : m.Wf) {k n c : Nat} {s : Bool} {p : Ptr}
    (hm : m.calloc k n s c = .ok (p, m')) : CopyStack m' := by
  rcases MemInst.calloc_ok hw.nonnull hm with rfl | ⟨x, rfl⟩
  · exact h
  · exact (h.push (fun hc => by cases hc) rfl).writeBytes _ _ _

theorem realloc (h : CopyStack m) {p : PPtr} {n c : Nat} {s : Bool} {r : Ptr}
    (hm : m.realloc p n s c = .ok (r, m')) : CopyStack m' := by
  rcases MemInst.realloc_ok hm with ⟨-, hm⟩ | ⟨q, k, -, -, -, -, rfl | ⟨x, rfl⟩⟩
  · exact h.malloc hm
  · exact h
  · exact ((h.setLive q.blk .freed).push (fun hc => by cases hc) rfl).writeBytes _ _ _

theorem setFrameHidden (h : CopyStack m) (hd : Bool) : CopyStack (m.setFrameHidden hd) := by
  rw [MemInst.setFrameHidden_eq]
  split
  · exact h
  · exact h.of_meta_map (MemInst.meta?_hideAll _ hd m) fun b k => by
      split <;> exact ⟨rfl, rfl⟩

theorem escape (h : CopyStack m) (b : BlockId) : CopyStack (m.escape b) :=
  h.modifyMeta b fun _ => ⟨rfl, rfl⟩

theorem setHidden (h : CopyStack m) (b : BlockId) (hd : Bool) : CopyStack (m.setHidden b hd) :=
  h.modifyMeta b fun _ => ⟨rfl, rfl⟩

theorem setNoModRef (h : CopyStack m) (bs : List BlockId) (v : Bool) :
    CopyStack (m.setNoModRef bs v) := by
  induction bs generalizing m with
  | nil => exact h
  | cons b bs ih =>
    rw [MemInst.setNoModRef_cons]
    exact ih (h.modifyMeta b fun _ => ⟨rfl, rfl⟩)

theorem poisonRange (h : CopyStack m) (b : BlockId) (o n : Nat) :
    CopyStack (m.poisonRange b o n) := h.of_meta fun _ => rfl

theorem poisonFrom (h : CopyStack m) (b : BlockId) (o : Nat) : CopyStack (m.poisonFrom b o) :=
  h.of_meta fun b' => by simp only [Mem.meta?, blocks_poisonFrom]

theorem poisonArg (h : CopyStack m) (n : Option Nat) (v : Val) : CopyStack (m.poisonArg n v) :=
  h.of_meta fun b' => by simp only [Mem.meta?, blocks_poisonArg]

end CopyStack

/-! ## The step lemma -/

/-- **One memory operation keeps `HeapNotDead ∧ CopyStack`**: every operation of LLVM2Lean's
memory model (`MemInst.Op`, run by `MemInst.run`), from a well-formed memory, `alloc` under
`AllocNotDeadHeap`. The case split is `MemInst.step_wf`'s (`IR/Memory/Model/Laws.lean`). -/
theorem heapNotDead_step {β : Type} (o : MemInst.Op β) {m m' : Mem} {v : β} (hw : m.Wf)
    (h : HeapNotDead m) (hc : CopyStack m) (ha : OpAllocOk o)
    (hr : MemInst.run o m = .ok (v, m')) : HeapNotDead m' ∧ CopyStack m' := by
  cases o with
  | load sp t p a => rw [(MemInst.withMem_eq_ok hr).2]; exact ⟨h, hc⟩
  | store sp t p v' a =>
    have hs := Mem.storeVia_ok (MemInst.unitAns_eq_ok hr)
    exact ⟨h.store hs, hc.store hs⟩
  | rmw t p a f => exact ⟨h.rmw hr, hc.rmw hr⟩
  | alloca size align d c => exact ⟨h.alloca hr, hc.alloca hr⟩
  | malloc fam size align s c => exact ⟨h.malloc hr, hc.malloc hr⟩
  | free fam p =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.free hm, hc.free hm⟩
  | lifetime start p =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.lifetime hw hm, hc.lifetime hm⟩
  | memcpy dst src len =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.memcpy hm, hc.memcpy hm⟩
  | charge B n =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.charge hm, hc.charge hm⟩
  | pushFrame => cases hr; exact ⟨h.pushFrame, hc.pushFrame⟩
  | popFrame =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.popFrame hw hm, hc.popFrame hm⟩
  | alloc size align kind live c u lb => exact ⟨h.alloc ha hr, hc.alloc hr⟩
  | setFrameHidden hd => cases hr; exact ⟨h.setFrameHidden hd, hc.setFrameHidden hd⟩
  | memset dst x len =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.memset hm, hc.memset hm⟩
  | memmove dst src len =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.memmove hm, hc.memmove hm⟩
  | stacksave c => exact ⟨h.stacksave hr, hc.stacksave hr⟩
  | stackrestore tok =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.stackrestore hw hm, hc.stackrestore hm⟩
  | escape b => cases hr; exact ⟨h.escape b, hc.escape b⟩
  | setHidden b hd => cases hr; exact ⟨h.setHidden b hd, hc.setHidden b hd⟩
  | setNoModRef bs x => cases hr; exact ⟨h.setNoModRef bs x, hc.setNoModRef bs x⟩
  | poisonRange b x n => cases hr; exact ⟨h.poisonRange b x n, hc.poisonRange b x n⟩
  | poisonFrom b x => cases hr; exact ⟨h.poisonFrom b x, hc.poisonFrom b x⟩
  | poisonArg n w => cases hr; exact ⟨h.poisonArg n w, hc.poisonArg n w⟩
  | allocCopy size align bs c => exact ⟨h.allocCopy hr, hc.allocCopy hr⟩
  | calloc k n s c => exact ⟨h.calloc hw hr, hc.calloc hw hr⟩
  | realloc p n s c => exact ⟨h.realloc hr, hc.realloc hr⟩
  | freeCopy w => exact ⟨h.freeCopy hc hr, hc.freeCopy hr⟩
  | check p n a acc => rw [(MemInst.withMem_eq_ok hr).2]; exact ⟨h, hc⟩
  | byvalBytes src n a => rw [(MemInst.withMem_eq_ok hr).2]; exact ⟨h, hc⟩
  | readGlob => cases hr; exact ⟨h, hc⟩
  | cStr p mx => rw [(MemInst.withMem_eq_ok hr).2]; exact ⟨h, hc⟩
  | fixedOf b => cases hr; exact ⟨h, hc⟩
  | liveOf b => cases hr; exact ⟨h, hc⟩
  | actMark => cases hr; exact ⟨h, hc⟩
  | initGlobal b t w =>
    have hm := MemInst.unitAns_eq_ok hr
    exact ⟨h.initGlobal hm, hc.initGlobal hm⟩

/-- The `Mem.Wf` the step lemma needs at the next step (`MemInst.step_wf`). -/
theorem heapNotDead_step_wf {β : Type} (o : MemInst.Op β) {m m' : Mem} {v : β} (hw : m.Wf)
    (h : HeapNotDead m) (hc : CopyStack m) (ha : OpAllocOk o)
    (hr : MemInst.run o m = .ok (v, m')) : m'.Wf ∧ HeapNotDead m' ∧ CopyStack m' :=
  ⟨MemInst.step_wf o m m' v hw hr, heapNotDead_step o hw h hc ha hr⟩

end Equiv.Ops

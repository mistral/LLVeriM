import FVM.Libraries.Concurrency.PoolLogic.Kit
import FVM.Libraries.Concurrency.PoolLogic.VCGen
import LLVM2Lean.IR.Concurrency.Rmw
import LLVM2Lean.IR.Memory.Model.HeapLaws
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# `i32` cells on the heap, for the pool logic's clients

The pool's program logic, on the LLVM instance over the heap (`heapL`; docs: threads and GPU
launches, "The pool logic on LLVM threads"). A client specifies threads that access `i32` cells of
global blocks; what it would otherwise re-prove is stated here once.

* **Cells** (`cell32 q p f`, `pt32 q p x`, `any32 p`): the `i32` at `p`, its four cells and its
  block's record (alive) at permission `q`, holding the bytes `f`, the `i32` `x` (`bytes32`), or
  anything in full. Two halves make the whole (`cell32_halves`); an owner of a cell is an owner of
  every resource it is part of (`cell32_has`, through `hasCell_sep_l`), and two owners of the cell
  at `p` agree on the `i32` it holds (`pt32_agree`, from `bytes32_inj`).
* **The guard** (`onGlob Φ`): a fact on the heap's global part, read at the empty stack, which
  every access below needs (`AccessOK`: the block exists, is writable, in bounds and aligned) and
  keeps, since none of them changes the global part.
* **Framed triples** for `store` (`triple_store32`), `load` (`triple_load32`) and a
  read-modify-write (`triple_rmw32`), each from the guarded locality of the operation over `Mem`
  (`store_localG`, `load_localG`, `rmw_localG`) transferred to the heap (`LocalG.heap`) and run
  through the lens (`LTriple.memOp`), framed by any `F`, at any error assertion (none fails).
* **A start heap** of `n` `i32` global blocks (`heap32 n ws`, block `b` at address `16 b`, the
  initial stores `ws`): it is well formed (`heap32_wf`), passes every block's access guard
  (`heap32_access`), and its view owns every block's cell in full, holding what `ws` stored
  (`own_heap32`), so a client's start hypotheses hold of a concrete heap.
-/

namespace LLVM2Lean.IR

open Lean.Order Std.WP
open LLVM2Lean FVM LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels MemModel MProp

/-- A thread's assertion over the heap, through `heapL`. -/
abbrev HAssn := SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event

/-- A thread's error assertion over the heap. -/
abbrev HEAssn := SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event

/-! ## Cells -/

/-- The cells of the `i32` at `p`. -/
abbrev cells32 (p : Ptr) : BlockId × Nat → Prop := cellsIn p.blk p.off.toNat (Ty.int 32).storeSize

/-- The first cell of the `i32` at `p`. -/
abbrev loc32 (p : Ptr) : BlockId × Nat := (p.blk, p.off.toNat)

theorem loc32_mem (p : Ptr) : cells32 p (loc32 p) :=
  ⟨rfl, Nat.le_refl _, by show p.off.toNat < p.off.toNat + 4; omega⟩

/-- The bytes of the `i32` `x` stored at `p`. -/
def bytes32 (p : Ptr) (x : BitVec 32) : BlockId × Nat → Option Byte :=
  fun l => (encode (.int 32) (syncI32 x))[l.2 - p.off.toNat]?

/-- **The `i32` cell at `p`**, holding the bytes `f`: its cells and its block's record (alive), both
at permission `q`. -/
def cell32 (q : Perm) (p : Ptr) (f : BlockId × Nat → Option Byte) : LProp :=
  blockPt (cells32 p) q f p.blk q .alive

/-- The cell at `p` at permission `q`, holding the `i32` `x`. -/
def pt32 (q : Perm) (p : Ptr) (x : BitVec 32) : LProp := cell32 q p (bytes32 p x)

/-- The cell at `p` in full, holding anything. -/
def any32 (p : Ptr) : LProp := fun r => ∃ f, cell32 Perm.full p f r

theorem pt32_any32 {p : Ptr} {x : BitVec 32} : ∀ r, pt32 Perm.full p x r → any32 p r :=
  fun _ h => ⟨_, h⟩

theorem cell32_any32 {p : Ptr} {f : BlockId × Nat → Option Byte} :
    ∀ r, cell32 Perm.full p f r → any32 p r :=
  fun _ h => ⟨_, h⟩

/-- A cell's assertion reads its bytes only on its cells. -/
theorem cell32_congr {q : Perm} {p : Ptr} {f f' : BlockId × Nat → Option Byte}
    (h : ∀ l, cells32 p l → f l = f' l) : ∀ r, cell32 q p f r → cell32 q p f' r :=
  fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨fun l hl => (h l hl) ▸ h₁ l hl, h₂, h₃, h₄⟩

/-- **Half + half**, for a block's cells and record. -/
theorem blockPt_halves (S : BlockId × Nat → Prop) (f : BlockId × Nat → Option Byte) (blk : BlockId)
    (lv : Live) :
    (blockPt S Perm.half f blk Perm.half lv ∗ blockPt S Perm.half f blk Perm.half lv : LProp) =
      blockPt S Perm.full f blk Perm.full lv := by
  funext r; apply propext
  constructor
  · rintro ⟨a, b, hj, ⟨ha₁, ha₂, ha₃, ha₄⟩, ⟨hb₁, hb₂, hb₃, hb₄⟩⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_, ?_, fun k hk => ?_⟩
    · have := hj.1 l
      rw [ha₁ l hl, hb₁ l hl] at this
      obtain ⟨-, s, hs, hr⟩ := this
      rw [hr, show s = Perm.full from Perm.ext (by rw [hs, ← Perm.half_add_half])]
    · have := hj.1 l; rw [ha₂ l hl, hb₂ l hl] at this; exact this
    · have := hj.2 blk
      rw [ha₃, hb₃] at this
      obtain ⟨-, s, hs, hr⟩ := this
      rw [hr, show s = Perm.full from Perm.ext (by rw [hs, ← Perm.half_add_half])]
    · have := hj.2 k; rw [ha₄ k hk, hb₄ k hk] at this; exact this
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    let a : LRes := ⟨fun l => (r.cells l).map (fun e => (Perm.half, e.2)),
      fun k => (r.recs k).map (fun e => (Perm.half, e.2))⟩
    have ha : blockPt S Perm.half f blk Perm.half lv a :=
      ⟨fun l hl => by simp [a, h₁ l hl], fun l hl => by simp [a, h₂ l hl], by simp [a, h₃],
        fun k hk => by simp [a, h₄ k hk]⟩
    refine ⟨a, a, ⟨fun l => ?_, fun k => ?_⟩, ha, ha⟩
    · by_cases hl : S l
      · simp only [a, h₁ l hl, Option.map_some]; exact EJoin.half_half
      · simp only [a, h₂ l hl, Option.map_none]; rfl
    · by_cases hk : k = blk
      · subst hk; simp only [a, h₃, Option.map_some]; exact EJoin.half_half
      · simp only [a, h₄ k hk, Option.map_none]; rfl

theorem cell32_halves (p : Ptr) (f : BlockId × Nat → Option Byte) :
    (cell32 Perm.half p f ∗ cell32 Perm.half p f) = cell32 Perm.full p f :=
  blockPt_halves _ _ _ _

theorem pt32_halves (p : Ptr) (x : BitVec 32) :
    (pt32 Perm.half p x ∗ pt32 Perm.half p x) = pt32 Perm.full p x :=
  blockPt_halves _ _ _ _

/-- An owner of the cell at `p` owns each of its cells, with its byte. -/
theorem cell32_has {q : Perm} {p : Ptr} {f : BlockId × Nat → Option Byte} {l : BlockId × Nat}
    (hl : cells32 p l) : ∀ a, cell32 q p f a → HasCell l (f l) a :=
  fun _ ha => ⟨q, ha.1 l hl⟩

theorem cell32_some {q : Perm} {p : Ptr} {f : BlockId × Nat → Option Byte} :
    ∀ a, cell32 q p f a → ∃ v, HasCell (loc32 p) v a :=
  fun a ha => ⟨_, cell32_has (loc32_mem p) a ha⟩

theorem cell32_full {p : Ptr} {f : BlockId × Nat → Option Byte} :
    ∀ a, cell32 Perm.full p f a → Full (a.cells (loc32 p)) :=
  fun _ ha => ⟨_, ha.1 _ (loc32_mem p)⟩

theorem any32_full {p : Ptr} : ∀ a, any32 p a → Full (a.cells (loc32 p)) :=
  fun a ⟨_, ha⟩ => cell32_full a ha

theorem any32_some {p : Ptr} : ∀ a, any32 p a → ∃ v, HasCell (loc32 p) v a :=
  fun a ⟨_, ha⟩ => cell32_some a ha

/-- A load of the bytes of `x` answers `x`. -/
theorem loadAns_bytes32 (g : Glob) (p : Ptr) (x : BitVec 32) :
    loadAns g (.int 32) p (bytes32 p x) .alive = syncI32 x :=
  loadAns_encode g (.int 32) p (syncI32 x) rfl rfl

/-- **The bytes on its cells determine an `i32`.** -/
theorem bytes32_inj {p : Ptr} {x y : BitVec 32}
    (h : ∀ l, cells32 p l → bytes32 p x l = bytes32 p y l) : x = y := by
  have hr : readOwned p (Ty.int 32).storeSize (bytes32 p x) .alive =
      readOwned p (Ty.int 32).storeSize (bytes32 p y) .alive := by
    simp only [readOwned, reduceCtorEq, ↓reduceIte]
    apply List.map_congr_left
    intro i hi
    have h4 : i < 4 := by simpa using List.mem_range.mp hi
    rw [h _ ⟨rfl, Nat.le_add_right _ _, by show p.off.toNat + i < p.off.toNat + 4; omega⟩]
  have e : loadAns (globOf Mem.empty) (.int 32) p (bytes32 p x) .alive =
      loadAns (globOf Mem.empty) (.int 32) p (bytes32 p y) .alive := by
    unfold loadAns; rw [hr]
  rw [loadAns_bytes32, loadAns_bytes32] at e
  simpa [syncI32] using e

/-- **Two owners of the cell at `p`, each beside something, agree on the `i32` it holds.** -/
theorem pt32_agree {q q' : Perm} {p : Ptr} {x y : BitVec 32} {A B : LProp} {r : LRes}
    (h : ((pt32 q p x ∗ A) ∗ (pt32 q' p y ∗ B)) r) : x = y :=
  bytes32_inj fun _ hl => hasCell_agree (hasCell_sep_l (fun _ ha => hasCell_sep_l (cell32_has hl) ha) h)
    (hasCell_sep_r (fun _ hb => hasCell_sep_l (cell32_has hl) hb) h)

/-! ## The guard and the accesses -/

/-- A fact `Φ` on the heap's global part, read as the memory's global part at the empty stack. -/
def onGlob (Φ : Glob → Prop) (h : Heap) : Prop := Φ ((glob h).toGlob {})

/-- **The access guard of the `i32` cells at `ps`**: each block exists, is writable, and the access
is in bounds and aligned. -/
def Guard32 (ps : List Ptr) : Heap → Prop := onGlob fun g => ∀ p ∈ ps, AccessOK g p 4 4 .write

theorem Guard32.access {ps : List Ptr} {p : Ptr} (hp : p ∈ ps) :
    ∀ g, (fun g => ∀ p ∈ ps, AccessOK g p 4 4 .write) g → AccessOK g p 4 4 .write :=
  fun _ h => h p hp

/-- `store i32 x, ptr p, align 4`, as `Inst.exec` writes it. -/
def store32 (p : Ptr) (x : BitVec 32) : M Unit := memWrite (·.store (.int 32) (.val p) (syncI32 x) 4)

/-- `load i32, ptr p, align 4`, as `Inst.exec` reads it. -/
def load32 (p : Ptr) : M Val := memRead (·.loadU (.int 32) (.val p) 4)

theorem store32_eq (p : Ptr) (x : BitVec 32) :
    store32 p x = memOp heapL id (HOp.store {} (.int 32) (.val p) (syncI32 x) 4) := by
  unfold store32
  rw [memWrite_store_generic]
  exact memOpL_stL_plain _ _ rfl (stackFree _ rfl)

theorem load32_eq (p : Ptr) : load32 p = memOp heapL id (HOp.load {} (.int 32) (.val p) 4) := by
  unfold load32
  rw [memRead_load_generic]
  exact memOpL_stL_plain _ _ rfl (stackFree _ rfl)

section Triples

variable {Φ : Glob → Prop} {QE : HEAssn} {D : DivPost Event}

/-- The guard is kept by an operation that keeps the global part. -/
theorem onGlob_set {s : St} {m' : Heap} (hg : onGlob Φ (heapL.get s))
    (he : (glob m').toGlob {} = (glob (heapL.get s)).toGlob {}) : onGlob Φ (heapL.get (heapL.set m' s)) := by
  rw [heapL.get_set]; unfold onGlob at hg ⊢; rw [he]; exact hg

/-- **A store into the `i32` cell at `p`**, owned in full, framed by `F`, under a guard `Φ` that
gives the access rule; the guard is kept. -/
@[lspec]
theorem triple_store32 {p : Ptr} (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .write) (x : BitVec 32)
    (F : LProp) :
    LTriple heapL (store32 p x) (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (any32 p ∗ F) r)
      (fun _ _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 Perm.full p x ∗ F) r) QE D := by
  rw [store32_eq]
  refine (LTriple.exists (P := fun f _ s _ r => onGlob Φ (heapL.get s) ∧ (cell32 Perm.full p f ∗ F) r)
    fun f => ?_).pre ?_
  · refine ((LTriple.memOp (L := heapL) (ι := id) (QE := fun _ _ _ _ => False)
      (LocalG.heap (ho := HOp.store {} (.int 32) (.val p) (syncI32 x) 4) rfl (stackFree _ rfl)
        (store_localG (.int 32) p (syncI32 x) 4 rfl rfl Perm.full f))
      (fun _ s _ => onGlob Φ (heapL.get s)) (fun _ _ s _ => onGlob Φ (heapL.get s))
      (fun _ s _ hg => hΦ _ hg) (fun _ _ _ _ _ hg he => onGlob_set hg he)
      (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
    · rintro o s hi r ⟨hg, a, b, hj, ha, hb⟩; exact ⟨b, a, hj.comm, hb, hg, ha⟩
    · rintro v o s hi r ⟨a, b, hj, ha, hg, hb⟩; exact ⟨hg, b, a, hj.comm, hb, ha⟩
    · rintro e s hi r h; exact (sep_elim_right h fun _ h => h).elim
  · rintro o s hi r ⟨hg, a, b, hj, ⟨f, ha⟩, hb⟩
    exact ⟨f, hg, a, b, hj, ha, hb⟩

/-- **A load of the `i32` cell at `p`**, at any permission, framed by `F`: it answers the `i32` the
cell holds. -/
@[lspec]
theorem triple_load32 {p : Ptr} (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .read) (q : Perm)
    (x : BitVec 32) (F : LProp) :
    LTriple heapL (load32 p) (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r)
      (fun v _ s _ r => v = syncI32 x ∧ (onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r)) QE D := by
  rw [load32_eq]
  refine ((LTriple.memOp (L := heapL) (ι := id) (QE := fun _ _ _ _ => False)
    (LocalG.heap (ho := HOp.load {} (.int 32) (.val p) 4) rfl (stackFree _ rfl)
      (load_localG (.int 32) p 4 rfl q q (bytes32 p x) .alive (by decide)))
    (fun _ s _ => onGlob Φ (heapL.get s)) (fun v _ s _ => v = syncI32 x ∧ onGlob Φ (heapL.get s))
    (fun _ s _ hg => ⟨hΦ _ hg, LoadOK.of_int_val (loadAns_bytes32 _ p x)⟩) ?_
    (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro v o s hi m' hg ⟨he, hv⟩
    exact ⟨hv.trans (loadAns_bytes32 _ p x), onGlob_set hg he⟩
  · rintro o s hi r ⟨hg, a, b, hj, ha, hb⟩; exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi r ⟨a, b, hj, ha, ⟨hv, hg⟩, hb⟩; exact ⟨hv, hg, b, a, hj.comm, hb, ha⟩
  · rintro e s hi r h; exact (sep_elim_right h fun _ h => h).elim

/-- **A read-modify-write of the `i32` cell at `p`**, at permission `q` (full if the update writes),
on the cell holding `x`, framed by `F`: the update answering `(res, w)` on `x`, the cell holds `y`
after. -/
@[lspec]
theorem triple_rmw32 {p : Ptr} (hΦ : ∀ g, Φ g → AccessOK g p 4 4 .write) (u : Mem.RmwUpd)
    (res : Val) (w : Option Val) (hw : ∀ v, w = some v → (Ty.int 32).admits v = true) (q : Perm)
    (hq : w.isSome = true → q = Perm.full) (x y : BitVec 32)
    (hy : rmwCells (.int 32) p (bytes32 p x) w = bytes32 p y)
    (hu : ∀ g : Glob, u (globRecs g) (syncI32 x) = .ok (res, w)) (F : LProp) :
    LTriple heapL (memOp heapL id (HOp.rmw (.int 32) (.val p) 4 u) : M Val)
      (fun _ s _ r => onGlob Φ (heapL.get s) ∧ (pt32 q p x ∗ F) r)
      (fun v _ s _ r => v = res ∧ (onGlob Φ (heapL.get s) ∧ (pt32 q p y ∗ F) r)) QE D := by
  have hloc := LocalG.heap (ho := HOp.rmw (.int 32) (.val p) 4 u) rfl (stackFree _ rfl)
    (rmw_localG (.int 32) p 4 u rfl res w hw q q hq (bytes32 p x))
  refine ((LTriple.memOp (L := heapL) (ι := id) (QE := fun _ _ _ _ => False) hloc
    (fun _ s _ => onGlob Φ (heapL.get s)) (fun v _ s _ => v = res ∧ onGlob Φ (heapL.get s))
    (fun _ s _ hg => ⟨hΦ _ hg, LoadOK.of_int_val (loadAns_bytes32 _ p x),
      (congrArg (u _) (loadAns_bytes32 _ p x)).trans (hu _)⟩) ?_
    (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro v o s hi m' hg ⟨he, hv⟩
    exact ⟨hv, onGlob_set hg he⟩
  · rintro o s hi r ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi r ⟨a, b, hj, ha, ⟨hv, hg⟩, hb⟩
    refine ⟨hv, hg, b, a, hj.comm, ?_, ha⟩
    show blockPt _ q (bytes32 p y) _ _ _ b
    rw [← hy]
    exact hb
  · rintro e s hi r h; exact (sep_elim_right h fun _ h => h).elim

end Triples

/-! ## A start heap of `n` `i32` global blocks -/

/-- An `i32` global block at address `a`: writable, of size 4, aligned to 4. -/
def blk32 (a : Nat) : BlockMeta :=
  { size := 4, align := 4, addr := BitVec.ofNat 64 a, kind := .global, live := .alive }

/-- The `i32` of block `b`, at offset `0`. -/
def ptr32 (b : BlockId) : Ptr := ⟨b, 0, []⟩

/-- The bytes of the initial stores `ws` (a block and the `i32` stored at its offset `0`); the
first store to a block wins. -/
def init32 : List (BlockId × BitVec 32) → Mem.Contents
  | [] => ∅
  | (b, x) :: ws => Mem.writeList (init32 ws) b 0 (encode (.int 32) (syncI32 x))

/-- **`n` `i32` global blocks** after the null block, block `b` at address `16 b`, holding what the
stores `ws` wrote, poison elsewhere. -/
def heap32 (n : Nat) (ws : List (BlockId × BitVec 32)) : Heap :=
  { blocks := (BlockMeta.null :: (List.range n).map fun i => blk32 (16 * (i + 1))).toArray,
    contents := init32 ws }

theorem init32_nil (l : BlockId × Nat) : (init32 [])[l]? = none := by simp [init32]

/-- The first store to a block gives its cells. -/
theorem init32_head {b : BlockId} {x : BitVec 32} {ws : List (BlockId × BitVec 32)}
    {l : BlockId × Nat} (hl : cells32 (ptr32 b) l) :
    (init32 ((b, x) :: ws))[l]? = bytes32 (ptr32 b) x l := by
  obtain ⟨h1, -, h2⟩ := hl
  simp only [init32, Mem.getElem?_writeList, length_encode, bytes32]
  rw [ite_eq_left ⟨h1, Nat.zero_le _, h2⟩]
  rfl

/-- A store to another block leaves a cell as it was. -/
theorem init32_ne {b : BlockId} {x : BitVec 32} {ws : List (BlockId × BitVec 32)}
    {l : BlockId × Nat} (hl : l.1 ≠ b) : (init32 ((b, x) :: ws))[l]? = (init32 ws)[l]? := by
  simp only [init32, Mem.getElem?_writeList]
  rw [ite_eq_right fun h => hl h.1]

/-- Every stored byte is in the first four of a block some store names. -/
theorem init32_mem {ws : List (BlockId × BitVec 32)} {l : BlockId × Nat} (h : l ∈ init32 ws) :
    (∃ x, (l.1, x) ∈ ws) ∧ l.2 < 4 := by
  induction ws with
  | nil => simp [init32] at h
  | cons w ws ih =>
    obtain ⟨b, x⟩ := w
    simp only [init32, Mem.mem_writeList, length_encode] at h
    rcases h with ⟨h1, -, h2⟩ | h
    · exact ⟨⟨x, by rw [h1]; exact List.mem_cons_self ..⟩, h2⟩
    · obtain ⟨⟨y, hy⟩, h2⟩ := ih h
      exact ⟨⟨y, List.mem_cons_of_mem _ hy⟩, h2⟩

/-- The blocks of `heap32 n ws`. -/
theorem heap32_meta {n : Nat} {ws : List (BlockId × BitVec 32)} {b : BlockId} :
    ((heap32 n ws).toMem {}).meta? b =
      if b = 0 then some BlockMeta.null else if b ≤ n then some (blk32 (16 * b)) else none := by
  rcases b with _ | b
  · rfl
  · simp only [Mem.meta?, heap32, Heap.toMem, List.getElem?_toArray, List.getElem?_cons_succ,
      List.getElem?_map, Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h : b < n
    · simp [h, show b + 1 ≤ n by omega]
    · simp [h, show ¬ b + 1 ≤ n by omega]

theorem heap32_meta_blk {n : Nat} {ws : List (BlockId × BitVec 32)} {b : Nat} (h0 : 0 < b)
    (hb : b ≤ n) : ((heap32 n ws).toMem {}).meta? b = some (blk32 (16 * b)) := by
  rw [heap32_meta, ite_eq_right (Nat.pos_iff_ne_zero.mp h0), ite_eq_left hb]

/-- The blocks of `heap32 n ws`, by cases. -/
theorem heap32_meta_cases {n : Nat} {ws : List (BlockId × BitVec 32)} {b : BlockId} {k : BlockMeta}
    (hk : ((heap32 n ws).toMem {}).meta? b = some k) :
    (b = 0 ∧ k = BlockMeta.null) ∨ (0 < b ∧ b ≤ n ∧ k = blk32 (16 * b)) := by
  rw [heap32_meta] at hk
  by_cases h0 : b = 0
  · rw [ite_eq_left h0] at hk; cases hk; exact .inl ⟨h0, rfl⟩
  rw [ite_eq_right h0] at hk
  by_cases hb : b ≤ n
  · rw [ite_eq_left hb] at hk; cases hk; exact .inr ⟨Nat.pos_of_ne_zero h0, hb, rfl⟩
  · rw [ite_eq_right hb] at hk; cases hk

theorem blk32_addr {n b : Nat} (hn : 16 * n + 4 < 2 ^ 64) (hb : b ≤ n) :
    (blk32 (16 * b)).addr.toNat = 16 * b := by
  show (BitVec.ofNat 64 (16 * b)).toNat = 16 * b
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

theorem blk32_static {n b : Nat} (hn : 16 * n + 4 < 2 ^ 47) (hb : b ≤ n) (h0 : b ≠ 0) :
    Layout.Static Mem.layout (blk32 (16 * b)).size (max (blk32 (16 * b)).align 1)
      (blk32 (16 * b)).addr.toNat := by
  rw [blk32_addr (by omega) hb]
  exact ⟨by omega, by show 16 * b % 4 = 0; omega, by show 16 * b + 4 < 2 ^ 47; omega⟩

theorem blk32_disjoint {n b b' : Nat} (hn : 16 * n + 4 < 2 ^ 64) (hb : b ≤ n) (hb' : b' ≤ n)
    (hne : b ≠ b') :
    Layout.Disjoint (blk32 (16 * b)).addr.toNat (blk32 (16 * b)).size (blk32 (16 * b')).range := by
  show 4 = 0 ∨ 4 = 0 ∨ (blk32 (16 * b)).addr.toNat + 4 ≤ (blk32 (16 * b')).addr.toNat ∨
    (blk32 (16 * b')).addr.toNat + 4 ≤ (blk32 (16 * b)).addr.toNat
  rw [blk32_addr hn hb, blk32_addr hn hb']
  omega

/-- **The start heap is well formed**, for addresses below the layout's bound (`Mem.layout`) and
stores to its blocks. -/
theorem heap32_wf {n : Nat} {ws : List (BlockId × BitVec 32)} (hn : 16 * n + 4 < 2 ^ 47)
    (hws : ∀ w ∈ ws, 0 < w.1 ∧ w.1 ≤ n) : Heap.Wf (heap32 n ws) := by
  have hn64 : 16 * n + 4 < 2 ^ 64 := by omega
  refine ⟨by simp [heap32, Heap.toMem], fun b o hbo => ?_, ⟨fun k hk => ?_, fun b k hk hb => ?_,
    fun b b' k k' hne hk hk' _ _ => ?_, fun b k hk _ => ?_⟩⟩
  · obtain ⟨⟨x, hx⟩, ho⟩ := init32_mem (l := (b, o)) hbo
    obtain ⟨h0, hbn⟩ := hws _ hx
    exact ⟨_, heap32_meta_blk h0 hbn, ho⟩
  · rcases heap32_meta_cases hk with ⟨-, rfl⟩ | ⟨h0, -⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h0 (Nat.lt_irrefl 0)
  · rcases heap32_meta_cases hk with ⟨h0, -⟩ | ⟨-, hbn, rfl⟩
    · exact absurd h0 hb
    exact blk32_static hn hbn hb
  · rcases heap32_meta_cases hk with ⟨-, rfl⟩ | ⟨-, hbn, rfl⟩
    · exact .inl rfl
    rcases heap32_meta_cases hk' with ⟨-, rfl⟩ | ⟨-, hbn', rfl⟩
    · exact .inr (.inl rfl)
    exact blk32_disjoint hn64 hbn hbn' hne
  · rcases heap32_meta_cases hk with ⟨-, rfl⟩ | ⟨-, hbn, rfl⟩
    · simp [BlockMeta.null]
    · show (blk32 (16 * b)).addr.toNat + 4 ≤ 2 ^ 64
      have hbn' : (b : Nat) ≤ n := hbn
      rw [blk32_addr hn64 hbn]; omega

/-- **Every block of the start heap passes the access guard** of its `i32`. -/
theorem heap32_access {n : Nat} {ws : List (BlockId × BitVec 32)} {b : BlockId} (h0 : 0 < b)
    (hb : b ≤ n) : AccessOK ((glob (heap32 n ws)).toGlob {}) (ptr32 b) 4 4 .write := by
  have e : ((glob (heap32 n ws)).toGlob {}).blocks[b]? = some (normLive (blk32 (16 * b))) := by
    show ((heap32 n ws).blocks.map normLive)[b]? = _
    rw [Array.getElem?_map]
    exact congrArg (Option.map normLive) (heap32_meta_blk (ws := ws) h0 hb)
  exact ⟨Nat.pos_iff_ne_zero.mp h0, _, e, rfl, fun _ => rfl, by show 0 + 4 ≤ 4; decide,
    ⟨by show 0 < 4; decide, .inl (by show 4 % 4 = 0; decide)⟩, .inl (by show 0 % 4 = 0; decide)⟩

/-- The part of the view of heap `h` on the blocks `B`: their cells and records. -/
def viewOn (h : Heap) (B : BlockId → Bool) : LRes :=
  ⟨fun l => bif B l.1 then (FVM.Memory.view (μ := Heap) h).cells l else none,
    fun k => bif B k then (FVM.Memory.view (μ := Heap) h).recs k else none⟩

theorem viewOn_join (h : Heap) {B₁ B₂ : BlockId → Bool} (hd : ∀ b, B₁ b = true → B₂ b = false) :
    Res.Join (viewOn h B₁) (viewOn h B₂) (viewOn h fun b => B₁ b || B₂ b) := by
  refine ⟨fun l => ?_, fun k => ?_⟩
  · show EJoin (bif B₁ l.1 then _ else none) (bif B₂ l.1 then _ else none)
      (bif (B₁ l.1 || B₂ l.1) then _ else none)
    cases h1 : B₁ l.1
    · exact EJoin.none_left.2 (by simp)
    · rw [hd _ h1]; exact EJoin.none_right.2 rfl
  · show EJoin (bif B₁ k then _ else none) (bif B₂ k then _ else none)
      (bif (B₁ k || B₂ k) then _ else none)
    cases h1 : B₁ k
    · exact EJoin.none_left.2 (by simp)
    · rw [hd _ h1]; exact EJoin.none_right.2 rfl

theorem viewOn_rest (h : Heap) (B : BlockId → Bool) :
    Res.Join (viewOn h fun b => !B b) (viewOn h B) (FVM.Memory.view (μ := Heap) h) := by
  refine ⟨fun l => ?_, fun k => ?_⟩
  · show EJoin (bif !B l.1 then _ else none) (bif B l.1 then _ else none) _
    cases B l.1
    · exact EJoin.none_right.2 rfl
    · exact EJoin.none_left.2 rfl
  · show EJoin (bif !B k then _ else none) (bif B k then _ else none) _
    cases B k
    · exact EJoin.none_right.2 rfl
    · exact EJoin.none_left.2 rfl

/-- A part of the view is owned. -/
theorem own_viewOn {P : LProp} {h : Heap} {B : BlockId → Bool} (hP : P (viewOn h B)) : own P h :=
  ⟨_, _, viewOn_rest h B, hP⟩

/-- **A block's part of the view is its `i32` cell in full**, holding the heap's bytes. -/
theorem cell32_viewOn {h : Heap} {b : BlockId} {k : BlockMeta} (hk : (h.toMem {}).meta? b = some k)
    (hs : k.size = 4) (hl : k.live = .alive) :
    cell32 Perm.full (ptr32 b) (fun l => h.contents[l]?) (viewOn h (· == b)) := by
  have hoff : (ptr32 b).off.toNat = 0 := rfl
  refine ⟨fun l hl' => ?_, fun l hl' => ?_, ?_, fun k' hk' => ?_⟩
  · obtain ⟨h1, -, h2⟩ := hl'
    have h1' : l.1 = b := h1
    have h2' : l.2 < 4 := h2
    show (bif l.1 == b then (hcellOf h l).map _ else none) = _
    rw [show (l.1 == b) = true from beq_iff_eq.mpr h1', Bool.cond_true]
    simp only [hcellOf, cellOf, h1', hk, hs, h2', ite_true, Option.map_some]
    rfl
  · show (bif l.1 == b then (hcellOf h l).map _ else none) = none
    by_cases h1 : l.1 = b
    · rw [show (l.1 == b) = true from beq_iff_eq.mpr h1, Bool.cond_true]
      simp only [hcellOf, cellOf, h1, hk, hs]
      rw [ite_eq_right fun h2 => hl' ⟨h1, by rw [hoff]; exact Nat.zero_le _, by rw [hoff]; exact h2⟩]
      rfl
    · rw [show (l.1 == b) = false from beq_false_of_ne h1, Bool.cond_false]
  · show (bif b == b then (hinfoOf h b).map _ else none) = _
    simp only [beq_self_eq_true, Bool.cond_true, hinfoOf, infoOf, hk, hl, Option.map_some]
  · show (bif k' == b then _ else none) = none
    rw [show (k' == b) = false from beq_false_of_ne hk', Bool.cond_false]

/-- Distinct blocks' parts make the part on all of them. -/
theorem sepAll_viewOn {h : Heap} {A : BlockId → LProp} :
    ∀ (ts : List BlockId), ts.Nodup → (∀ t ∈ ts, A t (viewOn h (· == t))) →
      sepAll ts A (viewOn h fun b => ts.contains b)
  | [], _, _ => rfl
  | t :: ts, hnd, hA => by
    have hj := viewOn_join h (B₁ := (· == t)) (B₂ := fun b => ts.contains b) fun b hb => by
      rw [beq_iff_eq] at hb; subst hb
      simpa using (List.nodup_cons.1 hnd).1
    have e : (fun b => (b == t) || ts.contains b) = fun b => (t :: ts).contains b :=
      funext fun b => (List.contains_cons).symm
    rw [e] at hj
    exact ⟨_, _, hj, hA t (List.mem_cons_self ..), sepAll_viewOn ts (List.nodup_cons.1 hnd).2
      fun u hu => hA u (List.mem_cons_of_mem _ hu)⟩

/-- **The start heap's view owns every block's `i32` cell in full**, holding what the stores
wrote. -/
theorem own_heap32 (n : Nat) (ws : List (BlockId × BitVec 32)) :
    own (sepAll (List.range' 1 n) fun b => cell32 Perm.full (ptr32 b) fun l => (init32 ws)[l]?)
      (heap32 n ws) :=
  own_viewOn (sepAll_viewOn _ List.nodup_range' fun t ht => by
    rw [List.mem_range'_1] at ht
    exact cell32_viewOn (heap32_meta_blk (b := t) (by omega) (by omega)) rfl rfl)

end LLVM2Lean.IR

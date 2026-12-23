import FVM.Core.Memory.Bridge
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# Guarded locality of LLVM's memory operations

Over the lawful instance of `Model.Instance` and `Model.Laws`, `load`, `store`, `free` and
`alloca` get their `LocalG` (docs: what LLVM2Lean takes from FVM, "Local specifications of memory
operations"). All four go through `LocalG.of_spec` (the frame laws only, **no `readDet`**): the
owned cells and the owned liveness fix every value the operation reads, and the rest of what it
reads (static fields, `hidden`, the alive set, frames) is global, so the spec can be proved at every
state directly. `of_rep` would only help if the spec were easier at a canonical state; it is not,
since `run` is the same function of `glob` and the owned part everywhere (that is `readDet`).

**What the precondition owns, and what the guard `G` asks of the global part.** Alive-ness is in
`glob`, but the liveness token (`Info`) is still what decides between `alive`, `dead` and
`freed`, so every access owns the block's record:

| operation | owns (pre) | guard `G` on `Γ` | `G'` | failures |
|---|---|---|---|---|
| `load` | the accessed cells at any `p`, the record at any `q`, alive | `AccessOK _ .read`: non-null, not hidden, in bounds, aligned; and `LoadOK` (`Fixed.loadRefusal` is `none`) | `glob` unchanged; the answer is `loadAns` of the owned values and `glob` | none |
| `store` | the accessed cells in full, the record (alive) at any `q` | `AccessOK _ .write` (also not read-only) | `glob` unchanged | none |
| `free` | the record in full, not freed | offset 0 and a heap block of the family (static) | the alive set loses the block (`freedGlob`) | none |
| `alloca` | nothing (`emp`) | a frame exists | `AllocaG`: the new block's record pushed, the innermost frame registers it, the id is the old count, not null | `oom` only |

The guard is about global facts that LLVM checks at run time; the owned record carries the
lifecycle. **Global, not static**: the instance's rely `GRel` lets the `hidden` flags and the
frames move (a `tail` call and a `tail` memory intrinsic hide the caller's stack while they run,
`hideFrame`), so the access guard (its `hidden = false`) and `alloca`'s guard (`frames ≠ []`) are
not `GRel`-stable. Both are `CallKept`-stable, and a whole call keeps `CallKept` from its start to
its return or unwinding to the caller (`CallKept.accessOK`, `CallKept.frames_ne_nil`,
`IR/CallKept/Defs.lean`; the call rule of the local triple, `IR/CallKept/Logic.lean`). A `tail`
call has hidden the caller's stack before the callee starts; the reveal when the caller resumes
gives those blocks back (`callInst_kept`, `IR/CallKept/Steps.lean`). A `free` needs only the
record, not the cells: the frame may keep permission on the freed block's cells, but any later
access needs the record, now `freed`.

Instance-level helpers: the class projections unfold to `cellOf`, `infoOf`, `globOf`, `run`, `fp`
by `rfl` (`cell?_eq`, `info?_eq`, `glob_eq`), through which the generic `Res.after_*` lemmas give
the new owned part; `blockPt` is a one-block points-to for a byte range with its record.

`AccessOK.toRead` and `loadAns_encode` chain a store's `LocalG` into a load's. `alloca`'s `G'` is
exactly `Mem.alloca`'s move of the global part, so its post-state meets the next operations'
guards: a frame is left (`AllocaG.frames_ne_nil`, a second `alloca`), the new block passes the
access guard (`AllocaG.accessOK_new`), an existing block keeps it (`AllocaG.accessOK_old`), and the
move is within the rely (`AllocaG.grel`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel MProp

/-- Resources of the LLVM instance. -/
abbrev LRes := Res BlockId (BlockId × Nat) (Option Byte) Live
/-- Assertions of the LLVM instance. -/
abbrev LProp := MProp BlockId (BlockId × Nat) (Option Byte) Live

/-- A step that keeps which cells (records) exist, stated with the instance's observers, gives
the implication the generic `Res.after_cell_none` (`Res.after_rec_none`) asks. A generic `Option`
fact, stated here for these uses (`blockPt_after`, `free_localG`, `Model.SepBulk`). -/
theorem isSome_imp {α : Type} {a b : Option α} (h : a.isSome = b.isSome) : a.isSome → b.isSome :=
  fun h' => h ▸ h'

/-! ## Assertions -/

/-- **A block's byte range and its record**: exactly the cells `S` (at permission `p`, values `f`)
and the record of `blk` (at permission `q`, value `lv`). -/
def blockPt (S : BlockId × Nat → Prop) (p : Perm) (f : BlockId × Nat → Option Byte)
    (blk : BlockId) (q : Perm) (lv : Live) : LProp := fun r =>
  (∀ l, S l → r.cells l = some (p, f l)) ∧ (∀ l, ¬ S l → r.cells l = none) ∧
    r.recs blk = some (q, lv) ∧ ∀ k, k ≠ blk → r.recs k = none

/-- A `blockPt` owner after a step that creates and removes no cell or record. -/
theorem blockPt_after {b : LRes} {m m' : Mem} {S : BlockId × Nat → Prop} {p q : Perm}
    {f f' : BlockId × Nat → Option Byte} {blk : BlockId} {lv lv' : Live}
    (hb : blockPt S p f blk q lv b)
    (hcd : ∀ l, (cellOf m' l).isSome = (cellOf m l).isSome)
    (hrd : ∀ k, (infoOf m' k).isSome = (infoOf m k).isSome)
    (hv : ∀ l, S l → cellOf m' l = some (f' l)) (hi : infoOf m' blk = some lv') :
    blockPt S p f' blk q lv' (b.after m m') := by
  refine ⟨fun l hl => ?_, fun l hl => Res.after_cell_none (μ := Mem) (hb.2.1 l hl)
    (isSome_imp (hcd l)), ?_, fun k hk => Res.after_rec_none (μ := Mem) (hb.2.2.2 k hk)
    (isSome_imp (hrd k))⟩
  · rw [Res.after_cell_some (μ := Mem) (hb.1 l hl), cell?_eq, hv l hl]; rfl
  · rw [Res.after_rec_some (μ := Mem) hb.2.2.1, info?_eq, hi]; rfl

/-! ## The guard: the access rule's global part -/

/-- **The access rule's global part** (`Mem.check` minus the lifecycle): non-null block that
exists, not hidden (by a `tail` call or a `tail` memory intrinsic), writable for a write, in
bounds and aligned on every layout (`BlockMeta.alignsFor`, in `Mem.check_eq_ok_iff`'s form): the
block has an alignment, and each divisibility fact of its alignment clause holds or `q`'s
`llvm.ptrmask` anchor aligns the address instead (`Ptr.maskAligns`; a guard proved from the block
clause gives each fact by `Or.inl`). Global, not `GRel`-stable (a `tail` call or a `tail` memory
intrinsic hides blocks); `CallKept`-stable, so a whole call keeps it (`CallKept.accessOK`,
`IR/CallKept/Defs.lean`). -/
def AccessOK (g : Glob) (q : Ptr) (n a : Nat) (acc : Mem.Access) : Prop :=
  q.blk ≠ 0 ∧ ∃ k, g.blocks[q.blk]? = some k ∧ k.hidden = false ∧
    (acc = .write → k.readOnly = false) ∧ q.off.toNat + n ≤ k.size ∧
    (0 < k.align ∧ (k.align % a = 0 ∨ q.maskAligns a = true)) ∧
    (q.off.toNat % a = 0 ∨ q.maskAligns a = true)

/-- **The guard from the block's record** `k` in the memory `m`, through the block clause: `q`'s
block is not null, `k` is not hidden and, for a write, not read-only; the access ends within `k`'s
size, and `a` divides both `k`'s alignment and `q`'s offset. `globOf` keeps these fields
(`normLive` changes the lifecycle only). The guards of a global's block after `initModule` go
through it (`InitGlobals.accessOK_read`, `_write`, `IR/Own/Globals.lean`; `BlkAt.accessOK`,
`IR/Own/BuiltinErrno.lean`). -/
theorem AccessOK.of_meta {m : Mem} {q : Ptr} {k : BlockMeta} {n a : Nat} {acc : Mem.Access}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hh : k.hidden = false)
    (hro : acc = .write → k.readOnly = false) (hsz : q.off.toNat + n ≤ k.size)
    (hal : 0 < k.align) (ha : k.align % a = 0) (ho : q.off.toNat % a = 0) :
    AccessOK (globOf m) q n a acc := by
  refine ⟨h0, normLive k, ?_, hh, fun hw => ?_, hsz, ⟨hal, .inl ha⟩, .inl ho⟩
  · simp only [globOf, Array.getElem?_map]
    rw [show m.blocks[q.blk]? = some k from hk]
    rfl
  · simpa [normLive, BlockMeta.readOnly] using hro hw

/-- The guard plus the owned liveness, alive, give a successful access check (`check_eq_ok_iff`). A
dead block's read is not decided by its record and the guard: it is `unsupported` once an alive
block has taken its addresses (`Mem.reused`), which the global alive set decides. -/
theorem check_of_guard {m : Mem} {q : Ptr} {n a : Nat} {acc : Mem.Access} {lv : Live}
    (hG : AccessOK (globOf m) q n a acc) (hi : infoOf m q.blk = some lv) (hlv : lv = .alive)
    (hw : acc = .write → lv = .alive) :
    ∃ k, m.meta? q.blk = some k ∧ k.live = lv ∧ m.check q n a acc = .ok k := by
  obtain ⟨h0, kg, hkg, hh, hro, hsz, hal, hoff⟩ := hG
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hkg
  have hk' : m.meta? q.blk = some k := hk
  have hl : k.live = lv := by simp [infoOf, hk'] at hi; exact hi
  refine ⟨k, hk', hl, Mem.check_eq_ok_iff.mpr ⟨h0, hk', by rw [hl, hlv]; decide, hh,
    fun h => ⟨hl ▸ hw h, hro h⟩, hsz, hal, hoff, fun _ => by simp [Mem.reused, hl, hlv]⟩⟩

/-! ## The guard through a re-rooted pointer -/

/-- **`q'` keeps `q`'s `llvm.ptrmask` anchors**: every `Root.mask` root of `q` is one of `q'`. A
pointer a call's entry re-roots (`Ptr.pruneRoots`, which drops only `arg` roots, then a new `arg`
root) keeps them (`Ptr.masksKept_argRoot`, `IR/Own/Writers.lean`), and so does `Ptr.add`, which
keeps the roots: at the same block and offset `q'` passes every guard `q` passes
(`AccessOK.retag_kept`), whatever the offset added to both. -/
def _root_.LLVM2Lean.IR.Ptr.MasksKept (q q' : Ptr) : Prop :=
  ∀ o g, Root.mask o g ∈ q.tags → Root.mask o g ∈ q'.tags

/-- A pointer without roots has no anchor to keep. -/
theorem _root_.LLVM2Lean.IR.Ptr.masksKept_of_nil {q q' : Ptr} (h : q.tags = []) : q.MasksKept q' :=
  fun _ _ hm => by simp [h] at hm

/-- **An anchor kept aligns as before**: at the same offset, the anchors `q'` keeps from `q` align
its address to every `k` they align `q`'s (`Ptr.maskAligns` reads the `mask` roots and the offset
alone). -/
theorem _root_.LLVM2Lean.IR.Ptr.MasksKept.maskAligns {q q' : Ptr} (h : q.MasksKept q')
    (ho : q'.off = q.off) {k : Nat} (hq : q.maskAligns k = true) : q'.maskAligns k = true := by
  simp only [Ptr.maskAligns, List.any_eq_true] at hq ⊢
  obtain ⟨r, hr, hf⟩ := hq
  cases r with
  | mask o g => exact ⟨_, h o g hr, by rw [ho]; exact hf⟩
  | _ => simp at hf

/-- **The guard through another pointer to the same place**: `q'` with `q`'s block and offset passes
`q`'s guard when it keeps the alignment `q`'s anchor gives at `a` (`hm`), the only part of the
guard that reads the roots. -/
theorem AccessOK.retag {g : Glob} {q q' : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hb : q'.blk = q.blk) (ho : q'.off = q.off)
    (hm : q.maskAligns a = true → q'.maskAligns a = true) : AccessOK g q' n a acc := by
  obtain ⟨h0, k, hk, hh, hro, hs, ⟨hal, h1⟩, h2⟩ := h
  exact ⟨by rwa [hb], k, by rwa [hb], hh, hro, by rwa [ho], ⟨hal, h1.imp_right hm⟩,
    by rw [ho]; exact h2.imp_right hm⟩

/-- `AccessOK.retag` for a pointer that keeps `q`'s anchors. -/
theorem AccessOK.retag_kept {g : Glob} {q q' : Ptr} {n a : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hb : q'.blk = q.blk) (ho : q'.off = q.off) (hm : q.MasksKept q') :
    AccessOK g q' n a acc :=
  h.retag hb ho (hm.maskAligns ho)

/-- `AccessOK.retag` at alignment 1, which every address meets: any roots. -/
theorem AccessOK.retag_one {g : Glob} {q q' : Ptr} {n : Nat} {acc : Mem.Access}
    (h : AccessOK g q n 1 acc) (hb : q'.blk = q.blk) (ho : q'.off = q.off) :
    AccessOK g q' n 1 acc := by
  obtain ⟨h0, k, hk, hh, hro, hs, ⟨hal, -⟩, -⟩ := h
  exact ⟨by rwa [hb], k, by rwa [hb], hh, hro, by rwa [ho], ⟨hal, .inl (Nat.mod_one _)⟩,
    .inl (Nat.mod_one _)⟩

/-- **The guard of a sub-range at alignment 1, through any pointer to it**: `sz` bytes at `q'`, in
`q`'s block at `d` bytes past `q`, inside a range of `n` bytes from `q` that its guard covers, for
the same access. `q'` may carry other roots than `q` (a callee's parameter has its own `arg` root):
at alignment 1 the guard reads none (`AccessOK.retag_one`). -/
theorem AccessOK.sub_at {g : Glob} {q q' : Ptr} {n a d sz : Nat} {acc : Mem.Access}
    (h : AccessOK g q n a acc) (hb : q'.blk = q.blk) (ho : q'.off.toNat = q.off.toNat + d)
    (hd : d + sz ≤ n) : AccessOK g q' sz 1 acc := by
  obtain ⟨h0, k, hk, hh, hro, hs, ⟨hka, -⟩, -⟩ := h
  exact ⟨by rwa [hb], k, by rwa [hb], hh, hro, by rw [ho]; omega, ⟨hka, .inl (Nat.mod_one _)⟩,
    .inl (Nat.mod_one _)⟩

/-! ## What reads only the global part see -/

/-- A memory with global part `g` and no bytes. -/
def Glob.toMem (g : Glob) : Mem :=
  { blocks := g.blocks, contents := ∅, frames := g.frames, used := g.used, peak := g.peak }

/-- An integer load's view of pointer fragments is a function of the global part. -/
theorem loadBytes_toMem (m : Mem) : (globOf m).toMem.loadBytes = m.loadBytes := by
  have hu : ∀ b, (globOf m).toMem.unnamedAt b = m.unnamedAt b := fun b => by
    simp only [Mem.unnamedAt, map_meta?_glob m b (·.unnamed) (fun _ => rfl)]; rfl
  have hl : ∀ b, (globOf m).toMem.labelAt b = m.labelAt b := fun b => by
    simp only [Mem.labelAt, map_meta?_glob m b (·.label) (fun _ => rfl)]; rfl
  have ha : ∀ p : Ptr, (globOf m).toMem.addrOf p = m.addrOf p := fun p => by
    simp only [Mem.addrOf, map_meta?_glob m p.blk (fun k => k.addr + p.off) (fun _ => rfl)]; rfl
  have hr : (globOf m).toMem.resolveByte = m.resolveByte := by
    funext x
    cases x with
    | bits | unspec => rfl
    | frag p i => simp only [Mem.resolveByte_frag, hu, hl, ha]
  funext t bs
  simp only [Mem.loadBytes, hr]

/-- The bytes a load reads, from the owned cell values `f` and the owned liveness `lv`. -/
def readOwned (q : Ptr) (n : Nat) (f : BlockId × Nat → Option Byte) (lv : Live) : List Byte :=
  if lv = .dead then Byte.poisons n
  else (List.range n).map fun i => (f (q.blk, q.off.toNat + i)).getD Byte.poison

/-- **A load's answer**, from the global part and the owned part. -/
def loadAns (g : Glob) (t : Ty) (q : Ptr) (f : BlockId × Nat → Option Byte) (lv : Live) : Val :=
  decode t (g.toMem.loadBytes t (readOwned q t.storeSize f lv))

/-- **A load's bytes need no refusal** (`Fixed.loadRefusal`: no unspecified byte, and no address
bits the model does not give, at a leaf of `t`), from the global part and the owned part: what the
load the semantics runs (`Mem.loadU`) asks beyond the access guard. -/
def LoadOK (g : Glob) (t : Ty) (q : Ptr) (f : BlockId × Nat → Option Byte) (lv : Live) : Prop :=
  Fixed.loadRefusal g.toMem.fixedOf t (readOwned q t.storeSize f lv) = none

/-- The fixed fields read off the global part are the memory's. -/
theorem fixedOf_toMem (m : Mem) : (globOf m).toMem.fixedOf = m.fixedOf := by
  funext b; rw [fixedOf_glob m b]; rfl

theorem contents_of_cellOf {m : Mem} {l : BlockId × Nat} {x : Option Byte}
    (h : cellOf m l = some x) : m.contents[l]? = x := by
  unfold cellOf at h
  cases hm : m.meta? l.1 with
  | none => rw [hm] at h; cases h
  | some k =>
    rw [hm] at h
    dsimp only at h
    split at h
    · exact Option.some.inj h
    · cases h

/-! ## `load` -/

/-- **`load`**: the accessed cells at any permission `p` (values `f`) and the block's record at
any permission `q`, alive (a dead block's load is `unsupported` once an alive block has taken its
addresses, `Mem.reused`, which no owned record decides), with the guard that the bytes need no
refusal (`LoadOK`). The answer
is `loadAns` of the global part and the owned values; nothing changes; no failure. -/
theorem load_localG (t : Ty) (r : Ptr) (a : Nat) (ht : t.storable = true) (p q : Perm)
    (f : BlockId × Nat → Option Byte) (lv : Live) (hlv : lv = .alive) :
    LocalG Mem (Op.load {} t (.val r) a)
      (fun g => AccessOK g r t.storeSize a .read ∧ LoadOK g t r f lv)
      (blockPt (cellsIn r.blk r.off.toNat t.storeSize) p f r.blk q lv)
      (fun _ => blockPt (cellsIn r.blk r.off.toNat t.storeSize) p f r.blk q lv)
      (fun v g g' => g' = g ∧ v = loadAns g t r f lv) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some lv := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l hl)
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard hG.1 hi hlv (fun h => nomatch h)
  have hbytes : m.bytesOf k r t.storeSize = readOwned r t.storeSize f lv := by
    simp only [Mem.bytesOf, readOwned, hkl]
    split
    · rfl
    · simp only [Mem.readBytes]
      apply List.map_congr_left
      intro i hi'
      have hin : cellsIn r.blk r.off.toNat t.storeSize (r.blk, r.off.toNat + i) :=
        ⟨rfl, Nat.le_add_right _ _, by
          show r.off.toNat + i < r.off.toNat + t.storeSize; have := List.mem_range.mp hi'; omega⟩
      simp only [Mem.byteAt, ExtTreeMap.getD_eq_getD_getElem?, contents_of_cellOf (hc _ hin)]
  have hR : Fixed.loadRefusal m.fixedOf t (m.bytesOf k r t.storeSize) = none := by
    rw [hbytes, ← fixedOf_toMem]; exact hG.2
  have hrun : MemModel.run (μ := Mem) (Op.load {} t (.val r) a) m =
      .ok (decode t (m.loadBytes t (m.bytesOf k r t.storeSize)), m) := by
    show withMem m (m.loadViaU {} t (.val r) a) = _
    rw [Mem.loadViaU_generic, Mem.loadU_eq_load ht hck hR, Mem.load_eq ht hck]; rfl
  refine ⟨⟨fun l hl => ?_, fun _ h => h.elim, fun k' hk' => ?_, fun _ h => h.elim⟩, ?_⟩
  · rw [hb.1 l hl.1]; rfl
  · rw [hk'.1, hb.2.2.1]; rfl
  · rw [hrun]
    refine ⟨⟨rfl, ?_⟩, by rw [Res.after_self hj]; exact hb⟩
    show _ = decode t ((globOf m).toMem.loadBytes t _)
    rw [loadBytes_toMem, hbytes]

/-! ## `store` -/

/-- A write puts the written bytes in the existing cells it covers. -/
theorem cellOf_writeBytes_in {m : Mem} {b : BlockId} {o : Nat} {bs : List Byte}
    {l : BlockId × Nat} (hin : cellsIn b o bs.length l) (hs : (cellOf m l).isSome) :
    cellOf (m.writeBytes b o bs) l = some bs[l.2 - o]? := by
  obtain ⟨k, hk, hlt⟩ := cellOf_isSome.mp hs
  rw [cellOf_writeBytes, hk]
  dsimp only
  rw [ite_eq_left hlt, ite_eq_left hin]

/-- **`store`**: the accessed cells in full (any values `f`) and the block's record (alive) at any
permission; after, the cells hold the stored value's bytes; `glob` is unchanged; no failure. -/
theorem store_localG (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true)
    (hv : t.admits v = true) (q : Perm) (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.store {} t (.val r) v a) (fun g => AccessOK g r t.storeSize a .write)
      (blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive)
      (fun _ => blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
        (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l hl)
  obtain ⟨k, -, -, hck⟩ := check_of_guard hG hi (by decide) (fun _ => rfl)
  have hrun : MemModel.run (μ := Mem) (Op.store {} t (.val r) v a) m =
      .ok ((), m.writeBytes r.blk r.off.toNat (encode t v)) := by
    show unitAns (m.store t (.val r) v a) = _
    simp [Mem.store, ht, hv, hck, bind, Except.bind, pure, Except.pure, unitAns]
  refine ⟨⟨fun _ h => h.elim, fun l hl => ⟨f l, hb.1 l hl.1⟩, fun k' hk' => ?_,
    fun _ h => h.elim⟩, ?_⟩
  · rw [hk'.1, hb.2.2.1]; rfl
  · rw [hrun]
    refine ⟨rfl, blockPt_after hb (fun l => cellOf_writeBytes_isSome _ _ _ _ l)
      (fun _ => rfl) (fun l hl => ?_) hi⟩
    exact cellOf_writeBytes_in (by rw [length_encode]; exact hl) (by rw [hc l hl]; rfl)

/-! ## `free` -/

/-- The global part after freeing block `b`: the alive set loses `b`. -/
def freedGlob (g : Glob) (b : BlockId) : Glob :=
  { g with blocks := g.blocks.modify b fun k => { k with live := .freed } }

theorem globOf_setLive_freed (m : Mem) (b : BlockId) :
    globOf (m.setLive b .freed) = freedGlob (globOf m) b := by
  simp only [globOf, freedGlob, Mem.setLive, Mem.modifyMeta, Glob.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split
  · cases m.blocks[i]? <;> rfl
  · rfl

/-- **`free`** of a heap block, given the guard (offset 0, a heap block of the family): the
record in full, not freed; after, the record says `freed` and the alive set has lost the block.
No cell is needed: the frame keeps whatever it owned of the block's bytes. -/
theorem free_localG (fam : Fam) (r : Ptr) (hr : r ≠ Ptr.null) (h0 : r.off = 0) (lv : Live)
    (hlv : lv ≠ .freed) :
    LocalG Mem (Op.free fam (.val r)) (fun g => ∃ k, g.blocks[r.blk]? = some k ∧ k.kind = .heap fam)
      (recPt r.blk Perm.full lv) (fun _ => recPt r.blk Perm.full .freed)
      (fun _ g g' => g' = freedGlob g r.blk) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some lv := Res.info_of_join hj hb.1
  obtain ⟨kg, hkg, hkind⟩ := hG
  simp only [MemModel.glob, globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hkg
  have hk' : m.meta? r.blk = some k := hk
  have hl : k.live = lv := by simp [infoOf, hk'] at hi; exact hi
  have hkind' : k.kind = .heap fam := hkind
  have hfree : m.free fam (.val r) = .ok (m.setLive r.blk .freed) := by
    simp [Mem.free, hr, hk', h0, hl, hlv, hkind']
  have hrun : MemModel.run (μ := Mem) (Op.free fam (.val r)) m =
      .ok ((), m.setLive r.blk .freed) := by
    show unitAns (m.free fam (.val r)) = _
    rw [hfree]; rfl
  have hfp : MemModel.fp (μ := Mem) (Op.free fam (.val r)) m = _ := fp_free_val hr
  refine ⟨?_, ?_⟩
  · rw [hfp]
    refine ⟨fun _ h => h.elim, fun _ h => h.elim, fun k' hk'' => ?_, fun k' hk'' => ?_⟩
    · rw [hk''.1, hb.1]; rfl
    · rw [hk''.1, hb.1]; exact ⟨lv, rfl⟩
  · rw [hrun]
    refine ⟨globOf_setLive_freed m r.blk, ?_, fun k' hk'' => ?_, fun l => ?_⟩
    · rw [Res.after_rec_some (μ := Mem) hb.1]
      simp [infoOf, Mem.setLive, hk']
    · exact Res.after_rec_none (μ := Mem) (hb.2.1 k' hk'')
        (isSome_imp (infoOf_setLive_isSome m r.blk .freed k'))
    · exact Res.after_cell_none (μ := Mem) (hb.2.2 l) (isSome_imp (by rw [cell?_eq, cell?_eq, cellOf_setLive]))

/-! ## `alloca` -/

/-- **A new block**: its record (`lv`) and its `n` cells (never written), all in full, nothing
else. -/
def newBlockPt (blk n : Nat) (lv : Live) : LProp := fun r =>
  r.recs blk = some (Perm.full, lv) ∧ (∀ k, k ≠ blk → r.recs k = none) ∧
    ∀ l, r.cells l = if l.1 = blk ∧ l.2 < n then some (Perm.full, none) else none

theorem cellOf_push_other {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    (hc : m'.contents = m.contents) {l : BlockId × Nat} (hl : l.1 ≠ m.blocks.size) :
    cellOf m' l = cellOf m l := by
  unfold cellOf
  rw [meta?_of_push hb, ite_eq_right hl, hc]

/-- **The global part after `alloca`** (`Mem.alloca`): the new block's record pushed (its
lifecycle reduced by `normLive`), the innermost frame `fr` registering it; `used` and `peak`
unchanged. -/
def allocaGlob (g : Glob) (size align x : Nat) (lv : Live) (fr : Frame) (frs : List Frame) : Glob :=
  { g with blocks := g.blocks.push (normLive (newMeta size align x .stack lv)),
           frames := { fr with blks := g.blocks.size :: fr.blks } :: frs }

/-- **`alloca`'s move of the global part**: the new pointer is the old block count at offset 0, not
null, and the global part becomes `allocaGlob` for some address `x` and the innermost frame. -/
def AllocaG (size align : Nat) (lv : Live) (p : Ptr) (g g' : Glob) : Prop :=
  p = ⟨g.blocks.size, 0, []⟩ ∧ p.blk ≠ 0 ∧
    ∃ x fr frs, g.frames = fr :: frs ∧ g' = allocaGlob g size align x lv fr frs

/-- **`alloca` from nothing**, in a function (a frame exists) and below `2^63` bytes: an `oom` (no
admissible address) or a new block, owned in full, and the global part moved exactly as
`Mem.alloca` moves it (`AllocaG`; within the rely by `AllocaG.grel`). -/
theorem alloca_localG (size align c : Nat) (d : Bool) (hs : size < Mem.maxAlloc) :
    LocalG Mem (Op.alloca size align d c) (fun g => g.frames ≠ []) MProp.emp
      (fun p => newBlockPt p.blk size (if d then .dead else .alive))
      (AllocaG size align (if d then .dead else .alive)) (fun e => e = .oom) := by
  apply LocalG.of_spec
  intro m b cf hwf hG hj hb
  subst hb
  have hcov : Covers (Res.emp : LRes) (MemModel.fp (μ := Mem) (Op.alloca size align d c) m) :=
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  refine ⟨hcov, ?_⟩
  have hG' : m.frames ≠ [] := hG
  have hres : m.alloca size align d c = .error .oom ∨ ∃ x fr frs, m.frames = fr :: frs ∧
      m.alloca size align d c = .ok (⟨m.blocks.size, 0, []⟩,
        { m with blocks := m.blocks.push (newMeta size align x .stack (if d then .dead else .alive)),
                 frames := { fr with blks := m.blocks.size :: fr.blks } :: frs,
                 mark := m.hwm }) := by
    cases hf : m.frames with
    | nil => exact absurd hf hG'
    | cons fr frs =>
      have hns : ¬ Mem.maxAlloc ≤ size := by omega
      rcases alloc_congr (m₁ := m) (m₂ := m) rfl (size := size) (align := align) (c := c)
        (kind := .stack) (live := if d then .dead else .alive) with ⟨h₁, -⟩ | ⟨x, h₁, -⟩
      · left
        unfold Mem.alloca
        rw [hf]
        dsimp only
        rw [ite_eq_right hns, h₁]
        try rfl
      · right
        refine ⟨x, fr, frs, rfl, ?_⟩
        unfold Mem.alloca
        rw [hf]
        dsimp only
        rw [ite_eq_right hns, h₁]
        try rfl
  rw [show MemModel.run (μ := Mem) (Op.alloca size align d c) m = m.alloca size align d c from rfl]
  rcases hres with h | ⟨x, fr, frs, hf, h⟩
  · rw [h]; try rfl
  · rw [h]
    generalize (if d then Live.dead else Live.alive) = lv
    have hb' : ({ m with blocks := m.blocks.push (newMeta size align x .stack lv),
                         frames := { fr with blks := m.blocks.size :: fr.blks } :: frs,
                         mark := m.hwm } :
        Mem).blocks = m.blocks.push (newMeta size align x .stack lv) := rfl
    have hG' : AllocaG size align lv ⟨m.blocks.size, 0, []⟩ (globOf m)
        (globOf { m with blocks := m.blocks.push (newMeta size align x .stack lv),
                         frames := { fr with blks := m.blocks.size :: fr.blks } :: frs,
                         mark := m.hwm }) :=
      ⟨by simp [globOf], Nat.pos_iff_ne_zero.mp hwf.nonnull, x, fr, frs, hf, by
        simp [globOf, allocaGlob, Array.map_push]⟩
    refine ⟨hG', ?_, fun k hk => ?_, fun l => ?_⟩
    · rw [Res.after_rec_none_none (μ := Mem) rfl (by simp [infoOf, meta?_size_none])]
      simp [infoOf, meta?_of_push hb']
    · have hnone : (Res.emp : LRes).recs k = none := rfl
      cases ho : infoOf m k with
      | some y => exact Res.after_rec_none_some (μ := Mem) hnone ho
      | none =>
        rw [Res.after_rec_none_none (μ := Mem) hnone ho]
        simp only [info?_eq, infoOf, meta?_of_push hb', ite_eq_right hk] at ho ⊢
        rw [ho]; rfl
    · have hnone : (Res.emp : LRes).cells l = none := rfl
      by_cases hl : l.1 = m.blocks.size
      · have ho : cellOf m l = none := by
          unfold cellOf; rw [hl, meta?_size_none]
        rw [Res.after_cell_none_none (μ := Mem) hnone ho, cell?_eq, cellOf_push_new hwf.toHWf hb' rfl hl]
        by_cases hlt : l.2 < size
        · simp [hl, hlt]
        · simp [hl, hlt]
      · rw [ite_eq_right (fun h => hl h.1)]
        cases ho : cellOf m l with
        | some y => exact Res.after_cell_none_some (μ := Mem) hnone ho
        | none =>
          rw [Res.after_cell_none_none (μ := Mem) hnone ho, cell?_eq, cellOf_push_other hb' rfl hl,
            ho]; rfl

/-! ## After an `alloca`: the facts the next operations' guards are chained with -/

/-- `alloca`'s move is within the rely. -/
theorem AllocaG.grel {size align : Nat} {lv : Live} {p : Ptr} {g g' : Glob}
    (h : AllocaG size align lv p g g') : MemInst.GRel g g' := by
  obtain ⟨-, -, x, fr, frs, hf, rfl⟩ := h
  refine ⟨by simp [allocaGlob], fun b k hk => ⟨k, ?_, rfl, id⟩, Nat.le_refl _, fun b hb ho => ?_⟩
  · have hlt : b < g.blocks.size := by
      rcases Nat.lt_or_ge b g.blocks.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hk
    simp [allocaGlob, Array.getElem?_push, Nat.ne_of_lt hlt, hk]
  · simp only [Glob.owned, allocaGlob, hf, List.flatMap_cons, List.mem_append, List.mem_cons,
      not_or] at ho ⊢
    exact ⟨⟨Nat.ne_of_lt hb, ho.1⟩, ho.2⟩

/-- After an `alloca`, a frame still exists: a second `alloca`'s guard holds. -/
theorem AllocaG.frames_ne_nil {size align : Nat} {lv : Live} {p : Ptr} {g g' : Glob}
    (h : AllocaG size align lv p g g') : g'.frames ≠ [] := by
  obtain ⟨-, -, x, fr, frs, -, rfl⟩ := h
  simp [allocaGlob]

/-- **The new block passes the access guard**: an access of `n ≤ size` bytes at its start, for an
alignment `a` that divides the block's (`0 < align`). -/
theorem AllocaG.accessOK_new {size align : Nat} {lv : Live} {p : Ptr} {g g' : Glob}
    (h : AllocaG size align lv p g g') {n a : Nat} (acc : Mem.Access) (hn : n ≤ size)
    (ha : 0 < align) (haa : align % a = 0) : AccessOK g' p n a acc := by
  obtain ⟨rfl, h0, x, fr, frs, -, rfl⟩ := h
  refine ⟨h0, normLive (newMeta size align x .stack lv), by simp [allocaGlob], rfl,
    fun _ => rfl, ?_, ⟨ha, .inl haa⟩, by simp⟩
  simpa [normLive] using hn

/-- **An existing block keeps its access guard** across an `alloca`. -/
theorem AllocaG.accessOK_old {size align : Nat} {lv : Live} {p r : Ptr} {g g' : Glob}
    (h : AllocaG size align lv p g g') {n a : Nat} {acc : Mem.Access}
    (hr : AccessOK g r n a acc) : AccessOK g' r n a acc := by
  obtain ⟨-, -, x, fr, frs, -, rfl⟩ := h
  obtain ⟨h0, k, hk, rest⟩ := hr
  refine ⟨h0, k, ?_, rest⟩
  have hlt : r.blk < g.blocks.size := by
    rcases Nat.lt_or_ge r.blk g.blocks.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hk
  simp [allocaGlob, Array.getElem?_push, Nat.ne_of_lt hlt, hk]

/-- A new block as a `blockPt` of all its cells (never written) and its record: the owned part a
`store` that covers the block starts from. -/
theorem newBlockPt.toBlockPt {blk n : Nat} {lv : Live} {r : LRes} (h : newBlockPt blk n lv r) :
    blockPt (cellsIn blk 0 n) Perm.full (fun _ => none) blk Perm.full lv r := by
  obtain ⟨hr, hro, hc⟩ := h
  refine ⟨fun l hl => ?_, fun l hl => ?_, hr, hro⟩
  · rw [hc l, ite_eq_left ⟨hl.1, by simpa using hl.2.2⟩]
  · rw [hc l, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hl ⟨h1, Nat.zero_le _, by simpa using h2⟩

/-! ## A store, then a load: the facts the two `LocalG`s are chained with -/

/-- The access guard of a write implies the read's. -/
theorem AccessOK.toRead {g : Glob} {q : Ptr} {n a : Nat} (h : AccessOK g q n a .write) :
    AccessOK g q n a .read := by
  obtain ⟨h0, k, hk, hh, -, hs, hal, ho⟩ := h
  exact ⟨h0, k, hk, hh, (fun h => by cases h), hs, hal, ho⟩

/-- The bytes a load of `t` reads from the cells a store of `v : t` wrote, alive: `encode t v`. -/
theorem readOwned_encode (t : Ty) (r : Ptr) (v : Val) :
    readOwned r t.storeSize (fun l => (encode t v)[l.2 - r.off.toNat]?) .alive = encode t v := by
  unfold readOwned
  rw [ite_eq_right (show ¬ (Live.alive = Live.dead) by decide)]
  apply List.ext_getElem
  · simp [length_encode]
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

/-- A load of the bytes a store of `v` wrote, through the block's record `alive`, gives `v`
(`Mem.loadBytes_encode`, `decode_encode`). -/
theorem loadAns_encode (g : Glob) (t : Ty) (r : Ptr) (v : Val) (ht : t.storable = true)
    (hv : t.admits v = true)
    (hr : v.resFree = true := by first | rfl | simp [Val.resFree, Val.resFreeList, PPtr.resFree]) :
    loadAns g t r (fun l => (encode t v)[l.2 - r.off.toNat]?) .alive = v := by
  unfold loadAns
  rw [readOwned_encode, Mem.loadBytes_encode, decode_encode t v ht hv hr]

/-! ## When a load needs no refusal (`LoadOK`) -/

/-- **An integer load whose answer is defined needs no refusal** (`Fixed.loadRefusal_int_of_val`). -/
theorem LoadOK.of_int_val {g : Glob} {w : Nat} {q : Ptr} {f : BlockId × Nat → Option Byte}
    {lv : Live} {x : BitVec w} (h : loadAns g (.int w) q f lv = .int w (.val x)) :
    LoadOK g (.int w) q f lv := by
  unfold loadAns at h
  simp only [decode, Val.int.injEq, heq_eq_eq, true_and] at h
  exact Fixed.loadRefusal_int_of_val h

/-- **A pointer load whose answer is not poison needs no refusal** (`Fixed.loadRefusal_ptr`). -/
theorem LoadOK.of_ptr {g : Glob} {as : AddrSpace} {q : Ptr} {f : BlockId × Nat → Option Byte}
    {lv : Live} (h : loadAns g (.ptr as) q f lv ≠ .ptr .poison) :
    LoadOK g (.ptr as) q f lv := by
  unfold loadAns at h
  exact Fixed.loadRefusal_ptr fun he => h (by simp only [decode]; rw [← he]; rfl)

/-- **The cells a store of `v : t` wrote need no refusal** when its bytes need none
(`Fixed.loadRefusal` of `encode t v`: no unspecified byte in a byte-type leaf, and every pointer
leaf one pointer's fragments; `LoadOK.of_int_val` and `LoadOK.of_ptr` give it at a scalar). -/
theorem LoadOK.of_encode {g : Glob} {t : Ty} {r : Ptr} {v : Val}
    (h : Fixed.loadRefusal g.toMem.fixedOf t (encode t v) = none) :
    LoadOK g t r (fun l => (encode t v)[l.2 - r.off.toNat]?) .alive := by
  unfold LoadOK; rw [readOwned_encode]; exact h

/-- **Owned data bytes need no refusal**, at any type: every owned cell the load reads holds a
data byte or nothing (an absent byte reads as poison). -/
theorem LoadOK.of_bits {g : Glob} {t : Ty} {q : Ptr} {f : BlockId × Nat → Option Byte} {lv : Live}
    (h : ∀ i < t.storeSize, ∀ b, f (q.blk, q.off.toNat + i) = some b → ∃ v pm, b = .bits v pm) :
    LoadOK g t q f lv := by
  unfold LoadOK
  apply Fixed.loadRefusal_of_allBits
  intro b hb
  unfold readOwned at hb
  split at hb
  · exact ⟨0, 0xFF, (List.eq_of_mem_replicate hb)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    cases hf : f (q.blk, q.off.toNat + i) with
    | none => exact ⟨0, 0xFF, rfl⟩
    | some b => simpa [hf] using h i (List.mem_range.mp hi) b hf

end LLVM2Lean.IR.MemInst

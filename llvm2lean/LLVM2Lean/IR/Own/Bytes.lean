import LLVM2Lean.IR.Own.Arr
import LLVM2Lean.IR.Memory.Model.Sep

/-!
# Owned arrays: the bytes of a range of one block, and a load inside them

`ownArr q π bs` owns the cells `[q, q + |bs|)` of `q`'s block at permission `π`, holding the bytes
`bs`, and the block's record (`alive`) at the same permission (`blockPt`,
`IR/Memory/Model/Sep.lean`); `ownOut q n f` owns `n` cells in full whatever they hold (`f`), a
writer's destination before it writes.
A fraction is a reader's share: two readers, or a reader and its caller, each hold a part, and the
frame rule gives every part back. `ownInts w q π xs` is the array of `iw` integers `xs` stored at
their store size, one after the other (`encode`); `ownBytes` the case `w = 8`, a C string.

**A load over more cells than it reads** (`load_localG_sub`): `load_localG` with an owner of any
superset of the read cells in the same block. Through the lens (`ltripleL_load_ownArr`) the answer
is `loadAns` of the owned bytes, and the step keeps the whole state: a load reads the memory and
writes nothing (`triple_memRead_keep`), so any fact `Φ` on the state crosses it, as the guarded
route of `llvm_lvcgen` keeps the facts of the steps that read the state. Read on the memory itself,
a load inside owned cells of a well-formed memory answers the same `loadAns` (`load_of_cellsAt`,
and its forms at `q + d` and at `q`, `load_of_cells(_base)`): the step from a native contract back
to the memory as loads see it.

**The guard is a fact on the state**, not owned: a range `[q, q + n)` of a visible block, in
bounds, below `2⁶⁴` (`RangeOK`); it gives the access guard of every load inside it
(`RangeOK.accessOK`) and, being `AccessOK` of the whole range, crosses a call by the call rule
(`Module.call_rule_accessOK`).

The specification `llvm_lvcgen` takes for an integer element (`ltripleL_loadInt_ownInts`) returns
the element; for a byte string (`ltripleL_loadInt8_ownBytes`) it is keyed on the byte offset, the
shape of a `getelementptr i8` result (`Spec.gep_val64`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- The cell values of the bytes `bs` stored from `q`: the byte at offset `l.2 - q.off`. -/
def arrCells (q : Ptr) (bs : List Byte) : BlockId × Nat → Option Byte :=
  fun l => bs[l.2 - q.off.toNat]?

/-- **An owned array of bytes**: the cells `[q, q + |bs|)` of `q`'s block at permission `π`,
holding `bs`, and the block's record, alive, at permission `π`. -/
def ownArr (q : Ptr) (π : Perm) (bs : List Byte) : LProp :=
  blockPt (cellsIn q.blk q.off.toNat bs.length) π (arrCells q bs) q.blk π .alive

/-- **Cells owned whatever they hold**: the cells `[q, q + n)` of `q`'s block in full, with the
values `f` (a byte, or `none` where no byte was stored, as after `llvm.lifetime.start`), and the
block's record, alive, in full. `ownArr q Perm.full bs` is the case `f = arrCells q bs`; an
`initializes` out-parameter's destination (`IR/Own/Initializes.lean`) and a writer's slots
(`ownSlots`, `IR/Own/WriterPair.lean`) are owned so. -/
def ownOut (q : Ptr) (n : Nat) (f : BlockId × Nat → Option Byte) : LProp :=
  blockPt (cellsIn q.blk q.off.toNat n) Perm.full f q.blk Perm.full .alive

/-- The bytes of the `iw` integers `xs`, each at its store size. -/
def intBytes (w : Nat) (xs : List (BitVec w)) : List Byte :=
  (xs.map fun x => encode (.int w) (.int w (.val x))).flatten

/-- **An owned array of `iw` integers**, one every `(Ty.int w).storeSize` bytes from `q`. -/
abbrev ownInts (w : Nat) (q : Ptr) (π : Perm) (xs : List (BitVec w)) : LProp :=
  ownArr q π (intBytes w xs)

/-- **An owned byte string** (`i8` elements). -/
abbrev ownBytes (q : Ptr) (π : Perm) (xs : List (BitVec 8)) : LProp := ownInts 8 q π xs

/-- **The range `[q, q + n)` is readable**: the access guard of the whole range at alignment 1
(`AccessOK`: a visible block, not the null block, in bounds), with no offset past `2⁶⁴`. A fact
on the global part, kept by a whole call (`Module.call_rule_accessOK`). -/
def RangeOK (g : Glob) (q : Ptr) (n : Nat) : Prop :=
  AccessOK g q n 1 .read ∧ q.off.toNat + n < 2 ^ 64

omit [Who] in
/-- The range through another pointer to the same place, whatever its roots: alignment 1
(`AccessOK.retag_one`). -/
theorem RangeOK.retag {g : Glob} {q q' : Ptr} {n : Nat} (h : RangeOK g q n) (hb : q'.blk = q.blk)
    (ho : q'.off = q.off) : RangeOK g q' n :=
  ⟨h.1.retag_one hb ho, by rw [ho]; exact h.2⟩

end

section
variable {w : Who}

theorem length_intBytes (w : Nat) (xs : List (BitVec w)) :
    (intBytes w xs).length = xs.length * (Ty.int w).storeSize := by
  unfold intBytes
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_encode,
      List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- The `i`-th block of a flattened list of blocks of length `k`. -/
theorem take_drop_flatten {α : Type} (k : Nat) :
    ∀ (L : List (List α)) (_ : ∀ l ∈ L, l.length = k) (i : Nat) (_ : i < L.length),
      ((L.flatten).drop (i * k)).take k = L[i]
  | [], _, i, hi => absurd hi (by simp)
  | l :: L, hk, i, hi => by
    have hl : l.length = k := hk l (by simp)
    cases i with
    | zero => simp [← hl]
    | succ i =>
      have := take_drop_flatten k L (fun l' h => hk l' (List.mem_cons_of_mem _ h)) i
        (by simp at hi; omega)
      rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hl]
      simpa using this

/-- The bytes of element `i` of an integer array are its encoding. -/
theorem take_drop_intBytes {w : Nat} (xs : List (BitVec w)) {i : Nat} (hi : i < xs.length) :
    ((intBytes w xs).drop (i * (Ty.int w).storeSize)).take (Ty.int w).storeSize =
      encode (.int w) (.int w (.val xs[i])) := by
  unfold intBytes
  rw [take_drop_flatten _ _ (fun l hl => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl; exact length_encode _ _) i (by simpa using hi)]
  simp

/-- **Owning what the memory holds**: the cells `S`, each at the value `m` holds, and the record of
`blk` at its lifecycle, all in full, are a part of the view of `m`: the rest of the view is the
context. -/
theorem own_blockPt_view {m : Mem} {S : BlockId × Nat → Prop} [DecidablePred S]
    {f : BlockId × Nat → Option Byte} {blk : BlockId} {lv : Live}
    (hS : ∀ l, S l → cellOf m l = some (f l)) (hi : infoOf m blk = some lv) :
    own (blockPt S Perm.full f blk Perm.full lv) m := by
  refine ⟨⟨fun l => if S l then some (Perm.full, f l) else none,
      fun k => if k = blk then some (Perm.full, lv) else none⟩,
    ⟨fun l => if S l then none else (FVM.Memory.view m).cells l,
      fun k => if k = blk then none else (FVM.Memory.view m).recs k⟩,
    ⟨fun l => ?_, fun k => ?_⟩,
    fun l hl => by simp [hl], fun l hl => by simp [hl], by simp, fun k hk => by simp [hk]⟩
  · by_cases hl : S l
    · simp only [hl, ↓reduceIte]
      refine EJoin.none_left.2 ?_
      show (cell? m l).map _ = _
      rw [cell?_eq, hS l hl]; rfl
    · simp only [hl, ↓reduceIte]; exact EJoin.none_right.2 rfl
  · by_cases hk : k = blk
    · subst hk
      simp only [↓reduceIte]
      refine EJoin.none_left.2 ?_
      show (info? m k).map _ = _
      rw [info?_eq, hi]; rfl
    · simp only [hk, ↓reduceIte]; exact EJoin.none_right.2 rfl

/-- **The bytes written inside a live block are an owned array**: after `bs` is written at `q`,
inside `q`'s live block, the array `ownArr q Perm.full bs` is a part of the view. -/
theorem own_ownArr_writeBytes {m : Mem} {q : Ptr} {bs : List Byte} {k : BlockMeta}
    (hk : m.meta? q.blk = some k) (hlv : k.live = .alive)
    (hb : q.off.toNat + bs.length ≤ k.size) :
    own (ownArr q Perm.full bs) (m.writeBytes q.blk q.off.toNat bs) := by
  refine own_blockPt_view (fun l hl => ?_) ?_
  · have hc : cellsIn q.blk q.off.toNat bs.length l := hl
    obtain ⟨h1, -, h3⟩ := hl
    rw [cellOf_writeBytes]
    simp only [h1, hk, show l.2 < k.size by omega, ↓reduceIte]
    rw [ite_eq_left hc]
    rfl
  · simp [infoOf, Mem.meta?_writeBytes, hk, hlv]

/-- The guard of a load of `sz` bytes at alignment `a`, `d` bytes into a readable range. -/
theorem RangeOK.accessOK {g : Glob} {q : Ptr} {n d sz a : Nat} (h : RangeOK g q n)
    (hd : d + sz ≤ n) (hal : ∀ k, g.blocks[q.blk]? = some k → k.align % a = 0)
    (hoff : (q.off.toNat + d) % a = 0) : AccessOK g (q.add d) sz a .read := by
  obtain ⟨⟨h0, k, hk, hh, -, hs, ⟨hka, -⟩, -⟩, hnw⟩ := h
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  refine ⟨h0, k, hk, hh, ?_, ?_, ⟨hka, .inl (hal k hk)⟩, ?_⟩
  · intro hw; simp at hw
  · rw [ho]; omega
  · rw [ho]; exact .inl hoff

/-- The guard of a one-byte load inside a readable range. -/
theorem RangeOK.accessOK_byte {g : Glob} {q : Ptr} {n i : Nat} (h : RangeOK g q n) (hi : i < n) :
    AccessOK g (q.add i) 1 1 .read :=
  h.accessOK (d := i) (sz := 1) hi (fun _ _ => Nat.mod_one _) (Nat.mod_one _)

/-- The bytes a load of `n` bytes at `r` reads from cells holding `f`, in a block of liveness `lv`:
the owned values (`readOwned`). -/
theorem bytesOf_eq_readOwned {m : Mem} {r : Ptr} {n : Nat} {k : BlockMeta}
    {f : BlockId × Nat → Option Byte} {lv : Live} (hkl : k.live = lv)
    (hc : ∀ l, cellsIn r.blk r.off.toNat n l → cellOf m l = some (f l)) :
    m.bytesOf k r n = readOwned r n f lv := by
  simp only [Mem.bytesOf, readOwned, hkl]
  split
  · rfl
  · simp only [Mem.readBytes]
    apply List.map_congr_left
    intro i hi'
    have hin : cellsIn r.blk r.off.toNat n (r.blk, r.off.toNat + i) :=
      ⟨rfl, Nat.le_add_right _ _, by
        show r.off.toNat + i < r.off.toNat + n; have := List.mem_range.mp hi'; omega⟩
    simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, contents_of_cellOf (hc _ hin)]

/-- **`load` over an owner of more cells**: `load_localG` with the cells `S` of `r`'s block at any
permission `p` (values `f`), `S` containing the cells read, and the block's record at any
permission `q`, alive (`check_of_guard`); the guard asks the bytes to need no refusal (`LoadOK`). -/
theorem load_localG_sub (t : Ty) (r : Ptr) (a : Nat) (ht : t.storable = true)
    (S : BlockId × Nat → Prop) (hS : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → S l)
    (p q : Perm) (f : BlockId × Nat → Option Byte) (lv : Live) (hlv : lv = .alive) :
    LocalG Mem (Op.load {} t (.val r) a)
      (fun g => AccessOK g r t.storeSize a .read ∧ LoadOK g t r f lv)
      (blockPt S p f r.blk q lv) (fun _ => blockPt S p f r.blk q lv)
      (fun v g g' => g' = g ∧ v = loadAns g t r f lv) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  have hi : infoOf m r.blk = some lv := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l (hS l hl))
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard hG.1 hi hlv (fun h => nomatch h)
  have hbytes : m.bytesOf k r t.storeSize = readOwned r t.storeSize f lv :=
    bytesOf_eq_readOwned hkl hc
  have hR : Fixed.loadRefusal m.fixedOf t (m.bytesOf k r t.storeSize) = none := by
    rw [hbytes, ← fixedOf_toMem]; exact hG.2
  have hrun : MemModel.run (μ := Mem) (Op.load {} t (.val r) a) m =
      .ok (decode t (m.loadBytes t (m.bytesOf k r t.storeSize)), m) := by
    show withMem m (m.loadViaU {} t (.val r) a) = _
    rw [Mem.loadViaU_generic, Mem.loadU_eq_load ht hck hR, Mem.load_eq ht hck]; rfl
  refine ⟨⟨fun l hl => ?_, fun _ h => h.elim, fun k' hk' => ?_, fun _ h => h.elim⟩, ?_⟩
  · rw [hb.1 l (hS l hl.1)]; rfl
  · rw [hk'.1, hb.2.2.1]; rfl
  · rw [hrun]
    refine ⟨⟨rfl, ?_⟩, by rw [Res.after_self hj]; exact hb⟩
    show _ = decode t ((globOf m).toMem.loadBytes t _)
    rw [loadBytes_toMem, hbytes]

/-- **A memory read keeps the state**: any fact on it crosses (`run_memRead`). -/
theorem triple_memRead_keep {α : Type} (f : Mem → Except Outcome α) (Φ : St → Prop)
    (D : DivPost Event) :
    Triple (memRead f : M α) (fun _ s _ => Φ s) (fun _ _ s _ => Φ s) (fun _ _ _ => True, D) :=
  ⟨fun o s hi hp => by
    rw [wp_eq, run_memRead]
    cases f s.mem <;> simp [hp]⟩

/-- **A load inside owned cells of a block, through the lens.** From a fact `Φ` on the state that
gives the access guard, the cells `[q, q + n)` of `q`'s block at permission `π` with the values `f`
and the block's record (`blockPt`; an owned array, `ownArr`, or a destination, `ownOut`) and any
framed resource `F`, and the bytes needing no refusal (`LoadOK`), a load of `t` at `q + d` inside
them answers `loadAns` of the owned values;
the cells, `F` and `Φ` are kept; no error. -/
theorem ltripleL_load_cells {q : Ptr} {n : Nat} {π : Perm} {f : BlockId × Nat → Option Byte}
    {t : Ty} {d a : Nat} (ht : t.storable = true) (hd : d + t.storeSize ≤ n)
    (hnw : q.off.toNat + n < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) t.storeSize a .read) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hR : ∀ s, Φ s → LoadOK (globOf s.mem) t (q.add d) f .alive) :
    LTriple stL (memRead (·.loadU t (.val (q.add d)) a) : M Val)
      (fun _ s _ r => Φ s ∧ (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive ∗ F) r)
      (fun v _ s _ r => (v = loadAns (globOf s.mem) t (q.add d) f .alive ∧ Φ s) ∧
        (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive ∗ F) r) QE D := by
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  have hL := LTriple.memOpF (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (load_localG_sub t (q.add d) a ht (cellsIn q.blk q.off.toNat n)
      (fun l ⟨h1, h2, h3⟩ =>
        ⟨by simpa using h1, by rw [ho] at h2; omega, by rw [ho] at h3; omega⟩)
      π π f .alive (by decide))
    (φ := fun g => AccessOK g (q.add d) t.storeSize a .read ∧ LoadOK g t (q.add d) f .alive)
    (ψ := fun v g => v = loadAns g t (q.add d) f .alive)
    (F := fun _ _ _ => True) (fun _ _ _ _ h => h) (fun _ h => h)
    (fun v g g' _ hg' => by rw [hg'.1]; exact hg'.2) (fun _ h => h.elim)
  rw [memRead_load_generic]
  refine ((hL.frame F).andTriple (Φ := fun _ s _ => Φ s) (Ψ := fun _ _ s _ => Φ s)
    (D' := D) ?_).conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · rw [← memRead_load_generic]; exact triple_memRead_keep _ Φ D
  · rintro o s hi r ⟨hΦ, hr⟩
    refine ⟨?_, hΦ⟩
    rw [sep_comm] at hr
    exact SepTactic.sep_pure.mpr ⟨⟨⟨hG s hΦ, hR s hΦ⟩, trivial⟩, hr⟩
  · rintro v o s hi r ⟨hr, hΦ⟩
    obtain ⟨⟨hv, -⟩, hr⟩ := SepTactic.sep_pure.mp hr
    exact ⟨⟨hv, hΦ⟩, by rw [sep_comm]; exact hr⟩
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- **A load inside an owned array, through the lens** (`ltripleL_load_cells` at the array's
bytes). From a fact `Φ` on the state that gives the access guard, the array `ownArr q π bs` and
any framed resource `F`, with the bytes needing no refusal (`LoadOK`), a load of `t` at `q + d`
inside the array answers `loadAns` of the owned bytes; the array, `F` and `Φ` are kept; no
error. -/
theorem ltripleL_load_ownArr {q : Ptr} {π : Perm} {bs : List Byte} {t : Ty} {d a : Nat}
    (ht : t.storable = true) (hd : d + t.storeSize ≤ bs.length)
    (hnw : q.off.toNat + bs.length < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) t.storeSize a .read) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hR : ∀ s, Φ s → LoadOK (globOf s.mem) t (q.add d) (arrCells q bs) .alive) :
    LTriple stL (memRead (·.loadU t (.val (q.add d)) a) : M Val)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => (v = loadAns (globOf s.mem) t (q.add d) (arrCells q bs) .alive ∧ Φ s) ∧
        (ownArr q π bs ∗ F) r) QE D :=
  ltripleL_load_cells (π := π) (f := arrCells q bs) ht hd hnw Φ hG F QE D hR

/-- **A load inside owned cells of a block** of a well-formed memory, with its read guard: a load
of `t` at `r`, whose bytes lie in the cells `[q, q + n)` of `q`'s block owned at `π` with the
values `f`, answers the owned values as the load reads them (`loadAns`); a defined integer or a
pointer answer is also `Mem.loadU`'s (`Mem.loadU_of_load_int`, `Mem.loadU_of_load_ptr`). -/
theorem load_of_cellsAt {m : Mem} {q r : Ptr} {n : Nat} {π : Perm}
    {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat} (ht : t.storable = true) (_hwf : m.Wf)
    (ho : own (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive) m) (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧ r.off.toNat + t.storeSize ≤ q.off.toNat + n)
    (hG : AccessOK (globOf m) r t.storeSize a .read) :
    m.load t (.val r) a = .ok (loadAns (globOf m) t r f .alive) := by
  rw [← hr] at ho
  obtain ⟨b, c, hj, hb⟩ := ho
  have hS : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellsIn r.blk q.off.toNat n l :=
    fun l ⟨h1, h2, h3⟩ => ⟨h1, by omega, by omega⟩
  have hi : infoOf m r.blk = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l (hS l hl))
  obtain ⟨k, -, hkl, hck⟩ := check_of_guard hG hi (by decide) (fun h => nomatch h)
  rw [Mem.load_eq ht hck]
  unfold loadAns
  rw [loadBytes_toMem, bytesOf_eq_readOwned hkl hc]

/-- **A load at `q + d` inside owned cells** (`load_of_cellsAt`). -/
theorem load_of_cells {m : Mem} {q : Ptr} {n : Nat} {π : Perm} {f : BlockId × Nat → Option Byte}
    {t : Ty} {d a : Nat} (ht : t.storable = true) (hwf : m.Wf)
    (ho : own (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive) m)
    (hd : d + t.storeSize ≤ n) (hnw : q.off.toNat + n < 2 ^ 64)
    (hG : AccessOK (globOf m) (q.add d) t.storeSize a .read) :
    m.load t (.val (q.add d)) a = .ok (loadAns (globOf m) t (q.add d) f .alive) := by
  have ho' : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  exact load_of_cellsAt ht hwf ho (Ptr.add_blk q d) (by rw [ho']; omega) hG

/-- **A load at owned cells' own pointer** (`load_of_cellsAt` at `q`, without a bound on the
offset). -/
theorem load_of_cells_base {m : Mem} {q : Ptr} {n : Nat} {π : Perm}
    {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat} (ht : t.storable = true) (hwf : m.Wf)
    (ho : own (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive) m)
    (hd : t.storeSize ≤ n) (hG : AccessOK (globOf m) q t.storeSize a .read) :
    m.load t (.val q) a = .ok (loadAns (globOf m) t q f .alive) :=
  load_of_cellsAt ht hwf ho rfl ⟨Nat.le_refl _, by omega⟩ hG

/-- **A load's answer from cells that hold a store's bytes**: where the cells `f` a load of `t` at
`r` reads hold the encoding of `v`, the load gives `v` (`loadAns_encode`). -/
theorem loadAns_of_cells (g : Glob) {t : Ty} {r : Ptr} {f : BlockId × Nat → Option Byte} {v : Val}
    (ht : t.storable = true) (hv : t.admits v = true)
    (hf : ∀ i < t.storeSize, f (r.blk, r.off.toNat + i) = (encode t v)[i]?)
    (hr : v.resFree = true := by first | rfl | simp [Val.resFree, Val.resFreeList, PPtr.resFree]) :
    loadAns g t r f .alive = v := by
  rw [← loadAns_encode g t r v ht hv hr]
  unfold loadAns readOwned
  congr 2
  simp only [reduceCtorEq, ↓reduceIte]
  apply List.map_congr_left
  intro i hi
  rw [hf i (List.mem_range.mp hi), Nat.add_sub_cancel_left]

/-- **The answer of a load inside an owned array**: where the bytes read are the encoding of `v`,
the load gives `v` (`loadAns_of_cells` at the array's cells). -/
theorem loadAns_arr (g : Glob) {t : Ty} {q : Ptr} {bs : List Byte} {d : Nat} {v : Val}
    (ht : t.storable = true) (hv : t.admits v = true) (hd : d + t.storeSize ≤ bs.length)
    (hnw : q.off.toNat + bs.length < 2 ^ 64) (he : (bs.drop d).take t.storeSize = encode t v)
    (hr : v.resFree = true := by first | rfl | simp [Val.resFree, Val.resFreeList, PPtr.resFree]) :
    loadAns g t (q.add d) (arrCells q bs) .alive = v := by
  have ho : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  refine loadAns_of_cells g ht hv (fun i hi => ?_) hr
  simp only [arrCells, ho, ← he]
  rw [show q.off.toNat + d + i - q.off.toNat = d + i by omega, List.getElem?_take_of_lt hi,
    List.getElem?_drop]

/-- **A byte that is part of a pointer** (`Byte.frag`): the only bytes whose integer read reads an
address (`Fixed.leafAddrBarred`). -/
def fragByte : Byte → Bool
  | .frag .. => true
  | .bits .. | .unspec => false

/-- **A byte that is part of a pointer based on a parameter** (a `Root.arg` among its roots): the
only fragments a live `captures` can keep private (`Ptr.barredBy`), whatever the activations. -/
def argFragByte : Byte → Bool
  | .frag p _ _ => p.tags.any fun | .arg .. => true | _ => false
  | .bits .. | .unspec => false

/-- **A byte that is part of a pointer `bar` keeps private** (`Ptr.barredBy`): the fragments whose
integer read `Fixed.leafAddrBarred` refuses. -/
def barredByte (bar : List (Nat × Nat)) : Byte → Bool
  | .frag p _ _ => p.barredBy bar
  | .bits .. | .unspec => false

/-- **The bytes `bs` hold no fragment of a pointer based on a parameter** (`argFragByte`): an integer
load of them reads no address a live `captures` keeps private, whatever the activations
(`NoArgFrag.barred`). A shortcut stronger than the obligation an integer load carries
(`IntReadOK`, `IR/Spec/Inst.lean`), which refuses only the fragments of a pointer whose live
activation's `captures` keeps its address private (`Fixed.loadAddrBarred` over the step's
`StG.addrBarSet`): `NoArgFrag` refuses every fragment of a pointer based on a parameter, so a
contract can state it without naming the activations its callers run in. Data bytes hold none
(`NoArgFrag.of_noFrag`, `NoArgFrag.intBytes`). -/
def NoArgFrag (bs : List Byte) : Prop := ∀ b ∈ bs, argFragByte b = false

instance : DecidablePred NoArgFrag := fun bs =>
  inferInstanceAs (Decidable (∀ b ∈ bs, argFragByte b = false))

theorem barredByte_of_argFrag (bar : List (Nat × Nat)) {b : Byte} (h : argFragByte b = false) :
    barredByte bar b = false := by
  cases b with
  | frag p i as =>
    simp only [argFragByte, List.any_eq_false] at h
    simp only [barredByte, Ptr.barredBy, List.any_eq_false]
    intro x hx
    cases x with
    | arg a j k => exact absurd (h _ hx) (by simp)
    | _ => simp
  | bits => rfl
  | unspec => rfl

theorem argFragByte_of_frag {b : Byte} (h : fragByte b = false) : argFragByte b = false := by
  cases b with
  | frag => simp [fragByte] at h
  | bits => rfl
  | unspec => rfl

theorem NoArgFrag.of_noFrag {bs : List Byte} (h : ∀ b ∈ bs, fragByte b = false) : NoArgFrag bs :=
  fun b hb => argFragByte_of_frag (h b hb)

theorem NoArgFrag.barred {bs : List Byte} (h : NoArgFrag bs) (bar : List (Nat × Nat)) :
    ∀ b ∈ bs, barredByte bar b = false :=
  fun b hb => barredByte_of_argFrag bar (h b hb)

/-- **Bytes that hold no fragment of a pointer `bar` keeps private read no such address**, at any
type (`Fixed.loadAddrBarred`). -/
theorem loadAddrBarred_of_unbarred (bar : List (Nat × Nat)) (t : Ty) {bs : List Byte}
    (h : ∀ b ∈ bs, barredByte bar b = false) : Fixed.loadAddrBarred bar t bs = false := by
  have hleaf : ∀ (lt : Ty) (lb : List Byte), (∀ b ∈ lb, barredByte bar b = false) →
      Fixed.leafAddrBarred bar lt lb = false := by
    intro lt lb hlb
    unfold Fixed.leafAddrBarred
    split
    all_goals first
      | rfl
      | (rw [List.any_eq_false]; intro b hb
         cases b with
         | frag p i as => have := hlb _ hb; simp only [barredByte] at this; simp [this]
         | bits => simp
         | unspec => simp)
      | (rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]; intro b hb
         cases b with
         | frag p i as => have := hlb _ hb; simp only [barredByte] at this; simp [this]
         | bits => simp
         | unspec => simp)
  unfold Fixed.loadAddrBarred
  rw [List.any_eq_false.mpr fun ⟨o, lt⟩ _ => by
    dsimp only
    rw [hleaf lt _ fun b hb => h b (List.mem_of_mem_drop (List.mem_of_mem_take hb))]
    exact Bool.false_ne_true]
  exact Bool.and_false _

/-- The bytes `Bytes.ofRaw` makes are data bits. -/
theorem ofRaw_noFrag : ∀ (k v pm : Nat), ∀ b ∈ Bytes.ofRaw k v pm, fragByte b = false
  | 0, _, _, b, hb => by simp [Bytes.ofRaw] at hb
  | k + 1, v, pm, b, hb => by
    simp only [Bytes.ofRaw, List.mem_cons] at hb
    rcases hb with rfl | hb
    · rfl
    · exact ofRaw_noFrag k _ _ b hb

/-- The bytes of an integer array hold no pointer fragment. -/
theorem intBytes_noFrag (w : Nat) (xs : List (BitVec w)) :
    ∀ b ∈ intBytes w xs, fragByte b = false := by
  intro b hb
  simp only [intBytes, List.mem_flatten, List.mem_map] at hb
  obtain ⟨_, ⟨x, -, rfl⟩, hb⟩ := hb
  simp only [encode, ↓reduceIte, PVal.encode] at hb
  exact ofRaw_noFrag _ _ _ b hb

theorem NoArgFrag.intBytes (w : Nat) (xs : List (BitVec w)) : NoArgFrag (intBytes w xs) :=
  .of_noFrag (intBytes_noFrag w xs)

/-- The cells of an array of bytes `P` rejects are rejected by `P`. -/
theorem arrCells_all {P : Byte → Bool} {q : Ptr} {bs : List Byte} (h : ∀ b ∈ bs, P b = false) :
    ∀ l b, arrCells q bs l = some b → P b = false :=
  fun _ b hl => h b (List.mem_of_getElem? hl)

/-- The bytes a load reads from owned cells whose bytes `P` rejects, `P` rejecting poison (an
absent cell or a dead block reads poison), are rejected by `P`. -/
theorem readOwned_all {P : Byte → Bool} (hp : P Byte.poison = false) {r : Ptr} {n : Nat}
    {f : BlockId × Nat → Option Byte} {lv : Live}
    (hf : ∀ i < n, ∀ b, f (r.blk, r.off.toNat + i) = some b → P b = false) :
    ∀ b ∈ readOwned r n f lv, P b = false := by
  intro b hb
  unfold readOwned at hb
  split at hb
  · rw [(List.mem_replicate.mp hb).2]; exact hp
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    cases h : f (r.blk, r.off.toNat + i) with
    | none => exact hp
    | some b => exact hf i (List.mem_range.mp hi) _ h

/-- **A load from owned cells holding no fragment of a pointer a live `captures` keeps private
reads no such address** (`IntReadOK`): whatever block check passes, the bytes it reads are the
owned ones (`bytesOf_eq_readOwned`). The integer-load obligation an owner of the cells discharges:
with no fact on `captures` for data bytes (`fragByte`) or fragments of no parameter
(`NoArgFrag`). -/
theorem intReadOK_of_cellsAt {s : St} {q r : Ptr} {n : Nat} {π : Perm}
    {f : BlockId × Nat → Option Byte} {t : Ty} {a : Nat}
    (ho : own (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive) s.mem) (hr : r.blk = q.blk)
    (hin : q.off.toNat ≤ r.off.toNat ∧ r.off.toNat + t.storeSize ≤ q.off.toNat + n)
    (hf : ∀ i < t.storeSize, ∀ b, f (r.blk, r.off.toNat + i) = some b →
      barredByte s.addrBarSet b = false) :
    IntReadOK s t (.val r) a := by
  refine IntReadOK.of_unbarred fun r' k hd _ => ?_
  simp only [Mem.deref, Except.ok.injEq] at hd
  subst hd
  rw [← hr] at ho
  obtain ⟨b, c, hj, hb⟩ := ho
  have hc : ∀ l, cellsIn r.blk r.off.toNat t.storeSize l → cellOf s.mem l = some (f l) :=
    fun l ⟨h1, h2, h3⟩ => Res.cell_of_join hj (hb.1 l ⟨h1, by omega, by omega⟩)
  rw [bytesOf_eq_readOwned rfl hc]
  exact loadAddrBarred_of_unbarred _ _ (readOwned_all rfl hf)

/-- **`IntReadOK` at `q + d` inside owned cells** (`intReadOK_of_cellsAt`). -/
theorem intReadOK_of_cells {s : St} {q : Ptr} {n : Nat} {π : Perm}
    {f : BlockId × Nat → Option Byte} {t : Ty} {d a : Nat}
    (ho : own (blockPt (cellsIn q.blk q.off.toNat n) π f q.blk π .alive) s.mem)
    (hd : d + t.storeSize ≤ n) (hnw : q.off.toNat + n < 2 ^ 64)
    (hf : ∀ l b, f l = some b → barredByte s.addrBarSet b = false) :
    IntReadOK s t (.val (q.add d)) a := by
  have ho' : (q.add d).off.toNat = q.off.toNat + d := Ptr.add_off_toNat q (by omega)
  exact intReadOK_of_cellsAt ho (Ptr.add_blk q d) (by rw [ho']; omega) fun _ _ b hb => hf _ b hb

/-- **`IntReadOK` at `q + d` inside an owned array of bytes holding no fragment of a pointer based on
a parameter** (`intReadOK_of_cells`, `NoArgFrag`). -/
theorem intReadOK_of_ownArr {s : St} {q : Ptr} {π : Perm} {bs : List Byte} {t : Ty} {d a : Nat}
    (ho : own (ownArr q π bs) s.mem) (hd : d + t.storeSize ≤ bs.length)
    (hnw : q.off.toNat + bs.length < 2 ^ 64) (hb : NoArgFrag bs) :
    IntReadOK s t (.val (q.add d)) a :=
  intReadOK_of_cells ho hd hnw (arrCells_all (hb.barred _))

/-- **An integer load, from the load of the memory's `Mem.loadU`**: the step's integer load
(`loadInt`, which runs `Mem.loadUB` with the pairs a live `captures` keeps private) behaves as the
plain read wherever the precondition's state and owned part read no such address (`IntReadOK`,
`hB`, e.g. from owned cells: `intReadOK_of_cells`): the local specifications of
`memRead (·.loadU …)` (`ltripleL_load_cells`, …) then give `loadInt`'s. -/
theorem ltripleL_loadInt_own {w : Nat} {q : PPtr} {a : Nat} {P Q QE D}
    (hB : ∀ o s hi (R : LProp), own (R ∗ P o s hi) s.mem → IntReadOK s (.int w) q a)
    (h : LTriple stL (memRead (·.loadU (.int w) q a) : M Val) P Q QE D) :
    LTriple stL (loadInt w q a) P Q QE D := by
  intro R
  refine ⟨fun o s hi hp => ?_⟩
  have hw := (h R).le_wp o s hi hp
  unfold loadInt
  rw [M.wp_get_bind]
  rw [wp_eq, run_memRead] at hw ⊢
  rw [show s.mem.loadUB s.addrBarSet (.int w) q a = s.mem.loadU (.int w) q a from
    hB o s hi R hp.2]
  exact hw

/-- **`ltripleL_loadInt_own` from a fact on the state alone** (`IntReadOK.of_nil`, …). -/
theorem ltripleL_loadInt_of {w : Nat} {q : PPtr} {a : Nat} (Φ : St → Prop) {F : LProp} {Q QE D}
    (hB : ∀ s, Φ s → IntReadOK s (.int w) q a)
    (h : LTriple stL (memRead (·.loadU (.int w) q a) : M Val) (fun _ s _ r => Φ s ∧ F r) Q QE D) :
    LTriple stL (loadInt w q a) (fun _ s _ r => Φ s ∧ F r) Q QE D :=
  ltripleL_loadInt_own (fun _ s _ _ hown => own_elim hown fun _ ⟨_, _, _, _, hP⟩ => hB s hP.1) h

/-- **Owning `F ∗ G` beside a fact owns `F`.** -/
theorem own_ownArr_of_frame {R F G : LProp} {φ : Prop} {m : Mem}
    (h : own (R ∗ fun r => φ ∧ (F ∗ G) r) m) : own F m :=
  own_weaken (own_mono (fun _ (hr : φ ∧ (F ∗ G) _) => hr.2)
    (own_weaken (by rwa [MProp.sep_comm] at h)))

/-- **A load of element `i` of an owned array of `iw` integers** (`llvm_lvcgen`'s form): it answers
`xs[i]`; the array, the framed `F` and the fact `Φ` on the state, which gives the access guard,
are kept; no error. -/
theorem ltripleL_loadInt_ownInts {w : Nat} (hw : 0 < w) {q : Ptr} {π : Perm} {xs : List (BitVec w)}
    {i a : Nat} (hi : i < xs.length)
    (hnw : q.off.toNat + xs.length * (Ty.int w).storeSize < 2 ^ 64) (Φ : St → Prop)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add (i * (Ty.int w).storeSize))
      (Ty.int w).storeSize a .read) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (loadInt w (.val (q.add (i * (Ty.int w).storeSize))) a)
      (fun _ s _ r => Φ s ∧ (ownInts w q π xs ∗ F) r)
      (fun v _ s _ r => v = .int w (.val xs[i]) ∧ Φ s ∧ (ownInts w q π xs ∗ F) r) QE D := by
  have hl := length_intBytes w xs
  have hd : i * (Ty.int w).storeSize + (Ty.int w).storeSize ≤ (intBytes w xs).length := by
    rw [hl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hst : (Ty.int w).storable = true := by simp [Ty.storable, hw]
  have hans : ∀ g, loadAns g (.int w) (q.add (i * (Ty.int w).storeSize)) (arrCells q (intBytes w xs))
      .alive = .int w (.val xs[i]) := fun g =>
    loadAns_arr g hst (by simp [Ty.admits]) hd (by rw [hl]; exact hnw) (take_drop_intBytes xs hi)
  refine ltripleL_loadInt_own (fun _ _ _ _ hown => intReadOK_of_ownArr (own_ownArr_of_frame hown) hd
    (by rw [hl]; exact hnw) (NoArgFrag.intBytes w xs)) ?_
  refine (ltripleL_load_ownArr (π := π) (t := .int w) hst hd (by rw [hl]; exact hnw)
    Φ hG F QE D (fun s _ => LoadOK.of_int_val (hans _))).conseq (fun _ _ _ _ h => h)
    (fun v _ s _ _ ⟨⟨hv, hΦ⟩, hr⟩ => ⟨?_, hΦ, hr⟩)
    (fun _ _ _ _ h => h)
  rw [hv]
  exact hans _

/-- **A load of byte `i` of an owned byte string** (`llvm_lvcgen`'s form, keyed on the byte
offset, a `getelementptr i8` result): from a fact `Φ` on the state that makes the string's range
readable (`RangeOK`), the load answers the byte; the string, `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadInt8_ownBytes {q : Ptr} {π : Perm} {bs : List (BitVec 8)} (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → RangeOK (globOf s.mem) q bs.length) (i : Nat) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hi : i < bs.length) :
    LTriple stL (loadInt 8 (.val (q.add i)) 1)
      (fun _ s _ r => Φ s ∧ (ownBytes q π bs ∗ F) r)
      (fun v _ s _ r => v = .int 8 (.val (bs.getD i 0#8)) ∧ Φ s ∧ (ownBytes q π bs ∗ F) r)
      QE D := by
  by_cases hnw : q.off.toNat + bs.length < 2 ^ 64
  · have h := ltripleL_loadInt_ownInts (w := 8) (π := π) (a := 1) (by decide) hi
      (by simpa using hnw) Φ
      (fun s hs => by simpa using (hΦ s hs).accessOK_byte hi) F QE D
    simp only [show (Ty.int 8).storeSize = 1 from rfl, Nat.mul_one] at h
    refine h.post fun v _ _ _ _ ⟨hv, hr⟩ => ⟨?_, hr⟩
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · exact LTriple.of_false fun _ s _ _ h => hnw (hΦ s h.1).2

end

end LLVM2Lean.IR.Own

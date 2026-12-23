import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Pop

/-!
# Block lemmas from native contracts

A block lemma is a whole-state triple of one block, `fnBody … (l, ρ)`, a program of
`BM Label Env M` whose jumps meet a cut map `I`, entered from any state its precondition describes
(not only from a call). Its native proof is a local triple of the block's run,
`(fnBody … (l, ρ)).run`, a program of `M`: the form `llvm_lvcgen` walks inside
`LTriple.runBM_total`. The original statement follows from it through the bridge of `M`
(`IR/Own/Bridge.lean`; `triple_of_out32_at` in `IR/Own/Initializes.lean`, `triple_of_upd32_at`
here) and the block's run (`triple_block_of_run`).

* **The block's run** (`triple_block_of_run`): a whole-state triple of the run whose
  postcondition is the return's at `.ok` and the jump's at `.error` (`pushExcept`) is the block
  triple.
* **The exit of a block entered from any state** (`ltripleL_popFrame_tail`): the `ret`'s frame
  pop of a frame owning no block leaves the activations below the top one (`rest`) and keeps the
  global part's blocks; the owned frame passes.
* **The exit of a block whose frame owns blocks** (`ltripleL_popFrame_cons`): the pop of a frame
  owning a block the body made (an `alloca`) and the blocks it owned before the entry, all freed;
  their records are owned in a memory that holds them (`own_recsPt`, `IR/Own/Pop.lean`, from
  `Mem.Wf`).
* **Inside a block of a function with an `initializes` out-parameter, entered from any state**
  (`OutInvB`, `OutInv` without the caller's state): the frame owning no block, the activations
  below the top one, the global part's blocks those of a snapshot `m₀`, and parameter `i`'s pointer
  an out-parameter whose marked bytes the stores add (`OutInvB.polW`: `OutInv`'s facts on the
  marks, `ArgMark.polW`, `ArgMarked.markWriteAt`). Its whole-state reading at the block's start
  memory is `triple_of_out32_at` (`IR/Own/Initializes.lean`).
* **Two out-parameters** (`OutInvB2`): `OutInvB` for one beside the other's marks (`ArgMarked`); a
  marked store through either adds its bytes and keeps the other's (`OutInvB2.polW`,
  `OutInvB2.polW'`, through `ArgMarked.markWriteVia_other`), and each return writes nothing when
  its marks cover its ranges.
* **Two `i32` stores filling eight bytes** (`storeCells_i32_pair`): the cells after the stores at
  `p` and `p + 4` hold the data bytes of `[x, y]`; one store filling four (`storeCells_i32_one`).
* **Inside a block of a function whose writes through a `writeonly` parameter are noted**
  (`NoteInvB`): the frame owning no block, the activations below the top one, the blocks of a
  snapshot, and the parameter noted (`ArgNoteR`); a write through it passes the policy to the noted
  state (`NoteInvB.polW`, through `polPass_noted` and the noted write's facts of
  `IR/Own/PolicyCall.lean`: `noteWriteAt_fields`, `ArgNoteR.noteWriteAt_tail`).
* **A block that updates elements of an `i32` array in place** (`triple_of_upd32_at`): the array's
  stored bytes, whatever they are, owned as the destination's cells; a store into element `j`
  replaces its bytes (`updI32`, `IR/Own/Store.lean`; `storeCells_updI32`,
  `IR/Own/Initializes.lean`) and its reading (`readsInts32_updI32`, `ReadsInts.set`'s), the
  other elements' bytes and readings kept: an element no store writes keeps the value the start
  memory gives it.
-/

open Std.WP Std.Do Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-! ## The block's run -/

/-- **A block triple from a whole-state triple of the block's run**: the run's postcondition is
the return's `Q` at `.ok` and the jumps' cut map `I` at `.error` (`ExceptT.wp_apply_eq`). -/
theorem triple_block_of_run {R : Type} {x : BM Label Env M R} {P : SemM.Assn St Event}
    {Q : R → SemM.Assn St Event} {I : Label × Env → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event} (h : Triple x.run P (pushExcept Q I) E) :
    Triple x P Q (I, E) :=
  ⟨by rw [ExceptT.wp_apply_eq]; exact h.le_wp⟩

/-! ## The exit of a block entered from any state -/

/-- The frame pop of a frame owning no block: the activations below the top one are left, the
global part's blocks kept. -/
theorem triple_popFrame_tail (m₀ : Mem) (rest : List Act) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit)
      (fun _ s _ => TopFrameEmpty s.mem ∧ s.acts.tail = rest ∧
        (globOf s.mem).blocks = (globOf m₀).blocks)
      (fun _ _ s _ => s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks)
      (fun _ _ _ => True, D) := by
  refine ⟨fun o s h ⟨ht, hr, hb⟩ => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty ht
  apply (Spec.popFrame (fun _ _ s _ => s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks)
    (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  obtain ⟨hb', -⟩ := popFrame_of_empty ht hm
  exact ⟨hr, by show (globOf m').blocks = _; rw [← hb]; simp only [globOf, hb']⟩

/-- **The `ret`'s frame pop of a block entered from any state, as a local triple**
(`llvm_lvcgen`'s form): from a fact `Φ` that gives the frame owning no block, the activations
below the top one `rest` and the blocks of a snapshot `m₀`, the activations are `rest` after it,
the blocks kept, and the owned frame `F` passes; never fails. -/
theorem ltripleL_popFrame_tail (m₀ : Mem) (rest : List Act) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → TopFrameEmpty s.mem ∧ s.acts.tail = rest ∧
      (globOf s.mem).blocks = (globOf m₀).blocks) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => (s.acts = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks) ∧ F r)
      QE D :=
  ((lspec_popFrame F QE D).andTriple (D' := D) (triple_popFrame_tail m₀ rest D)).conseq
    (fun _ s _ _ ⟨hΦ', hF⟩ => ⟨⟨(hΦ s hΦ').1, hF⟩, hΦ s hΦ'⟩)
    (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩) (fun _ _ _ _ h => h)

end

/-! ## The exit of a block whose frame owns blocks -/

section
variable {w : Who}

/-- **The `ret`'s pop of a frame that owns a block `b` beside the blocks `bs` it owned before**
(`lspec_popFrame_own` at `b :: bs`, `b` not among `bs`; `llvm_lvcgen`'s form for a body with one
`alloca`, entered with a frame that may own blocks): `b`'s record in full, alive, and the others'
at any lifecycle `lv`, then all `dead`. `Φ` names the innermost frame's blocks (`hG`); `Ψ` holds
after the pop (`hΨ`). The frame `F` passes; no failure. -/
theorem ltripleL_popFrame_cons (b : BlockId) (bs : List BlockId) (lv : BlockId → Live)
    (Φ Ψ : St → Prop)
    (hG : ∀ s, Φ s → (∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = b :: bs) ∧ b ∉ bs)
    (hΨ : ∀ s m', Φ s → m'.frames = s.mem.frames.tail → MemInst.GRel (globOf s.mem) (globOf m') →
      Ψ (popAct (stL.set m' s)))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ res => Φ s ∧ (recPt b Perm.full .alive ∗ (recsPt bs lv ∗ F)) res)
      (fun _ _ s _ res => Ψ s ∧ (recsPt (b :: bs) (fun _ => .dead) ∗ F) res) QE D := by
  refine (lspec_popFrame_own (b :: bs) (fun c => if c = b then .alive else lv c) Φ Ψ
    (fun s h => (hG s h).1) hΨ F QE D).pre fun _ s _ res ⟨hΦ, hr⟩ => ⟨hΦ, ?_⟩
  have hb := (hG s hΦ).2
  rw [recsPt_cons hb, ite_eq_left rfl,
    recsPt_congr (lv' := lv) fun c hc => ite_eq_right fun (e : c = b) => hb (e ▸ hc),
    MProp.sep_assoc]
  exact hr

end

/-! ## Inside a block of a function with an `initializes` out-parameter -/

section
variable [Who]

/-- **Inside a block of a function with an `initializes` out-parameter, entered from any
state**: the top frame owning no block, the activations below the top one `rest`, the global
part's blocks those of the snapshot `m₀`, and parameter `i`'s pointer `p` an out-parameter with
ranges `R` whose bytes `iv` are marked (`ArgMarked`). `OutInv` without the caller's state. -/
structure OutInvB (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (rest : List Act) (m₀ : Mem)
    (s : St) : Prop where
  top : TopFrameEmpty s.mem
  tail : s.acts.tail = rest
  blocks : (globOf s.mem).blocks = (globOf m₀).blocks
  mark : ArgMarked i p R iv s

end

section
variable {w : Who}

variable {i : Nat} {p : Ptr} {R iv : List (Nat × Nat)} {rest : List Act} {m₀ : Mem} {s : St}

/-- The snapshot's guards hold. -/
theorem OutInvB.kept (h : OutInvB i p R iv rest m₀ s) : GuardsKept m₀ s.mem :=
  .of_blocks h.blocks

/-- What the exit asks (`ltripleL_popFrame_tail`). -/
theorem OutInvB.exit (h : OutInvB i p R iv rest m₀ s) :
    TopFrameEmpty s.mem ∧ s.acts.tail = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks :=
  ⟨h.top, h.tail, h.blocks⟩

/-- The out-parameter's block exists when it existed in the snapshot. -/
theorem OutInvB.blk_isSome (h : OutInvB i p R iv rest m₀ s)
    (hb₀ : (m₀.meta? p.blk).isSome = true) : (s.mem.meta? p.blk).isSome = true :=
  meta_isSome_of_globBlocks h.blocks hb₀

/-- **A marked store through the out-parameter adds its bytes** `[q, q + n)`, `q` a pointer into
`p`'s block with `p`'s roots. -/
theorem OutInvB.markWriteAt (h : OutInvB i p R iv rest m₀ s) (hR : R ≠ [])
    (hb₀ : (m₀.meta? p.blk).isSome = true) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) :
    OutInvB i p R ((q.off.toNat, q.off.toNat + n) :: iv) rest m₀ (s.markWriteAt q n) := by
  obtain ⟨hm, -, -, -⟩ := markWriteAt_fields s q n
  exact ⟨hm ▸ h.top, (h.mark.1.markWriteAt_tail hq hb n).trans h.tail, hm ▸ h.blocks,
    h.mark.markWriteAt hR hq hb (h.blk_isSome hb₀) n⟩

/-- **The verdict on a store through the out-parameter**: it passes the policy, marking its bytes,
to a state where `OutInvB` holds with them added. -/
theorem OutInvB.polW (h : OutInvB i p R iv rest m₀ s) (hR : R ≠ [])
    (hb₀ : (m₀.meta? p.blk).isSome = true) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) :
    PolPass (OutInvB i p R ((q.off.toNat, q.off.toNat + n) :: iv) rest m₀) s q n true :=
  h.mark.1.polW hq hb n (h.markWriteAt hR hb₀ hq hb n)

/-- **An owned store keeps `OutInvB`**: it keeps the global part (frames and blocks' records),
the activations and the root flag. -/
theorem OutInvB.keep (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (rest : List Act) (m₀ : Mem) :
    ∀ s m, OutInvB i p R iv rest m₀ s → glob m = glob (stL.get s) →
      OutInvB i p R iv rest m₀ (stL.set m s) :=
  fun _ _ h hg => ⟨topFrameEmpty_of_glob hg h.top, h.tail,
    (congrArg Glob.blocks hg).trans h.blocks,
    h.mark.congr rfl rfl (kind_of_globBlocks (congrArg Glob.blocks hg) _)⟩

/-- **The return writes nothing** when the marks cover every range (`ArgMarked.finalize`). -/
theorem OutInvB.finalizeMem (h : OutInvB i p R iv rest m₀ s)
    (hR : ∀ r ∈ R, r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv = true) :
    LLVM2Lean.IR.finalizeMem i s = s.mem :=
  h.mark.finalizeMem hR

/-! ## Two `initializes` out-parameters -/

section
variable [Who]

/-- **Inside a block of a function with two `initializes` out-parameters, entered from any
state**: `OutInvB` for parameter `i`'s pointer `p`, and parameter `j`'s pointer `q` an
out-parameter too, with ranges `R'` whose bytes `iv'` are marked. A marked store through either
adds its bytes to its own marks and keeps the other's (`ArgMarked.markWriteVia_other`). -/
structure OutInvB2 (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (j : Nat) (q : Ptr)
    (R' iv' : List (Nat × Nat)) (rest : List Act) (m₀ : Mem) (s : St) : Prop
    extends OutInvB i p R iv rest m₀ s where
  mark' : ArgMarked j q R' iv' s

end

section
variable {w : Who}

variable {i j : Nat} {p q : Ptr} {R iv R' iv' : List (Nat × Nat)} {rest : List Act} {m₀ : Mem}
  {s : St}

/-- **A marked store through the first out-parameter** adds its bytes `[p', p' + n)` to its marks,
`p'` a pointer into `p`'s block with `p`'s roots; the second's marks are kept. -/
theorem OutInvB2.markWriteAt (h : OutInvB2 i p R iv j q R' iv' rest m₀ s) (hij : i ≠ j)
    (hR : R ≠ []) (hb₀ : (m₀.meta? p.blk).isSome = true) {p' : Ptr} (hq : p'.tags = p.tags)
    (hb : p'.blk = p.blk) (n : Nat) :
    OutInvB2 i p R ((p'.off.toNat, p'.off.toNat + n) :: iv) j q R' iv' rest m₀
      (s.markWriteAt p' n) := by
  refine ⟨h.toOutInvB.markWriteAt hR hb₀ hq hb n, ?_⟩
  rw [markWriteAt_eq_via]
  exact h.mark'.markWriteVia_other h.mark.1 hij rfl hq hb (h.blk_isSome hb₀) n

/-- **A marked store through the second out-parameter** adds its bytes `[q', q' + n)` to its
marks, `q'` a pointer into `q`'s block with `q`'s roots; the first's marks are kept. -/
theorem OutInvB2.markWriteAt' (h : OutInvB2 i p R iv j q R' iv' rest m₀ s) (hij : i ≠ j)
    (hR' : R' ≠ []) (hb₀ : (m₀.meta? q.blk).isSome = true) {q' : Ptr} (hq : q'.tags = q.tags)
    (hb : q'.blk = q.blk) (n : Nat) :
    OutInvB2 i p R iv j q R' ((q'.off.toNat, q'.off.toNat + n) :: iv') rest m₀
      (s.markWriteAt q' n) := by
  obtain ⟨hm, -, -, -⟩ := markWriteAt_fields s q' n
  have hk : (s.mem.meta? q.blk).isSome = true := meta_isSome_of_globBlocks h.blocks hb₀
  refine ⟨⟨hm ▸ h.top, (h.mark'.1.markWriteAt_tail hq hb n).trans h.tail, hm ▸ h.blocks, ?_⟩,
    h.mark'.markWriteAt hR' hq hb hk n⟩
  rw [markWriteAt_eq_via]
  exact h.mark.markWriteVia_other h.mark'.1 hij.symm rfl hq hb hk n

/-- **The verdict on a store through the first out-parameter**: it passes the policy, marking its
bytes, to a state where `OutInvB2` holds with them added. -/
theorem OutInvB2.polW (h : OutInvB2 i p R iv j q R' iv' rest m₀ s) (hij : i ≠ j) (hR : R ≠ [])
    (hb₀ : (m₀.meta? p.blk).isSome = true) {p' : Ptr} (hq : p'.tags = p.tags)
    (hb : p'.blk = p.blk) (n : Nat) :
    PolPass (OutInvB2 i p R ((p'.off.toNat, p'.off.toNat + n) :: iv) j q R' iv' rest m₀) s p' n
      true :=
  h.mark.1.polW hq hb n (h.markWriteAt hij hR hb₀ hq hb n)

/-- **The verdict on a store through the second out-parameter**. -/
theorem OutInvB2.polW' (h : OutInvB2 i p R iv j q R' iv' rest m₀ s) (hij : i ≠ j) (hR' : R' ≠ [])
    (hb₀ : (m₀.meta? q.blk).isSome = true) {q' : Ptr} (hq : q'.tags = q.tags)
    (hb : q'.blk = q.blk) (n : Nat) :
    PolPass (OutInvB2 i p R iv j q R' ((q'.off.toNat, q'.off.toNat + n) :: iv') rest m₀) s q' n
      true :=
  h.mark'.1.polW hq hb n (h.markWriteAt' hij hR' hb₀ hq hb n)

/-- **An owned store keeps `OutInvB2`**. -/
theorem OutInvB2.keep (i : Nat) (p : Ptr) (R iv : List (Nat × Nat)) (j : Nat) (q : Ptr)
    (R' iv' : List (Nat × Nat)) (rest : List Act) (m₀ : Mem) :
    ∀ s m, OutInvB2 i p R iv j q R' iv' rest m₀ s → glob m = glob (stL.get s) →
      OutInvB2 i p R iv j q R' iv' rest m₀ (stL.set m s) :=
  fun s m h hg => ⟨OutInvB.keep i p R iv rest m₀ s m h.toOutInvB hg,
    h.mark'.congr rfl rfl (kind_of_globBlocks (congrArg Glob.blocks hg) _)⟩

/-- **The second out-parameter's return writes nothing** when its marks cover every range. -/
theorem OutInvB2.finalizeMem' (h : OutInvB2 i p R iv j q R' iv' rest m₀ s)
    (hR : ∀ r ∈ R', r.1 + r.2 ≤ 2 ^ 64 ∧ ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y iv' = true) :
    LLVM2Lean.IR.finalizeMem j s = s.mem :=
  h.mark'.finalizeMem hR

end

/-! ## Two `i32` stores filling eight bytes -/

/-- **The store of `y` at `q` fills `[q, q + 4)` with `[y]`**: the cells it leaves there are the
data bytes of `[y]`. -/
theorem storeCells_i32_one (q : Ptr) (y : BitVec 32) (f : BlockId × Nat → Option Byte)
    (l : BlockId × Nat) (hl : cellsIn q.blk q.off.toNat (intBytes 32 [y]).length l) :
    storeCells q (.int 32) (.int 32 (.val y)) f l = arrCells q (intBytes 32 [y]) l := by
  have hb : intBytes 32 [y] = encode (.int 32) (.int 32 (.val y)) := by simp [intBytes]
  have hl' : cellsIn q.blk q.off.toNat (Ty.int 32).storeSize l := by
    rw [hb, length_encode] at hl; exact hl
  simp only [storeCells, arrCells, hb]
  rw [ite_eq_left hl']

/-- **The stores of `x` at `p` and of `y` at `p + 4` fill `[p, p + 8)` with `[x, y]`**: the
cells they leave there are the data bytes of `[x, y]`. The second pointer is the
`getelementptr inbounds i8, p, 4` form the walk carries. -/
theorem storeCells_i32_pair (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) (l : BlockId × Nat)
    (hl : cellsIn p.blk p.off.toNat (intBytes 32 [x, y]).length l) :
    storeCells (p.add ((4#64).toNat * 1)) (.int 32) (.int 32 (.val y))
        (storeCells p (.int 32) (.int 32 (.val x)) f) l =
      arrCells p (intBytes 32 [x, y]) l := by
  have ho : (p.add ((4#64).toNat * 1)).off.toNat = p.off.toNat + 4 :=
    Ptr.add_off_toNat p (by simp; omega)
  obtain ⟨l1, l2⟩ := l
  obtain ⟨h1, h2, h3⟩ := hl
  simp only [length_intBytes, List.length_cons, List.length_nil,
    show (Ty.int 32).storeSize = 4 from rfl] at h3
  simp only at h1 h2 h3
  subst h1
  have he : ∀ z : BitVec 32, (encode (.int 32) (.int 32 (.val z))).length = 4 :=
    fun z => length_encode _ _
  have hx := he x
  have hs : (Ty.int 32).storeSize = 4 := rfl
  have hb : intBytes 32 [x, y] = encode (.int 32) (.int 32 (.val x)) ++
      encode (.int 32) (.int 32 (.val y)) := by simp [intBytes]
  rcases Nat.lt_or_ge l2 (p.off.toNat + 4) with hc | hc
  · have n2 : ¬ cellsIn (p.add ((4#64).toNat * 1)).blk (p.add ((4#64).toNat * 1)).off.toNat
        (Ty.int 32).storeSize (p.blk, l2) := by
      rintro ⟨-, h, -⟩; rw [ho] at h; omega
    have y1 : cellsIn p.blk p.off.toNat (Ty.int 32).storeSize (p.blk, l2) := ⟨rfl, h2, hc⟩
    simp only [storeCells, n2, ↓reduceIte, arrCells, hb]
    split
    · rw [List.getElem?_append_left (by omega)]
    · rename_i hn; exact absurd y1 hn
  · have y2 : cellsIn (p.add ((4#64).toNat * 1)).blk (p.add ((4#64).toNat * 1)).off.toNat
        (Ty.int 32).storeSize (p.blk, l2) :=
      ⟨by simp, by rw [ho]; omega, by rw [ho, hs]; omega⟩
    simp only [storeCells, arrCells, hb, ho]
    split
    · rw [List.getElem?_append_right (by omega), hx, Nat.sub_add_eq]
    · rename_i hn; exact absurd (by rw [← ho]; exact y2) hn

end

/-! ## Inside a block of a function with a noted (`writeonly`) parameter -/

section
variable [Who]

/-- **Inside a block of a function whose activation notes the writes through parameter `i`,
entered from any state**: the top frame owning no block, the activations below the top one
`rest`, the global part's blocks those of the snapshot `m₀`, and `p` parameter `i`'s pointer, a
write through which the top activation notes and the outer ones let pass (`ArgNoteR`). -/
structure NoteInvB (i : Nat) (p : Ptr) (rest : List Act) (m₀ : Mem) (s : St) : Prop where
  top : TopFrameEmpty s.mem
  tail : s.acts.tail = rest
  blocks : (globOf s.mem).blocks = (globOf m₀).blocks
  note : ArgNoteR i p s

end

section
variable {w : Who}

variable {i : Nat} {p : Ptr} {rest : List Act} {m₀ : Mem} {s : St}

/-- The snapshot's guards hold. -/
theorem NoteInvB.kept (h : NoteInvB i p rest m₀ s) : GuardsKept m₀ s.mem :=
  .of_blocks h.blocks

/-- What the exit asks (`ltripleL_popFrame_tail`). -/
theorem NoteInvB.exit (h : NoteInvB i p rest m₀ s) :
    TopFrameEmpty s.mem ∧ s.acts.tail = rest ∧ (globOf s.mem).blocks = (globOf m₀).blocks :=
  ⟨h.top, h.tail, h.blocks⟩

/-- **The verdict on a write through the noted parameter** (`q` with `p`'s block and roots): it
passes the policy to the noted state (`polPass_noted`), where `NoteInvB` holds again: only the top
activation's record of its writes changes (`ArgNoteR.noteWriteAt_tail`, `ArgNoteR.noteWriteVia`). -/
theorem NoteInvB.polW (h : NoteInvB i p rest m₀ s) {q : Ptr} (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) : PolPass (NoteInvB i p rest m₀) s q n true := by
  have hρ : (#[Val.ptr (.val q)] : Env)[0]? = some (.ptr (.val q)) := rfl
  obtain ⟨hA, q', hq', hadm⟩ := h.note.effectNoted hρ hq hb
  simp only [hρ, Option.some.injEq, Val.ptr.injEq, PPtr.val.injEq] at hq'
  subst hq'
  have hm := (noteWriteAt_fields s q n).1
  refine polPass_noted n hA hadm ⟨?_, (h.note.noteWriteAt_tail hb n).trans h.tail, ?_, ?_⟩
  · rw [hm]; exact h.top
  · rw [hm]; exact h.blocks
  · rw [← noteWriteVia_single]; exact h.note.noteWriteVia hρ hb n

/-- **An owned store keeps `NoteInvB`**: it keeps the global part (frames and blocks' records),
the activations and the root flag. -/
theorem NoteInvB.keep (i : Nat) (p : Ptr) (rest : List Act) (m₀ : Mem) :
    ∀ s m, NoteInvB i p rest m₀ s → glob m = glob (stL.get s) →
      NoteInvB i p rest m₀ (stL.set m s) :=
  fun _ _ h hg => ⟨topFrameEmpty_of_glob hg h.top, h.tail,
    (congrArg Glob.blocks hg).trans h.blocks,
    h.note.congr rfl rfl (kind_of_globBlocks (congrArg Glob.blocks hg) _)⟩

end

/-! ## A block that updates elements of an `i32` array in place -/

section
variable {w : Who}

/-- **The data bytes of one `i32` read as it** (`readsInts_intBytes` at one element). -/
theorem readsInts_encode32 (g : Glob) (q : Ptr) (x : BitVec 32) (hnw : q.off.toNat + 4 < 2 ^ 64) :
    ReadsInts 32 g q (encode (.int 32) (.int 32 (.val x))) [x] := by
  have := readsInts_intBytes (wd := 32) (by decide) g q [x] (by simpa using hnw)
  simpa [intBytes] using this

/-- **The reading of an `i32` array with element `j` replaced**: element `j` reads `x`, the others
as before (`ReadsInts.set`, `IR/Own/StoredInts.lean`: `updI32` is its splice at `i32`). -/
theorem readsInts32_updI32 {g : Glob} {a : Ptr} {bs : List Byte} {xs : List (BitVec 32)}
    (h : ReadsInts 32 g a bs xs) (hnw : a.off.toNat + bs.length < 2 ^ 64) {j : Nat}
    (hj : j < xs.length) (x : BitVec 32) :
    ReadsInts 32 g a (updI32 bs j x) (xs.set j x) := by
  have h' := ReadsInts.set (by decide) h hj x hnw
  rw [show (Ty.int 32).storeSize = 4 from rfl] at h'
  exact h'

/-- **A block's original statement over an `i32` array it updates in place, from its native
contract, at any start memory**: the native contract owns the array's cells whatever they hold
(`ownOutG m₀`, the guards read off the start memory `m₀`), any cells `f`, and gives them back as
`U f` (its stores); the update `U` turns the stored bytes of `xs` into those of `ys` (`hU`, with
`storeCells_updI32` and `readsInts32_updI32` for the stores of elements). Read as a whole-state
triple: from each start state of `Φ`, whose memory is `m₀` and which gives `P`, the array
(`IntArrW` of `xs`, not empty) and `Mem.Wf`, the result and the end state meet `B`, the memory is
written only in the array (`Mem.WritesOnly`), and the array holds `ys` (`IntArrW`); these give
`Ψ`. The cells the stores skip keep the start memory's bytes, whatever they are. -/
theorem triple_of_upd32_at {α : Type} {x : M α} {P : St → Prop} {B : α → St → Prop} {a : Ptr}
    {L : Nat} {xs ys : List (BitVec 32)} {D : DivPost Event} (m₀ : Mem)
    (U : (BlockId × Nat → Option Byte) → BlockId × Nat → Option Byte)
    (h : ∀ f, LTriple stL x (fun _ s _ r => P s ∧ ownOutG m₀ 32 a 4 L f r)
      (fun v _ s _ r => (B v s ∧ (globOf s.mem).blocks = (globOf m₀).blocks) ∧
        IntsOK m₀ 32 a 4 L .write ∧ ownOut a (L * (Ty.int 32).storeSize) (U f) r)
      (fun _ _ _ _ => False) D)
    (hU : ∀ bs : List Byte, bs.length = L * 4 → ReadsInts 32 (globOf m₀) a bs xs →
      a.off.toNat + bs.length < 2 ^ 64 → ∃ bs' : List Byte, bs'.length = L * 4 ∧
        (∀ l, cellsIn a.blk a.off.toNat (L * 4) l → U (arrCells a bs) l = arrCells a bs' l) ∧
        ReadsInts 32 (globOf m₀) a bs' ys)
    (hL : xs.length = L) (hys : ys.length = L) (hne : 0 < L)
    {Φ : SemM.Assn St Event} {Ψ : α → SemM.Assn St Event}
    {EΦ : Outcome → St → List Event → Prop}
    (hPQ : (∀ o s hi, Φ o s hi → s.mem = m₀ ∧ P s ∧ IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧
        NoArgFrag (storedBytes s.mem a (xs.length * 4))) ∧
      ∀ v o s hi, B v s → Mem.WritesOnly [(a.blk, a.off.toNat, L * 4)] m₀ s.mem →
        IntArrW s.mem 32 4 4 a ys → Ψ v o s hi) :
    Triple x Φ Ψ (EΦ, D) := by
  refine ⟨fun o s hi hΦ => ?_⟩
  obtain ⟨hm, hp, hW, hwf, hnf⟩ := hPQ.1 o s hi hΦ
  subst hm
  obtain ⟨hown, hR⟩ := own_storedInts_of_intArr (wd := 32) (by decide) hW.1 (by omega) hnf
  generalize storedBytes s.mem a (xs.length * (Ty.int 32).storeSize) = bs at hown hR
  have hbl : bs.length = L * 4 := by rw [hR.1, hL]; rfl
  have hok : IntsOK s.mem 32 a 4 L .write := hL ▸ intsOK_iff_arrW.2 (ArrW.of_intArrW hW)
  have hnw : a.off.toNat + bs.length < 2 ^ 64 := by have := hok.lt; rw [hbl]; simp at this; omega
  obtain ⟨bs', hbl', hcells, hR'⟩ := hU bs hbl hR hnw
  refine (triple_of_ltripleL_writer (q := a) (bs := bs) (bs' := bs')
    (A := fun _ s' _ => (s'.mem = s.mem ∧ P s') ∧ IntsOK s.mem 32 a 4 L .write)
    (B := fun v _ s' _ => (B v s' ∧ (globOf s'.mem).blocks = (globOf s.mem).blocks) ∧
      IntsOK s.mem 32 a 4 L .write)
    ((h (arrCells a bs)).conseq ?_ ?_ (fun _ _ _ _ h => h))
    (Φ := fun o' s' hi' => o' = o ∧ s' = s ∧ hi' = hi) (EΦ := EΦ) ?_ ?_).le_wp o s hi
    ⟨rfl, rfl, rfl⟩
  · rintro _ s' _ r ⟨⟨⟨-, hp'⟩, hok'⟩, hr⟩
    refine ⟨hp', hok', ?_⟩
    show ownOut a (L * 4) (arrCells a bs) r
    rw [← hbl, ownOut_eq_ownArr fun _ _ => rfl]
    exact hr
  · rintro v _ s' _ r ⟨hB, hok', hr⟩
    refine ⟨⟨hB, hok'⟩, ?_⟩
    unfold ownArr
    rw [hbl']
    exact blockPt_congr hr hcells
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩
    exact ⟨hwf, ⟨⟨rfl, hp⟩, hok⟩, hown⟩
  · rintro _ _ _ ⟨rfl, rfl, rfl⟩ v o' s' hi' ⟨⟨hB, hb⟩, hok'⟩
    refine ⟨hb, fun hw' ho hwo => hPQ.2 v o' s' hi' hB (by rw [← hbl]; exact hwo) ?_⟩
    exact intArrW_of_own (wd := 32) (by decide) hw' ho (hys ▸ hok'.kept (.of_blocks hb))
      (hR'.congr hb)

end

end LLVM2Lean.IR.Own

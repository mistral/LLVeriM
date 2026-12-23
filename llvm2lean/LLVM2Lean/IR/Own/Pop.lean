import LLVM2Lean.IR.Own.Store
import LLVM2Lean.IR.Own.StoredBytes
import LLVM2Lean.IR.Memory.Model.Stack

/-!
# The pop of a frame that owns blocks

`lspec_popFrame` (`IR/Own/VCGen.lean`) and the call logic's `ltripleL_popFrame`
(`IR/CallKept/Local.lean`) pop a frame that owns no block (`TopFrameEmpty`): the view is kept. A
frame that owns blocks (its `alloca`s, a `stacksave` token) ends them: their records become
`dead` (a stack end is not a free), their cells stay (`cellOf_endAll`).
So the owned specification asks the frame's block records in full and gives them back `dead`:

* `recsPt bs lv`: exactly the records of the blocks `bs`, in full, at liveness `lv b`, and no cell;
* `popFrame_localG`: the instance's `popFrame` from `recsPt` of the innermost frame's blocks to
  `recsPt` at `dead`, the frame stack popped and the global part moved by `GRel`;
* `lspec_popFrame_own` (`@[lspec]`): the semantics' pop (`IR.popFrame`: the activation's exit,
  nothing at `Mem`; the pop; the activation's pop, `popAct`), with one fact `Φ` on the state that
  names the innermost frame's blocks, and `Ψ` after, from the popped global part.

The cells of the ended blocks are not asked: whatever the frame `F` owned of them it keeps, and a
`dead` record makes every later store UB and every later load poison, which the record says. An owned access holds a block's
cells together with its record (`blockPt`, `newBlockPt`); the split lemmas take them apart
(`blockPt_eq_sep`, `newBlockPt_eq_sep`: the cells' `ownPt` beside the record's `recPt`), and
`recsPt_cons`, `recsPt_single` give the pop's records one block at a time, so that the pop follows
an owned access. A memory owns the records of the blocks it holds (`own_recsPt`): what a pop asks
of the blocks a frame owned before a proof's entry, which `Mem.Wf.owned` gives.

The block a frame ends comes from an `alloca` (`allocaStep`): an oracle draw
(`ltripleL_chooseInt`), the stack charge (`ltripleL_stackCharge`, from the instance's
`charge_localG`) and the placement (`ltripleL_allocaReq`, from `alloca_localG`): a new block owned
in full, or `oom`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MemInst MProp

/-- **The records of the blocks `bs`**, each in full at liveness `lv b`, and no cell. -/
def recsPt (bs : List BlockId) (lv : BlockId → Live) : OwnP := fun r =>
  (∀ l, r.cells l = none) ∧ (∀ b ∈ bs, r.recs b = some (Perm.full, lv b)) ∧
    ∀ b, b ∉ bs → r.recs b = none

/-! ## A block's cells and its record, apart -/
/-- **A block's cells and its record, apart**: `blockPt` owns the cells `S` (`ownPt`) beside the
block's record (`recPt`). -/
theorem blockPt_eq_sep (S : BlockId × Nat → Prop) (p : Perm) (f : BlockId × Nat → Option Byte)
    (blk : BlockId) (q : Perm) (lv : Live) :
    blockPt S p f blk q lv = (ownPt S (fun _ => p) f ∗ recPt blk q lv : OwnP) := by
  funext r; apply propext; constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨r.cells, Frag.emp⟩, ⟨Frag.emp, r.recs⟩,
      ⟨fun _ => EJoin.none_right.2 rfl, fun _ => EJoin.none_left.2 rfl⟩,
      ⟨h1, h2, fun _ => rfl⟩, ⟨h3, h4, fun _ => rfl⟩⟩
  · rintro ⟨x, y, hj, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩⟩
    have hc : ∀ l, r.cells l = x.cells l := fun l => by
      have := hj.1 l; rw [hy3 l] at this; exact EJoin.none_right.1 this
    have hr : ∀ k, r.recs k = y.recs k := fun k => by
      have := hj.2 k; rw [hx3 k] at this; exact EJoin.none_left.1 this
    exact ⟨fun l hl => (hc l).trans (hx1 l hl), fun l hl => (hc l).trans (hx2 l hl),
      (hr blk).trans hy1, fun k hk => (hr k).trans (hy2 k hk)⟩

/-- A new block is a `blockPt` of all its cells, never written, and its record, in full. -/
theorem newBlockPt_eq_blockPt (blk n : Nat) (lv : Live) :
    newBlockPt blk n lv = blockPt (cellsIn blk 0 n) Perm.full (fun _ => none) blk Perm.full lv := by
  funext r; apply propext
  refine ⟨newBlockPt.toBlockPt, fun ⟨h1, h2, h3, h4⟩ => ⟨h3, h4, fun l => ?_⟩⟩
  by_cases hl : l.1 = blk ∧ l.2 < n
  · rw [ite_eq_left hl]; exact h1 l ⟨hl.1, Nat.zero_le _, by simpa using hl.2⟩
  · rw [ite_eq_right hl]; exact h2 l fun ⟨h1, _, h3⟩ => hl ⟨h1, by simpa using h3⟩

/-- **A new block's cells and its record, apart.** -/
theorem newBlockPt_eq_sep (blk n : Nat) (lv : Live) :
    newBlockPt blk n lv =
      (ownPt (cellsIn blk 0 n) (fun _ => Perm.full) (fun _ => none) ∗ recPt blk Perm.full lv :
        OwnP) := by
  rw [newBlockPt_eq_blockPt, blockPt_eq_sep]

/-- No block: nothing owned. -/
theorem recsPt_nil (lv : BlockId → Live) : recsPt [] lv = MProp.emp := by
  funext r; apply propext; constructor
  · rintro ⟨h1, -, h3⟩
    obtain ⟨c, rs⟩ := r
    show (⟨c, rs⟩ : Memory.Res _ _ _ _) = ⟨Frag.emp, Frag.emp⟩
    congr 1 <;> funext x
    · exact h1 x
    · exact h3 x List.not_mem_nil
  · rintro rfl; exact ⟨fun _ => rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩

/-- **The records of `b :: bs`** (`b` not among `bs`): `b`'s record beside the others. -/
theorem recsPt_cons {b : BlockId} {bs : List BlockId} (hb : b ∉ bs) (lv : BlockId → Live) :
    recsPt (b :: bs) lv = (recPt b Perm.full (lv b) ∗ recsPt bs lv : OwnP) := by
  funext r; apply propext; constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨Frag.emp, fun k => if k = b then r.recs k else none⟩,
      ⟨r.cells, fun k => if k = b then none else r.recs k⟩,
      ⟨fun _ => EJoin.none_left.2 rfl, fun k => ?_⟩,
      ⟨?_, fun k hk => ?_, fun _ => rfl⟩, ⟨h1, fun k hk => ?_, fun k hk => ?_⟩⟩
    · by_cases hk : k = b
      · simp only [hk, ↓reduceIte]; exact EJoin.none_right.2 rfl
      · simp only [hk, ↓reduceIte]; exact EJoin.none_left.2 rfl
    · simp only [↓reduceIte]; exact h2 b List.mem_cons_self
    · simp only [hk, ↓reduceIte]
    · have hkb : k ≠ b := fun h => hb (h ▸ hk)
      simp only [hkb, ↓reduceIte]; exact h2 k (List.mem_cons_of_mem _ hk)
    · by_cases hkb : k = b
      · simp only [hkb, ↓reduceIte]
      · simp only [hkb, ↓reduceIte]
        exact h3 k fun h => (List.mem_cons.mp h).elim hkb hk
  · rintro ⟨x, y, hj, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2, hy3⟩⟩
    refine ⟨fun l => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · have := hj.1 l; rw [hx3 l, hy1 l] at this; exact EJoin.none_left.1 this
    · rcases List.mem_cons.mp hk with rfl | hk
      · have := hj.2 k; rw [hx1, hy3 k hb] at this; exact EJoin.none_right.1 this
      · have hkb : k ≠ b := fun h => hb (h ▸ hk)
        have := hj.2 k; rw [hx2 k hkb, hy2 k hk] at this; exact EJoin.none_left.1 this
    · have hkb : k ≠ b := fun h => hk (h ▸ List.mem_cons_self)
      have hk' : k ∉ bs := fun h => hk (List.mem_cons_of_mem _ h)
      have := hj.2 k; rw [hx2 k hkb, hy3 k hk'] at this; exact EJoin.none_left.1 this

/-- The record of one block. -/
theorem recsPt_single (b : BlockId) (lv : BlockId → Live) :
    recsPt [b] lv = recPt b Perm.full (lv b) := by
  rw [recsPt_cons List.not_mem_nil, recsPt_nil, sep_emp]

/-- `recsPt` reads the liveness only at its blocks. -/
theorem recsPt_congr {bs : List BlockId} {lv lv' : BlockId → Live} (h : ∀ c ∈ bs, lv c = lv' c) :
    recsPt bs lv = recsPt bs lv' := by
  funext r; apply propext
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun c hc => (h c hc) ▸ h2 c hc, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun c hc => (h c hc).symm ▸ h2 c hc, h3⟩⟩

/-- **The records of blocks a memory holds are owned**, in full, at their lifecycle: what a frame
pop asks of the blocks a frame owned before a proof's entry (`Mem.Wf.owned` gives them). -/
theorem own_recsPt {m : Mem} {bs : List BlockId} (h : ∀ c ∈ bs, (m.meta? c).isSome = true) :
    own (recsPt bs fun c => (infoOf m c).getD .alive) m := by
  classical
  refine own_part (fun _ => False) (· ∈ bs) ⟨fun l => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · simp
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (h c hc)
    simp [hc, Frag.view, infoOf, hk]
  · simp [hc]

/-! ## The pop -/

/-- **The instance's frame pop, the frame owning `bs`**: their records in full, then `dead`; the
frame stack popped, the global part moved by `GRel`; no failure. -/
theorem popFrame_localG (bs : List BlockId) (lv : BlockId → Live) :
    LocalG Mem Op.popFrame (fun g => ∃ fr frs, g.frames = fr :: frs ∧ fr.blks = bs)
      (recsPt bs lv) (fun _ => recsPt bs fun _ => .dead)
      (fun _ g g' => g'.frames = g.frames.tail ∧ MemInst.GRel g g') (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  obtain ⟨fr, frs, hf, hbs⟩ := hG
  have hf' : m.frames = fr :: frs := hf
  subst hbs
  have hrun : MemModel.run (μ := Mem) Op.popFrame m = .ok ((), popped m fr frs) := by
    show unitAns m.popFrame = _
    simp [Mem.popFrame, hf', unitAns]
  refine ⟨?_, ?_⟩
  · have hfp : MemModel.fp (μ := Mem) Op.popFrame m = _ := fp_popFrame hf'
    rw [hfp]
    refine ⟨fun _ h => h.elim, fun _ h => h.elim, fun k hk => ?_, fun k hk => ?_⟩
    · rw [hb.2.1 k hk.1]; rfl
    · rw [hb.2.1 k hk.1]; exact ⟨_, rfl⟩
  · rw [hrun]
    refine ⟨⟨by simp [globOf, hf'], grel_popped m hf'⟩, fun l => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · exact Res.after_cell_none (μ := Mem) (hb.1 l) (isSome_imp (by
        rw [cell?_eq, cell?_eq]
        show (cellOf (m.endAll fr.blks) l).isSome = _
        rw [cellOf_endAll]))
    · rw [Res.after_rec_some (μ := Mem) (hb.2.1 k hk), info?_eq]
      have hi : infoOf m k = some (lv k) := Res.info_of_join hj (hb.2.1 k hk)
      show (infoOf (m.endAll fr.blks) k).map _ = _
      simp only [infoOf_endAll, hk, ↓reduceIte]
      simp only [infoOf] at hi
      cases hm : m.meta? k with
      | none => rw [hm] at hi; cases hi
      | some _ => rfl
    · exact Res.after_rec_none (μ := Mem) (hb.2.2 k hk) (isSome_imp (by
        rw [info?_eq, info?_eq]
        show (infoOf (m.endAll fr.blks) k).isSome = _
        rw [infoOf_endAll_isSome]))

section
variable {w : Who}

/-- The activation's pop at a frame's pop: the innermost active function and activation go. -/
def popAct (s : St) : St := (s.setActive s.active.tail).setActs s.acts.tail

/-- **The semantics' frame pop**: the activation's exit (nothing at `Mem`), the instance's pop,
then the activation's pop (`popAct`, which writes the policy state's `acts` outside any policy
step). The pop is not a free, so no other thread's activation judges it. -/
theorem popFrame_eq :
    (IR.popFrame : M Unit) =
      ((memOp stL id Op.popFrame : M Unit) >>= fun _ => modify popAct) := by
  unfold IR.popFrame
  rw [access_toOp (r := CReq.popFrame) (o := Op.popFrame) rfl]
  show (memAccess .actExit : M Unit) >>= _ = _
  rw [memAccess_actExit, pure_bind]
  rfl

/-- **A write of the state's other fields** (`modify g`, the memory kept): a fact `Ψ` after it is
the fact at `g` before; the owned memory passes. -/
theorem ltripleL_modify {g : St → St} (hg : ∀ s, (g s).mem = s.mem) {Ψ : St → Prop} (X : OwnP)
    {QE : OwnQE} {D : DivPost Event} :
    LTriple stL (modify g : M Unit) (fun _ s _ res => Ψ (g s) ∧ X res)
      (fun _ _ s _ res => Ψ s ∧ X res) QE D :=
  (LTriple.ofPres (D := D) (MemPres.modify (L := stL) hg) (Φ := fun _ s _ => Ψ (g s))
    (Ψ := fun _ _ s _ => Ψ s) (EΦ := fun _ _ _ => False)
    ⟨fun o s hi h => by rw [SemM.wp_eq, run_modify]; simpa using h⟩ X).conseq
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim)

/-- **The pop of a frame that owns the blocks `bs`, for `lvcgen`**: their records in full, then
`dead`. `Φ` names the innermost frame's blocks (`hG`); `Ψ` holds after a pop that keeps the policy
state and moves the global part to the popped frame stack by `GRel` (`hΨ`). The frame `F` passes;
no failure. -/
@[lspec] theorem lspec_popFrame_own (bs : List BlockId) (lv : BlockId → Live) (Φ Ψ : St → Prop)
    (hG : ∀ s, Φ s → ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = bs)
    (hΨ : ∀ s m', Φ s → m'.frames = s.mem.frames.tail → MemInst.GRel (globOf s.mem) (globOf m') →
      Ψ (popAct (stL.set m' s)))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ res => Φ s ∧ (recsPt bs lv ∗ F) res)
      (fun _ _ s _ res => Ψ s ∧ (recsPt bs (fun _ => .dead) ∗ F) res) QE D := by
  rw [popFrame_eq]
  refine LTriple.bind ?_ fun _ => ltripleL_modify (g := popAct) (Ψ := Ψ) (fun _ => rfl) _
  refine ((LTriple.memOp (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (popFrame_localG bs lv) (fun _ s _ => Φ s)
    (fun _ _ s _ => Ψ (popAct s)) (fun _ s _ h => hG s h)
    (fun _ _ s _ m' h hg => hΨ s m' h hg.1 hg.2) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi res ⟨hg, a, b, hj, ha, hb⟩
    exact ⟨b, a, hj.comm, hb, hg, ha⟩
  · rintro v o s hi res ⟨a, b, hj, ha, hg, hb⟩
    exact ⟨hg, b, a, hj.comm, hb, ha⟩
  · rintro e s hi res h
    exact (sep_elim_right h fun _ h => h).elim

end

/-! ## `alloca`: a new block owned in full -/

/-- The global part after a charge of `n` bytes. -/
def chargedG (g : Glob) (n : Nat) : Glob :=
  { g with used := g.used + n, peak := max g.peak (g.used + n) }

/-- **The stack charge, from nothing**: within the budget it counts `n` more bytes used
(`chargedG`); the cells and the records stay, so nothing is owned before or after. -/
theorem charge_localG (B : Option Nat) (n : Nat) :
    LocalG Mem (Op.charge B n) (fun g => ∀ b, B = some b → g.used + n ≤ b) MProp.emp
      (fun _ => MProp.emp) (fun _ g g' => g' = chargedG g n) (fun _ => False) := by
  apply LocalG.of_spec
  intro m b c _ hG hj hb
  subst hb
  refine ⟨⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩, ?_⟩
  rw [show MemModel.run (μ := Mem) (Op.charge B n) m = unitAns (m.charge B n) from rfl]
  have hok : B.all (fun b => m.used + n ≤ b) = true := by
    cases hB : B with
    | none => rfl
    | some b => simp only [Option.all_some, decide_eq_true_eq]; exact hG b hB
  simp only [Mem.charge, hok, ↓reduceIte, unitAns]
  refine ⟨rfl, ?_⟩
  show _ = Res.emp
  have hc : ∀ l, ((Res.emp : LRes).after m
      { m with used := m.used + n, peak := max m.peak (m.used + n) }).cells l = none :=
    fun l => Res.after_cell_none (μ := Mem) rfl (isSome_imp rfl)
  have hr : ∀ k, ((Res.emp : LRes).after m
      { m with used := m.used + n, peak := max m.peak (m.used + n) }).recs k = none :=
    fun k => Res.after_rec_none (μ := Mem) rfl (isSome_imp rfl)
  generalize ((Res.emp : LRes).after m _) = r at hc hr
  obtain ⟨c, rs⟩ := r
  show (⟨c, rs⟩ : Memory.Res _ _ _ _) = ⟨Frag.emp, Frag.emp⟩
  congr 1 <;> funext x
  · exact hc x
  · exact hr x

/-- The semantics' stack charge is the instance's charge through the lens. -/
theorem stackWrite_charge_eq (B : Option Nat) (n : Nat) :
    (stackWrite (Stack.charge B n) : M Unit) = memOp stL id (Op.charge B n) := by
  rw [stackWrite_charge]; exact memWrite_eq _ _ fun _ => rfl

/-- Owning `F` is owning `F` beside nothing, and back. -/
theorem sep_and_emp {F : OwnP} {φ : Prop} {r : LRes} :
    (F ∗ fun r => φ ∧ MProp.emp r) r ↔ φ ∧ F r := by
  constructor
  · rintro ⟨a, b, hj, hF, hφ, rfl⟩
    rw [Res.Join.emp_left_iff.1 hj.comm] ; exact ⟨hφ, hF⟩
  · rintro ⟨hφ, hF⟩
    exact ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hF, hφ, rfl⟩

section
variable {w : Who}

/-- **The stack charge** (`allocaStep`'s, for `lvcgen`): within the budget (`hB`), the global part
moves to `chargedG`, where `Ψ` holds (`hΨ`); the frame `F` passes; no error. -/
theorem ltripleL_stackCharge {B : Option Nat} {n : Nat} (Φ Ψ : St → Prop)
    (hB : ∀ s, Φ s → ∀ b, B = some b → s.mem.used + n ≤ b)
    (hΨ : ∀ s m', Φ s → glob m' = chargedG (glob (stL.get s)) n → Ψ (stL.set m' s))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (stackWrite (Stack.charge B n) : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => Ψ s ∧ F r) QE D := by
  rw [stackWrite_charge_eq]
  refine ((LTriple.memOp (L := stL) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (charge_localG B n) (fun _ s _ => Φ s) (fun _ _ s _ => Ψ s) (fun _ s _ h => hB s h)
    (fun _ _ s _ m' h hg => hΨ s m' h hg) (fun _ he => he.elim)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi r h; exact sep_and_emp.2 h
  · rintro v o s hi r h; exact sep_and_emp.1 h
  · rintro e s hi r h
    exact (sep_elim_right h fun _ h => h).elim

/-- **An oracle draw** (`chooseInt`, for `lvcgen`): a fact `Φ` that the draw's tick keeps passes,
and so does the frame `F`; no error. -/
theorem ltripleL_chooseInt (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → Φ (HasTicks.bump s ChoiceKind.int))
    (F : OwnP) (QE : OwnQE) (D : DivPost Event) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => Φ s ∧ F r) (fun _ _ s _ r => Φ s ∧ F r)
      QE D := by
  rw [show (chooseInt : M Nat) = FVM.decode ChoiceKind.int id from rfl]
  exact (LTriple.decode stL_setTicks ChoiceKind.int id).pre
    fun _ s _ _ ⟨h, hF⟩ => ⟨hΦ s h, hF⟩

/-- **The placement of an `alloca`** (`allocaStep`'s request, for `lvcgen`): in a function (`hfr`)
and below `2^63` bytes, the start of a new block `b` (offset 0, no root), owned in full
(`newBlockPt`) beside the frame `F`, the global part moved by `AllocaG`, where `Ψ` holds
(`hΨ`); or `oom`, with no admissible address, which the error assertion takes (`hE`). -/
theorem ltripleL_allocaReq {size align c : Nat} {d : Bool} (hs : size < Mem.maxAlloc)
    (Φ : St → Prop) (Ψ : Ptr → St → Prop) (hfr : ∀ s, Φ s → s.mem.frames ≠ [])
    (hΨ : ∀ p s m', Φ s → AllocaG size align (if d then .dead else .alive) p
      (glob (stL.get s)) (glob m') → Ψ p (stL.set m' s))
    (F : OwnP) (QE : OwnQE) (hE : ∀ s h r, Φ s → F r → QE .oom s h r) (D : DivPost Event) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca size align d c) : M Ptr)
      (fun _ s _ r => Φ s ∧ F r)
      (fun p _ s _ r => ∃ b, p = ⟨b, 0, []⟩ ∧ Ψ p s ∧
        (newBlockPt b size (if d then .dead else .alive) ∗ F) r)
      QE D := by
  rw [access_toOp (r := .alloca size align d c) (o := Op.alloca size align d c) rfl]
  refine ((LTriple.memOp (L := stL) (ι := id)
    (QE := fun e s _ r => e = Outcome.oom ∧ Φ s ∧ MProp.emp r) (D := D)
    (alloca_localG size align c d hs) (fun _ s _ => Φ s)
    (fun p _ s _ => (∃ b, p = ⟨b, 0, []⟩) ∧ Ψ p s)
    (fun _ s _ h => hfr s h) (fun p _ s _ m' h hg => ⟨⟨_, hg.1⟩, hΨ p s m' h hg⟩)
    (fun e he _ _ _ _ hΦ hr => ⟨he, hΦ, hr⟩)).frame F).conseq ?_ ?_ ?_
  · rintro o s hi r h; exact sep_and_emp.2 h
  · rintro p o s hi r ⟨a, b, hj, hF, ⟨⟨k, rfl⟩, hΨ⟩, hb⟩
    exact ⟨k, rfl, hΨ, b, a, hj.comm, hb, hF⟩
  · rintro e s hi r ⟨a, b, hj, hF, rfl, hΦ, rfl⟩
    rw [Res.Join.emp_left_iff.1 hj.comm]
    exact hE s hi a hΦ hF

end

end LLVM2Lean.IR.Own

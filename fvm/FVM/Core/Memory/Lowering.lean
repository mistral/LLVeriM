import FVM.Core.Memory.ProgUnknown

/-!
# A memory over the shared part of a split state, by lowering

A construction of the memory layer (docs: memory layer, "A memory over the shared part"). Some
memories hold two kinds of state: a part every thread shares (such as a heap) and a part each
thread owns (such as the memory of its local variables). With threads, the thread's part may leave
the memory state for the thread state, behind a lens disjoint from the memory lens (`Thread`).
This module builds the memory over the shared part from the memory over the whole state, the whole
memory, and transfers the laws. Holds:

1. `Lens.comp`, a lens through a lens. `MemSplit μ η τ`, a state `μ` made of a shared part `η`
   and a thread part `τ` (`μ ≅ η × τ`), with its two lenses `sharedL` and `threadL`, disjoint
   (`MemSplit.disjoint`).
2. **Lowering.** A request over the shared part is a request of the whole memory at a thread part
   (`Low`). A **plain** request runs at a fixed thread part, usually the lowering's `nil`, and its
   new thread part is dropped (`Low.plain`). A **threaded** one takes the thread's part and answers
   the new one with its answer (`Low.thr`); such requests, one per thread part, make a family
   `τ → HOp (β × τ)` that `memOpT` runs. `Lowering` gathers the split, `nil`, the lowering of each
   request of a family `HOp`, the map to the shared global part (`gsh`), the shared invariant `SWf`
   and the new memory's rely `GRelS`, on the shared global part. `Lowering.model` is the memory
   over `η`: it runs the lowered request on the shared part put on the request's thread part and
   splits the result (`Low.run`); it reads its cells, records, global part and invariant at the
   shared part put on `nil`; its footprints are the lowered request's.
3. **The laws transfer** (`Lowering.lawful`, `Lowering.readDet`, `Lowering.coherent`) when the
   whole memory's laws hold at the shared invariant (`FrameLawsAt`, `ReadDetAt`, `CoherentAt`: laws
   (2), (3), (6), (7), (4) and (5) of the type classes, with `SWf` in place of `Wf`); `lawful` and
   `readDet` also take the whole memory's `LawfulMemModel`, for its initial state. A threaded
   request runs at a thread part that need not satisfy the rest of the whole memory's invariant,
   so its laws must not assume it. The lowering must also fit (`Lowering.Fits`):
   - the cells, the records, the shared global part and `SWf` read only the shared part;
   - the whole memory's invariant gives `SWf`;
   - at a fixed thread part, the global part is determined by the shared global part;
   - the thread part is in the global part: read determinism needs it, since a threaded answer
     carries the new thread part;
   - the whole memory's rely gives `GRelS`, a preorder;
   - every lowered request keeps `SWf` (`Fits.wf_low`). For a request at `nil`, when the whole
     memory's invariant gives `SWf` and, at `nil`, `SWf` gives the whole memory's invariant, it is
     the whole memory's `wf_run` (`Lowering.wf_low_nil`).

Which requests are plain or threaded, and the split of the invariant into its shared clauses and
the rest (a joint invariant of the memory and the thread state, kept by the thread's accesses:
`KeepsJ`, `Thread`), are the language's.
-/

namespace FVM.Memory

/-! ## Lenses through lenses, and the split -/

/-- **A lens through a lens**: `L₂` on the component that `L₁` reaches (the memory in the
language state, then a part of the memory). -/
def Lens.comp {σ τ μ : Type} (L₁ : Lens σ τ) (L₂ : Lens τ μ) : Lens σ μ where
  get s := L₂.get (L₁.get s)
  set m s := L₁.set (L₂.set m (L₁.get s)) s
  get_set m s := by simp only [L₁.get_set, L₂.get_set]
  set_get s := by simp only [L₂.set_get, L₁.set_get]
  set_set m m' s := by simp only [L₁.get_set, L₂.set_set, L₁.set_set]

/-- **A state made of a shared part `η` and a thread part `τ`**: `join` puts a shared part on a
thread part, `shared` and `thread` take a state apart, and the three are inverse. -/
structure MemSplit (μ η τ : Type) where
  /-- the state made of a shared part and a thread part -/
  join : η → τ → μ
  /-- the shared part of a state -/
  shared : μ → η
  /-- the thread part of a state -/
  thread : μ → τ
  /-- a state is made of its two parts -/
  join_shared_thread : ∀ m, join (shared m) (thread m) = m
  /-- the shared part of a joined state is the one put in -/
  shared_join : ∀ h t, shared (join h t) = h
  /-- the thread part of a joined state is the one put in -/
  thread_join : ∀ h t, thread (join h t) = t

namespace MemSplit

variable {μ η τ : Type} (S : MemSplit μ η τ)

/-- The shared part of a state, as a lens. -/
def sharedL : Lens μ η where
  get := S.shared
  set h m := S.join h (S.thread m)
  get_set h m := S.shared_join h _
  set_get m := S.join_shared_thread m
  set_set h h' m := by simp only [S.thread_join]

/-- The thread part of a state, as a lens. -/
def threadL : Lens μ τ where
  get := S.thread
  set t m := S.join (S.shared m) t
  get_set t m := S.thread_join _ t
  set_get m := S.join_shared_thread m
  set_set t t' m := by simp only [S.shared_join]

/-- The shared part and the thread part are disjoint. -/
theorem disjoint : LensDisjoint S.sharedL S.threadL :=
  ⟨fun t _ => S.shared_join _ t, fun h _ => S.thread_join h _⟩

end MemSplit

/-! ## Lowered requests -/

/-- **A request lowered** to the whole memory, with requests `Op`: the whole memory's request
`op`, the thread part `part` it runs at, and how the answer over the shared part is made of that
request's answer and the new thread part (`ans`). -/
structure Low (Op : Type → Type) (τ β : Type) where
  /-- the whole memory's request's answer type -/
  α : Type
  /-- the whole memory's request -/
  op : Op α
  /-- the thread part the whole memory's request runs at -/
  part : τ
  /-- the answer over the shared part, from that request's answer and the new thread part -/
  ans : α → τ → β

/-- **A plain request**, at a fixed thread part `t` (in a lowering, usually its `nil`); its new
thread part is dropped. -/
abbrev Low.plain {Op : Type → Type} {τ α : Type} (t : τ) (o : Op α) : Low Op τ α :=
  ⟨α, o, t, fun v _ => v⟩

/-- **A threaded request**, at the thread's part `t`, answering the new one with its answer. -/
abbrev Low.thr {Op : Type → Type} {τ α : Type} (t : τ) (o : Op α) : Low Op τ (α × τ) :=
  ⟨α, o, t, fun v t' => (v, t')⟩

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {η τ Γs : Type} {HOp : Type → Type}

/-- Run a lowered request on a shared part: the shared part put on the request's thread part, the
result split into the answer (with the new thread part, for a threaded one) and the new shared
part. An error is the whole memory's. -/
def Low.run {β : Type} (S : MemSplit μ η τ) (l : Low Op τ β) (h : η) : Except Err (β × η) :=
  match MemModel.run l.op (S.join h l.part) with
  | .ok (v, m) => .ok (l.ans v (S.thread m), S.shared m)
  | .error e => .error e

/-- Inversion of a lowered run. -/
theorem Low.run_ok {β : Type} {S : MemSplit μ η τ} {l : Low Op τ β} {h h' : η} {v : β}
    (hr : l.run S h = .ok (v, h')) :
    ∃ v₀ m, MemModel.run l.op (S.join h l.part) = .ok (v₀, m) ∧ v = l.ans v₀ (S.thread m) ∧
      h' = S.shared m := by
  unfold Low.run at hr
  split at hr
  · rename_i v₀ m hm; cases hr; exact ⟨v₀, m, hm, rfl, rfl⟩
  · cases hr

/-- **A lowering**: each request of a family `HOp` over the shared part `η` of a split state `μ`
is a request of the whole memory at a thread part. -/
structure Lowering (μ η τ Γ Γs : Type) (Op HOp : Type → Type) where
  /-- the split of the whole memory's state -/
  split : MemSplit μ η τ
  /-- the thread part at which the new memory reads its cells, records, global part and invariant;
  plain requests usually run at it -/
  nil : τ
  /-- each request, lowered -/
  low : {β : Type} → HOp β → Low Op τ β
  /-- the shared part of a global part of the whole memory -/
  gsh : Γ → Γs
  /-- the shared invariant: the whole memory's invariant's clauses on the shared part (`Fits` asks
  that it read only the shared part and follow from the whole memory's invariant) -/
  SWf : μ → Prop
  /-- the new memory's rely, on the shared global part -/
  GRelS : Γs → Γs → Prop

namespace Lowering

variable (L : Lowering μ η τ Γ Γs Op HOp)

/-- **The memory over the shared part** (data): the lowered request run on the shared part put on
its thread part; the cells, the records, the global part and the invariant at the shared part put
on `nil`; the footprints of the lowered request at its thread part. -/
@[instance_reducible] def model : MemModel η Blk Loc Cell Info Γs HOp Err where
  blkOf := MemModel.blkOf (μ := μ)
  run o h := (L.low o).run L.split h
  init := L.split.shared (MemModel.init (μ := μ))
  cell? h := MemModel.cell? (L.split.join h L.nil)
  info? h := MemModel.info? (L.split.join h L.nil)
  glob h := L.gsh (MemModel.glob (L.split.join h L.nil))
  fp o h := MemModel.fp (L.low o).op (L.split.join h (L.low o).part)
  Wf h := L.SWf (L.split.join h L.nil)
  GRel := L.GRelS
  kind := MemModel.kind (μ := μ)

/-- **What the transfer of the laws asks of the lowering** (`lawful`, `readDet`, `coherent`), one
condition per field. -/
structure Fits : Prop where
  /-- the cells read only the shared part -/
  cell_join : ∀ h t t', MemModel.cell? (L.split.join h t) = MemModel.cell? (L.split.join h t')
  /-- the records read only the shared part -/
  info_join : ∀ h t t', MemModel.info? (L.split.join h t) = MemModel.info? (L.split.join h t')
  /-- the shared global part reads only the shared part -/
  gsh_join : ∀ h t t',
    L.gsh (MemModel.glob (L.split.join h t)) = L.gsh (MemModel.glob (L.split.join h t'))
  /-- at a fixed thread part, the global part is determined by the shared global part -/
  glob_join : ∀ h₁ h₂ t, L.gsh (MemModel.glob (L.split.join h₁ t)) =
      L.gsh (MemModel.glob (L.split.join h₂ t)) →
    MemModel.glob (L.split.join h₁ t) = MemModel.glob (L.split.join h₂ t)
  /-- the thread part is in the global part -/
  thread_glob : ∀ m₁ m₂ : μ, MemModel.glob m₁ = MemModel.glob m₂ →
    L.split.thread m₁ = L.split.thread m₂
  /-- the shared invariant reads only the shared part -/
  swf_join : ∀ h t t', L.SWf (L.split.join h t) → L.SWf (L.split.join h t')
  /-- the whole memory's invariant gives the shared invariant -/
  swf_of_wf : ∀ m : μ, MemModel.Wf m → L.SWf m
  /-- the whole memory's rely gives the new memory's rely -/
  grel : ∀ g g' : Γ, MemModel.GRel (μ := μ) g g' → L.GRelS (L.gsh g) (L.gsh g')
  /-- the new memory's rely is reflexive -/
  grelS_refl : ∀ g, L.GRelS g g
  /-- the new memory's rely is transitive -/
  grelS_trans : ∀ g₁ g₂ g₃, L.GRelS g₁ g₂ → L.GRelS g₂ g₃ → L.GRelS g₁ g₃
  /-- every lowered request keeps the shared invariant, at its thread part -/
  wf_low : ∀ {β : Type} (o : HOp β) (h : η) (m : μ) (v : (L.low o).α),
    L.SWf (L.split.join h (L.low o).part) →
    MemModel.run (L.low o).op (L.split.join h (L.low o).part) = .ok (v, m) → L.SWf m

/-- **A lowered request at `nil` keeps the shared invariant** when the whole memory's invariant
gives the shared one and, at `nil`, the shared one gives the whole memory's invariant: the whole
memory's `wf_run`. -/
theorem wf_low_nil [LawfulMemModel μ] (hswf : ∀ m : μ, MemModel.Wf m → L.SWf m)
    (hnil : ∀ h, L.SWf (L.split.join h L.nil) → MemModel.Wf (L.split.join h L.nil))
    {β : Type} (o : HOp β) (ho : (L.low o).part = L.nil) (h : η) (m : μ) (v : (L.low o).α)
    (hw : L.SWf (L.split.join h (L.low o).part))
    (hr : MemModel.run (L.low o).op (L.split.join h (L.low o).part) = .ok (v, m)) : L.SWf m := by
  rw [ho] at hw hr
  exact hswf _ (LawfulMemModel.wf_run _ _ _ _ (hnil h hw) hr)

end Lowering

/-! ## The whole memory's laws at an invariant -/

open MemModel in
/-- **The frame laws at an invariant `W`**: laws (2), (3) and (6) of `LawfulMemModel` with `W m`
in place of `Wf m`. -/
structure FrameLawsAt (W : μ → Prop) : Prop where
  /-- (2) at `W`: an existing cell outside the write footprint keeps its value -/
  unchanged : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc), W m →
    run o m = .ok (v, m') → ¬ (fp o m).wcells l → (cell? m l).isSome → cell? m' l = cell? m l
  /-- (3) at `W`: an existing record outside the write footprint keeps its value -/
  unchangedRec : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (b : Blk), W m →
    run o m = .ok (v, m') → ¬ (fp o m).wrecs b → (info? m b).isSome → info? m' b = info? m b
  /-- (6) at `W`: the global part moves only as the rely allows -/
  glob_rel : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β), W m → run o m = .ok (v, m') →
    GRel (μ := μ) (glob m) (glob m')

open MemModel in
/-- **Read determinism at an invariant `W`**: law (7) of `ReadDetMemModel` with `W` for `Wf`. -/
structure ReadDetAt (W : μ → Prop) : Prop where
  /-- (7) at `W`: read determinism -/
  readDet : ∀ {β : Type} (o : Op β) (m₁ m₂ : μ), W m₁ → W m₂ → glob m₁ = glob m₂ →
    (∀ l, (fp o m₁).reads l → cell? m₁ l = cell? m₂ l) →
    (∀ b, (fp o m₁).rrecs b → info? m₁ b = info? m₂ b) →
    fp o m₂ = fp o m₁ ∧ OutcomeAgree (fp o m₁) m₁ m₂ (run o m₁) (run o m₂)

open MemModel in
/-- **Coherence of the view at an invariant `W`**: laws (4) and (5) of `CoherentMemModel` with `W`
for `Wf`. -/
structure CoherentAt (W : μ → Prop) : Prop where
  /-- (4) at `W`: a cell is created only in a block whose record is written, or that had none -/
  create_covered : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc), W m →
    run o m = .ok (v, m') → cell? m l = none → (cell? m' l).isSome →
    (fp o m).wrecs (blkOf (μ := μ) l) ∨ info? m (blkOf (μ := μ) l) = none
  /-- (5) at `W`: a cell lies in a block that has a record -/
  cell_live : ∀ (m : μ) (l : Loc), W m → (cell? m l).isSome →
    (info? m (blkOf (μ := μ) l)).isSome

/-! ## The transfer of the laws -/

namespace Lowering

variable {L : Lowering μ η τ Γ Γs Op HOp}

theorem Fits.cell_shared (hL : L.Fits) (m : μ) (t : τ) :
    MemModel.cell? (L.split.join (L.split.shared m) t) = MemModel.cell? m := by
  rw [hL.cell_join _ t (L.split.thread m), L.split.join_shared_thread]

theorem Fits.info_shared (hL : L.Fits) (m : μ) (t : τ) :
    MemModel.info? (L.split.join (L.split.shared m) t) = MemModel.info? m := by
  rw [hL.info_join _ t (L.split.thread m), L.split.join_shared_thread]

theorem Fits.gsh_shared (hL : L.Fits) (m : μ) (t : τ) :
    L.gsh (MemModel.glob (L.split.join (L.split.shared m) t)) = L.gsh (MemModel.glob m) := by
  rw [hL.gsh_join _ t (L.split.thread m), L.split.join_shared_thread]

theorem Fits.swf_shared (hL : L.Fits) {m : μ} (t : τ) (hw : L.SWf m) :
    L.SWf (L.split.join (L.split.shared m) t) :=
  hL.swf_join _ (L.split.thread m) t (by rw [L.split.join_shared_thread]; exact hw)

/-- **The frame laws transfer** to the memory over the shared part. -/
theorem lawful [LawfulMemModel μ] (hL : L.Fits) (hF : FrameLawsAt (μ := μ) L.SWf) :
    @LawfulMemModel η Blk Loc Cell Info Γs HOp Err L.model := by
  letI : MemModel η Blk Loc Cell Info Γs HOp Err := L.model
  refine ⟨?_, ?_, ?_, ?_, ?_, hL.grelS_refl, hL.grelS_trans⟩
  · show L.SWf (L.split.join (L.split.shared (MemModel.init (μ := μ))) L.nil)
    exact hL.swf_shared _ (hL.swf_of_wf _ LawfulMemModel.wf_init)
  · intro β o h h' v hw hr
    have hr' : (L.low o).run L.split h = .ok (v, h') := hr
    obtain ⟨v₀, m, hm, -, rfl⟩ := Low.run_ok hr'
    exact hL.swf_shared _ (hL.wf_low o h m v₀ (hL.swf_join _ _ _ hw) hm)
  · intro β o h h' v l hw hr hl hs
    have hr' : (L.low o).run L.split h = .ok (v, h') := hr
    obtain ⟨v₀, m, hm, -, rfl⟩ := Low.run_ok hr'
    show MemModel.cell? (L.split.join (L.split.shared m) L.nil) l =
      MemModel.cell? (L.split.join h L.nil) l
    rw [hL.cell_shared, hL.cell_join h L.nil (L.low o).part]
    exact hF.unchanged _ _ _ _ l (hL.swf_join _ _ _ hw) hm hl
      (by rw [← hL.cell_join h L.nil]; exact hs)
  · intro β o h h' v b hw hr hb hs
    have hr' : (L.low o).run L.split h = .ok (v, h') := hr
    obtain ⟨v₀, m, hm, -, rfl⟩ := Low.run_ok hr'
    show MemModel.info? (L.split.join (L.split.shared m) L.nil) b =
      MemModel.info? (L.split.join h L.nil) b
    rw [hL.info_shared, hL.info_join h L.nil (L.low o).part]
    exact hF.unchangedRec _ _ _ _ b (hL.swf_join _ _ _ hw) hm hb
      (by rw [← hL.info_join h L.nil]; exact hs)
  · intro β o h h' v hw hr
    have hr' : (L.low o).run L.split h = .ok (v, h') := hr
    obtain ⟨v₀, m, hm, -, rfl⟩ := Low.run_ok hr'
    show L.GRelS (L.gsh (MemModel.glob (L.split.join h L.nil)))
      (L.gsh (MemModel.glob (L.split.join (L.split.shared m) L.nil)))
    rw [hL.gsh_shared, hL.gsh_join h L.nil (L.low o).part]
    exact hL.grel _ _ (hF.glob_rel _ _ _ _ (hL.swf_join _ _ _ hw) hm)

/-- **Read determinism transfers**: two shared parts with the same shared global part, at the same
thread part, have the same global part of the whole memory; the new thread parts are read off the
new global parts (`Fits.thread_glob`). -/
theorem readDet [LawfulMemModel μ] (hL : L.Fits) (hF : FrameLawsAt (μ := μ) L.SWf)
    (hR : ReadDetAt (μ := μ) L.SWf) :
    @ReadDetMemModel η Blk Loc Cell Info Γs HOp Err L.model (L.lawful hL hF) := by
  letI : MemModel η Blk Loc Cell Info Γs HOp Err := L.model
  haveI := L.lawful hL hF
  refine ⟨?_⟩
  intro β o h₁ h₂ hw₁ hw₂ hg hr hrr
  have hg' : MemModel.glob (L.split.join h₁ (L.low o).part) =
      MemModel.glob (L.split.join h₂ (L.low o).part) := by
    apply hL.glob_join
    rw [hL.gsh_join h₁ (L.low o).part L.nil, hL.gsh_join h₂ (L.low o).part L.nil]
    exact hg
  have hr' : ∀ l, (MemModel.fp (L.low o).op (L.split.join h₁ (L.low o).part)).reads l →
      MemModel.cell? (L.split.join h₁ (L.low o).part) l =
        MemModel.cell? (L.split.join h₂ (L.low o).part) l := by
    intro l hl
    rw [hL.cell_join h₁ _ L.nil, hL.cell_join h₂ _ L.nil]
    exact hr l hl
  have hrr' : ∀ b, (MemModel.fp (L.low o).op (L.split.join h₁ (L.low o).part)).rrecs b →
      MemModel.info? (L.split.join h₁ (L.low o).part) b =
        MemModel.info? (L.split.join h₂ (L.low o).part) b := by
    intro b hb
    rw [hL.info_join h₁ _ L.nil, hL.info_join h₂ _ L.nil]
    exact hrr b hb
  obtain ⟨hfp, hag⟩ := hR.readDet _ _ _ (hL.swf_join _ _ _ hw₁) (hL.swf_join _ _ _ hw₂) hg' hr' hrr'
  refine ⟨hfp, ?_⟩
  show MemModel.OutcomeAgree _ h₁ h₂ ((L.low o).run L.split h₁) ((L.low o).run L.split h₂)
  unfold Low.run
  revert hag
  cases MemModel.run (L.low o).op (L.split.join h₁ (L.low o).part) with
  | error e₁ =>
    cases MemModel.run (L.low o).op (L.split.join h₂ (L.low o).part) with
    | error e₂ => exact id
    | ok r => intro h; cases h
  | ok r₁ =>
    obtain ⟨v₁, m₁⟩ := r₁
    cases MemModel.run (L.low o).op (L.split.join h₂ (L.low o).part) with
    | error e => intro h; cases h
    | ok r₂ =>
      obtain ⟨v₂, m₂⟩ := r₂
      rintro ⟨rfl, he⟩
      refine ⟨by rw [hL.thread_glob _ _ he.glob], ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show L.gsh (MemModel.glob (L.split.join (L.split.shared m₁) L.nil)) =
          L.gsh (MemModel.glob (L.split.join (L.split.shared m₂) L.nil))
        rw [hL.gsh_shared, hL.gsh_shared, he.glob]
      · intro l hl
        show MemModel.cell? (L.split.join (L.split.shared m₁) L.nil) l =
          MemModel.cell? (L.split.join (L.split.shared m₂) L.nil) l
        rw [hL.cell_shared, hL.cell_shared]
        exact he.wcells l hl
      · intro b hb
        show MemModel.info? (L.split.join (L.split.shared m₁) L.nil) b =
          MemModel.info? (L.split.join (L.split.shared m₂) L.nil) b
        rw [hL.info_shared, hL.info_shared]
        exact he.wrecs b hb
      · intro l hl₁ hl₂
        have hl₁' : MemModel.cell? (L.split.join h₁ L.nil) l = none := hl₁
        have hl₂' : (MemModel.cell? (L.split.join (L.split.shared m₁) L.nil) l).isSome := hl₂
        rw [hL.cell_join h₁ L.nil (L.low o).part] at hl₁'
        rw [hL.cell_shared] at hl₂'
        obtain ⟨hn, hv⟩ := he.created l hl₁' hl₂'
        show MemModel.cell? (L.split.join h₂ L.nil) l = none ∧
          MemModel.cell? (L.split.join (L.split.shared m₂) L.nil) l =
            MemModel.cell? (L.split.join (L.split.shared m₁) L.nil) l
        rw [hL.cell_join h₂ L.nil (L.low o).part, hL.cell_shared, hL.cell_shared]
        exact ⟨hn, hv⟩
      · intro b hb₁ hb₂
        have hb₁' : MemModel.info? (L.split.join h₁ L.nil) b = none := hb₁
        have hb₂' : (MemModel.info? (L.split.join (L.split.shared m₁) L.nil) b).isSome := hb₂
        rw [hL.info_join h₁ L.nil (L.low o).part] at hb₁'
        rw [hL.info_shared] at hb₂'
        obtain ⟨hn, hv⟩ := he.createdRec b hb₁' hb₂'
        show MemModel.info? (L.split.join h₂ L.nil) b = none ∧
          MemModel.info? (L.split.join (L.split.shared m₂) L.nil) b =
            MemModel.info? (L.split.join (L.split.shared m₁) L.nil) b
        rw [hL.info_join h₂ L.nil (L.low o).part, hL.info_shared, hL.info_shared]
        exact ⟨hn, hv⟩

/-- **Coherence of the view transfers**. -/
theorem coherent (hL : L.Fits) (hC : CoherentAt (μ := μ) L.SWf) :
    @CoherentMemModel η Blk Loc Cell Info Γs HOp Err L.model := by
  letI : MemModel η Blk Loc Cell Info Γs HOp Err := L.model
  refine ⟨?_, ?_⟩
  · intro β o h h' v l hw hr h₁ h₂
    have hr' : (L.low o).run L.split h = .ok (v, h') := hr
    obtain ⟨v₀, m, hm, -, rfl⟩ := Low.run_ok hr'
    have h₁' : MemModel.cell? (L.split.join h L.nil) l = none := h₁
    have h₂' : (MemModel.cell? (L.split.join (L.split.shared m) L.nil) l).isSome := h₂
    rw [hL.cell_join h L.nil (L.low o).part] at h₁'
    rw [hL.cell_shared] at h₂'
    have hc := hC.create_covered _ _ _ _ l (hL.swf_join _ _ _ hw) hm h₁' h₂'
    rw [hL.info_join h (L.low o).part L.nil] at hc
    exact hc
  · intro h l hw hc
    exact hC.cell_live _ l hw hc

end Lowering

end FVM.Memory

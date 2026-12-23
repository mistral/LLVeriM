import FVM.Core.Memory.ErrKind

/-!
# The memory interface: data in `MemModel`, laws in three `Prop`-valued type classes

The interface of the memory layer and its laws (docs: memory layer, "Memory models"; memory
layer, "The laws"). This module holds:

1. The type class of data `MemModel`: an operation signature `Op` with a deterministic
   state-passing handler `run` (every choice is a decoded argument of `Op`; docs: memory layer,
   "Operations and the handler"), an initial state `init`, the observers `cell?`, `info?` (the
   record of a block, what can be owned of it apart from its cells) and `glob` (the global part),
   state-dependent footprints `fp`, the
   model's invariant `Wf`, the rely `GRel` on the global part and an error classifier
   `kind : Err → ErrKind` (`FVM/Core/Memory/ErrKind.lean`).
2. The laws, numbered (1) to (7) in the fields' docstrings, split by use:
   - `LawfulMemModel`, the frame laws: `wf_init` (the invariant is inhabited, so `Wf` itself is
     not always false), `wf_run`, `unchanged` (cells), `unchangedRec` (records), `glob_rel`, and
     `GRel` a preorder. Frame preservation, guarded locality from a specification at every state
     (`LocalG.of_spec`), the rules for requests, what unknown code keeps of the model, the facts
     that settled reads keep their values (`settled_run`, `settled_steps`, `readSettled_steps`)
     and the over-approximate frame property (`ox_frame`, `ox_frame_at`) need only this type
     class; the other rules of the program logic need no law.
   - `ReadDetMemModel`, read determinism (strengthened: it also fixes errors, the new values on the
     write footprint, the created cells and records and the new global part), with
     `ReadDetMemModel.readDet_symm` and `readDet_error`. `transport`, `LocalG.of_rep` and the
     observations of the context (`frame_outcome_kept`) need it.
   - `CoherentMemModel`, the coherence of the view: `cell_live` (a cell lies in a block that has a
     record) and `create_covered` (a cell is created only under a written or absent record), with
     the law `fresh` derived (`CoherentMemModel.fresh`). No theorem of the program logic uses it;
     it gives facts on the context (`frame_none_of_no_record`, `frame_created_cell`).
3. Facts that help an instance prove `readDet`, generic in the type class: the empty footprint
   `Footprint.empty`; agreeing effects of steps that change nothing (`EffectAgree.of_id`), or whose
   first keeps every cell and record under a footprint that writes nothing
   (`EffectAgree.of_sameView`); `EffectAgree.of_pre` (`EffectAgree` reads its start states only
   through their cells and which records exist); `not_created`, no cell is created by a step that
   keeps which cells exist.
4. The laws are satisfiable non-vacuously: the toy model of `FVM/Tests/Core/Memory/Toy.lean` is an
   instance of all three type classes (`Toy.lawful`, `Toy.readDet`, `Toy.coherent`).

The laws constrain only what `cell?`, `info?` and `glob` expose, and the global part is never
owned: read determinism compares only states with the same `glob`, and an observation of the
context (`frame_outcome_kept`) survives only steps that keep it. Both weaken as `glob` grows, and
read determinism is vacuous when `glob` is injective: with no cells, no records, `glob := id`, the
invariant `True` and the rely that admits every move, every handler satisfies the laws of all
three type classes (`FVM/Tests/Core/Memory/Model.lean`, `allGlobal_lawful`, `allGlobal_readDet`,
`allGlobal_coherent`). An instance keeps in `glob` as little as it can; it may still keep there
what it could put in a cell or a record, such as a count of blocks from which each allocation takes
the new block's number, which no part of the program then has to own, so that an allocation may
have an empty footprint (docs: memory layer, "What the laws cannot see").

**Credits.** The rely `GRel`, a relation that bounds how the other steps may move a shared part of
the state, comes from rely-guarantee reasoning (Jones, 1983). Read determinism as a semantic
condition, the effect of an operation fixed by what it reads, follows Benton et al. (2006) and
Banerjee, Naumann and Nikouei (2018) (docs: credits, "The memory layer").
-/

namespace FVM.Memory

/-- What a request reads and writes, at cells and at block records. Creation is not a separate
field: in a coherent model a created cell lies in a block whose record is written or did not exist
(`create_covered`); a created record needs no field, since the frame law on records,
`unchangedRec`, constrains only existing records, and read determinism fixes the created cells and
records whatever the footprint (`EffectAgree.created`, `EffectAgree.createdRec`). -/
structure Footprint (Blk Loc : Type) where
  /-- cells whose value the operation may read -/
  reads : Loc → Prop
  /-- cells the operation may write (change, or remove) -/
  wcells : Loc → Prop
  /-- records the operation may read -/
  rrecs : Blk → Prop
  /-- records the operation may write (change, or remove) -/
  wrecs : Blk → Prop

/-- The empty footprint: the request reads and writes no cell and no record (an allocation that
reads where the new block goes off the global part, a request that fails before reading
anything). -/
def Footprint.empty {Blk Loc : Type} : Footprint Blk Loc :=
  ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

/-- **A memory model** (data). `μ` is the memory state; `Loc` the cells, grouped into blocks
`Blk` by `blkOf`; `Cell` a cell's content and `Info` a block's record, what can be owned of a block
apart from its cells; `Γ` the global part (never owned, only constrained). `Op β` holds the
requests that answer a `β`, and `run` is the deterministic, state-passing handler. -/
class MemModel (μ : Type) (Blk Loc Cell Info Γ : outParam Type) (Op : outParam (Type → Type))
    (Err : outParam Type) where
  /-- the block of a cell; write `blkOf (μ := μ)` -/
  blkOf : Loc → Blk
  /-- the handler; oracle answers are arguments of `Op`, never read from `μ` -/
  run : {β : Type} → Op β → μ → Except Err (β × μ)
  /-- an initial state (`wf_init`: it satisfies the invariant) -/
  init : μ
  /-- a cell's content, `none` if there is no such cell -/
  cell? : μ → Loc → Option Cell
  /-- a block's record, `none` if there is no such record -/
  info? : μ → Blk → Option Info
  /-- the global part: never owned, only constrained by `GRel`. Read determinism and the
  observations of the context (`frame_outcome_kept`) hold relative to it, so they weaken as it
  grows, and read determinism is vacuous when it is injective: keep in it as little as possible. -/
  glob : μ → Γ
  /-- the footprint of a request at a state -/
  fp : {β : Type} → Op β → μ → Footprint Blk Loc
  /-- the model's invariant, which every successful request keeps (`wf_run`) -/
  Wf : μ → Prop
  /-- the rely on the global part: how a successful request may move it (`glob_rel`; a preorder,
  `grel_refl`, `grel_trans`). It does not mention `μ`: write `GRel (μ := μ)`. -/
  GRel : Γ → Γ → Prop
  /-- the error classifier; write `kind (μ := μ)` -/
  kind : Err → ErrKind

namespace MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- What two runs of the same request from `m₁` and `m₂` (to `m₁'` and `m₂'`) agree on, given
the footprint `f`: the new global part, the new values on the written cells and records, and the
cells and records the first run creates (created by the second too, with the same value). -/
structure EffectAgree (f : Footprint Blk Loc) (m₁ m₁' m₂ m₂' : μ) : Prop where
  /-- the same new global part -/
  glob : glob m₁' = glob m₂'
  /-- the same new value, or absence, on every written cell -/
  wcells : ∀ l, f.wcells l → cell? m₁' l = cell? m₂' l
  /-- the same new value, or absence, on every written record -/
  wrecs : ∀ b, f.wrecs b → info? m₁' b = info? m₂' b
  /-- a cell the first run creates is created by the second too, with the same value -/
  created : ∀ l, cell? m₁ l = none → (cell? m₁' l).isSome →
    cell? m₂ l = none ∧ cell? m₂' l = cell? m₁' l
  /-- a record the first run creates is created by the second too, with the same value -/
  createdRec : ∀ b, info? m₁ b = none → (info? m₁' b).isSome →
    info? m₂ b = none ∧ info? m₂' b = info? m₁' b

/-- Two responses of the same request agree: the same error, or the same answer with agreeing
effects (`EffectAgree`). -/
def OutcomeAgree {β : Type} (f : Footprint Blk Loc) (m₁ m₂ : μ) :
    Except Err (β × μ) → Except Err (β × μ) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (v₁, m₁'), .ok (v₂, m₂') => v₁ = v₂ ∧ EffectAgree f m₁ m₁' m₂ m₂'
  | _, _ => False

/-- A request that leaves the state unchanged on both sides has agreeing effects as soon as the
two states agree on the global part and on its write footprint. -/
theorem EffectAgree.of_id {f : Footprint Blk Loc} {m₁ m₂ : μ}
    (hg : MemModel.glob m₁ = MemModel.glob m₂)
    (hw : ∀ l, f.wcells l → cell? m₁ l = cell? m₂ l)
    (hwr : ∀ b, f.wrecs b → info? m₁ b = info? m₂ b) : EffectAgree f m₁ m₁ m₂ m₂ where
  glob := hg
  wcells := hw
  wrecs := hwr
  created l h₁ h₂ := by rw [h₁] at h₂; cases h₂
  createdRec b h₁ h₂ := by rw [h₁] at h₂; cases h₂

/-- Two steps whose first keeps every cell and record and which write nothing (the footprint
names no written cell or record) have agreeing effects as soon as their new global parts are
equal: there is nothing written to compare and nothing created. -/
theorem EffectAgree.of_sameView {f : Footprint Blk Loc} {m₁ m₂ m₁' m₂' : μ}
    (hc₁ : cell? m₁' = cell? m₁) (hi₁ : info? m₁' = info? m₁)
    (hg : MemModel.glob m₁' = MemModel.glob m₂')
    (hwc : ∀ l, ¬ f.wcells l) (hwr : ∀ b, ¬ f.wrecs b) : EffectAgree f m₁ m₁' m₂ m₂' where
  glob := hg
  wcells l hl := (hwc l hl).elim
  wrecs b hb := (hwr b hb).elim
  created l h₁ h₂ := by rw [hc₁, h₁] at h₂; cases h₂
  createdRec b h₁ h₂ := by rw [hi₁, h₁] at h₂; cases h₂

/-- **`EffectAgree` reads its start states only through their cells and which records exist**:
it carries over from start states `a₁`, `a₂` to start states `m₁`, `m₂` with the same cells and
the same existing records (the end states are unchanged). -/
theorem EffectAgree.of_pre {f : Footprint Blk Loc} {m₁ m₂ a₁ a₂ m₁' m₂' : μ}
    (h : EffectAgree f a₁ m₁' a₂ m₂') (hc₁ : cell? a₁ = cell? m₁) (hc₂ : cell? a₂ = cell? m₂)
    (hi₁ : ∀ b, (info? a₁ b).isSome = (info? m₁ b).isSome)
    (hi₂ : ∀ b, (info? a₂ b).isSome = (info? m₂ b).isSome) : EffectAgree f m₁ m₁' m₂ m₂' where
  glob := h.glob
  wcells := h.wcells
  wrecs := h.wrecs
  created l h₁ h₂ := by
    obtain ⟨h₃, h₄⟩ := h.created l (by rw [hc₁]; exact h₁) h₂
    exact ⟨by rw [← hc₂]; exact h₃, h₄⟩
  createdRec b h₁ h₂ := by
    have none_of : ∀ {x y : Option Info}, x.isSome = y.isSome → y = none → x = none := by
      intro x y he hy; cases x <;> cases y <;> simp_all
    obtain ⟨h₃, h₄⟩ := h.createdRec b (none_of (hi₁ b) h₁) h₂
    exact ⟨none_of (hi₂ b).symm h₃, h₄⟩

/-- **A step that keeps which cells exist creates none**: a cell absent before is absent after
(the created-cell clauses of `EffectAgree` and `create_covered` are then vacuous). -/
theorem not_created {m m' : μ} (hd : ∀ l, (cell? m' l).isSome = (cell? m l).isSome) {l : Loc}
    (h₁ : cell? m l = none) (h₂ : (cell? m' l).isSome) : False := by
  rw [hd, h₁] at h₂; cases h₂

end MemModel

open MemModel in
/-- **The frame laws** (laws (1), (2), (3), (6) and the rely's preorder, plus inhabitation).
Every per-step law assumes `Wf m` and `run o m = .ok (v, m')`. Frame preservation, guarded
locality from a specification at every state (`LocalG.of_spec`), the rules for requests
(`LTripleBare.memOp`, `LTriple.memOp`, `memOpF`, `ofSpec`, `memOpK`, `memOpT`), what unknown code
keeps of the model (`ViaRun.keeps_inv`, `ViaRun.rely_inv`, `ViaRunOk.rely`, `ViaRunOk.keepsJ`,
`ViaRunOk.keepsT`, `ViaRunT.keepsJ`; not `ViaRunOk.keepsI`), the facts that settled reads keep
their values (`settled_run`, `settled_steps`, `readSettled_steps`) and the over-approximate frame
property (`ox_frame`, `ox_frame_at`) need this type class; the other rules of the program logic
need no law (docs: memory layer, "The laws"). -/
class LawfulMemModel (μ : Type) {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    [MemModel μ Blk Loc Cell Info Γ Op Err] : Prop where
  /-- the initial state satisfies the invariant (so the invariant is inhabited) -/
  wf_init : Wf (init : μ)
  /-- (1) the invariant is preserved -/
  wf_run : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β), Wf m → run o m = .ok (v, m') → Wf m'
  /-- (2) an existing cell outside the write footprint keeps its value (so it persists) -/
  unchanged : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc), Wf m →
    run o m = .ok (v, m') → ¬ (fp o m).wcells l → (cell? m l).isSome → cell? m' l = cell? m l
  /-- (3) an existing record outside the write footprint keeps its value -/
  unchangedRec : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (b : Blk), Wf m →
    run o m = .ok (v, m') → ¬ (fp o m).wrecs b → (info? m b).isSome → info? m' b = info? m b
  /-- (6) the global part moves only as the rely allows -/
  glob_rel : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β), Wf m → run o m = .ok (v, m') →
    GRel (μ := μ) (glob m) (glob m')
  /-- the rely is reflexive -/
  grel_refl : ∀ g : Γ, GRel (μ := μ) g g
  /-- the rely is transitive -/
  grel_trans : ∀ g₁ g₂ g₃ : Γ, GRel (μ := μ) g₁ g₂ → GRel (μ := μ) g₂ g₃ →
    GRel (μ := μ) g₁ g₃

open MemModel in
/-- **Read determinism** (law (7)), errors included: two invariant states with the same global
part that agree on the read footprint (cells and records) of `m₁` have the same footprint and
agreeing responses. Needed by `transport`, `LocalG.of_rep` and the observations of the context
(`frame_outcome_kept`: what the context knows of a request's response); not by frame preservation,
`LocalG.of_spec` or the rules of the program logic. Its cost to an instance: a decision about
absent items (where a new item goes, whether an access is in bounds) must be an argument of the
request, or be read from `glob` or from a cell or record in the read footprint, and created
contents must be determined. Its strength depends on `glob`: it relates only states with the same
global part, so it weakens as `glob` grows, and when `glob` is injective it relates each state
only to itself and holds for every handler. -/
class ReadDetMemModel (μ : Type) {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    [MemModel μ Blk Loc Cell Info Γ Op Err] [LawfulMemModel μ] : Prop where
  /-- (7) read determinism -/
  readDet : ∀ {β : Type} (o : Op β) (m₁ m₂ : μ), Wf m₁ → Wf m₂ → glob m₁ = glob m₂ →
    (∀ l, (fp o m₁).reads l → cell? m₁ l = cell? m₂ l) →
    (∀ b, (fp o m₁).rrecs b → info? m₁ b = info? m₂ b) →
    fp o m₂ = fp o m₁ ∧ OutcomeAgree (fp o m₁) m₁ m₂ (run o m₁) (run o m₂)

open MemModel in
/-- **Coherence of the view** (laws (4) and (5)): cells lie in blocks that have a record (a
record says that the block exists, whatever its state, not that it may be accessed), and a cell is
created only in a block whose record is written or did not exist. Used by no theorem of the program
logic; it gives facts on the context (`frame_none_of_no_record`, `frame_created_cell`) and
`fresh`. -/
class CoherentMemModel (μ : Type) {Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
    [MemModel μ Blk Loc Cell Info Γ Op Err] : Prop where
  /-- (4) a cell is created only in a block whose record is written, or in a block that had no
  record -/
  create_covered : ∀ {β : Type} (o : Op β) (m m' : μ) (v : β) (l : Loc), Wf m →
    run o m = .ok (v, m') → cell? m l = none → (cell? m' l).isSome →
    (fp o m).wrecs (blkOf (μ := μ) l) ∨ info? m (blkOf (μ := μ) l) = none
  /-- (5) a cell lies in a block that has a record -/
  cell_live : ∀ (m : μ) (l : Loc), Wf m → (cell? m l).isSome →
    (info? m (blkOf (μ := μ) l)).isSome

namespace CoherentMemModel

open MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] [CoherentMemModel μ]

/-- **`fresh`**: a block with no record has no cells (`cell_live` at the start state); in
particular a block whose record a request creates had none. The proof uses only `Wf m` and the
missing record: the step hypotheses keep the statement in the form of a law on a step. -/
theorem fresh {β : Type} (o : Op β) (m m' : μ) (v : β) (b : Blk) (hwf : Wf m)
    (_h : run o m = .ok (v, m')) (hb : info? m b = none) (_hb' : (info? m' b).isSome) :
    ∀ l, blkOf (μ := μ) l = b → cell? m l = none := by
  intro l hl
  cases hc : cell? m l with
  | none => rfl
  | some x =>
    have := cell_live m l hwf (by simp [hc])
    rw [hl, hb] at this
    simp at this

end CoherentMemModel

namespace ReadDetMemModel

open MemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] [LawfulMemModel μ] [ReadDetMemModel μ]

/-- `readDet` is symmetric: its hypotheses, read from `m₂`, hold as well. -/
theorem readDet_symm {β : Type} (o : Op β) (m₁ m₂ : μ) (h₁ : Wf m₁) (h₂ : Wf m₂)
    (hg : glob m₁ = glob m₂) (hr : ∀ l, (fp o m₁).reads l → cell? m₁ l = cell? m₂ l)
    (hrr : ∀ b, (fp o m₁).rrecs b → info? m₁ b = info? m₂ b) :
    fp o m₁ = fp o m₂ ∧ OutcomeAgree (fp o m₂) m₂ m₁ (run o m₂) (run o m₁) := by
  have hfp := (readDet o m₁ m₂ h₁ h₂ hg hr hrr).1
  refine readDet o m₂ m₁ h₂ h₁ hg.symm ?_ ?_
  · intro l hl; rw [hfp] at hl; exact (hr l hl).symm
  · intro b hb; rw [hfp] at hb; exact (hrr b hb).symm

/-- Errors are determined by the read footprint and the global part. -/
theorem readDet_error {β : Type} (o : Op β) (m₁ m₂ : μ) (h₁ : Wf m₁) (h₂ : Wf m₂)
    (hg : glob m₁ = glob m₂) (hr : ∀ l, (fp o m₁).reads l → cell? m₁ l = cell? m₂ l)
    (hrr : ∀ b, (fp o m₁).rrecs b → info? m₁ b = info? m₂ b) (e : Err)
    (he : run o m₁ = .error e) : run o m₂ = .error e := by
  have h := (readDet o m₁ m₂ h₁ h₂ hg hr hrr).2
  rw [he] at h
  revert h
  cases run o m₂ with
  | error e' => intro h; simp only [OutcomeAgree] at h; rw [h]
  | ok r => intro h; obtain ⟨_, _⟩ := r; simp [OutcomeAgree] at h

end ReadDetMemModel

end FVM.Memory

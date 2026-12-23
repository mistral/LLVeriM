import FVM.Core.Memory.Model

/-!
# The product of two memory models

Two memory models over states `μ₁` and `μ₂` make one over `μ₁ × μ₂` (docs: memory products,
"The product model"): its blocks, cells, contents, records and errors are the sums of the two
models', its global part is the pair of theirs, and a request is a request of either model, which
runs on its own component and keeps the other. Every law holds of the product when it holds of
both models, so a language that keeps a second state beside its memory reasons about both with
one program logic. Provisional: a release may change it without an alias (CONTRIBUTING, "Stability
tiers").

* `Product.Op`: the requests of the product. `Footprint.inl`, `Footprint.inr`: a footprint of one
  model seen in the product, which names nothing of the other.
* `MemModel.prod`: the product. It is not an instance everywhere, since a language may give its
  own model to a pair of states: `open scoped FVM.Memory.Product` makes it one, with its laws.
  The simp lemmas `prod_run_inl`, `prod_cell_inl` and their companions read it back.
* The laws, instances under the same scope: `Product.lawful` (the frame laws), `Product.readDet`
  (read determinism) and `Product.coherent` (coherence of the view).

No choice in the product decides a verdict: each error keeps its model's kind
(`MemModel.prod`'s `kind` is `Sum.elim` of the two classifiers), and the rely constrains each
component by its own model's rely.

**Credits.** A memory made of two separate memories, each owned and framed apart, follows the
disjoint union of heaps in separation logic (O'Hearn, Reynolds and Yang, 2001) (docs: credits,
"The memory layer").
-/

namespace FVM.Memory

open MemModel

namespace Product

/-- **The requests of a product**: a request of either model, answering the same type. -/
inductive Op (Op₁ Op₂ : Type → Type) (β : Type) where
  /-- a request of the first model -/
  | inl (o : Op₁ β)
  /-- a request of the second model -/
  | inr (o : Op₂ β)

/-- A response of one component, put back into the pair: the new component goes in place by
`put`, and an error is injected by `ι`. -/
def respond {μ ν β Err Err' : Type} (r : Except Err (β × μ)) (put : μ → ν) (ι : Err → Err') :
    Except Err' (β × ν) :=
  match r with
  | .ok (v, m) => .ok (v, put m)
  | .error e => .error (ι e)

theorem respond_eq_ok {μ ν β Err Err' : Type} {r : Except Err (β × μ)} {put : μ → ν}
    {ι : Err → Err'} {v : β} {n : ν} (h : respond r put ι = .ok (v, n)) :
    ∃ m, r = .ok (v, m) ∧ n = put m := by
  unfold respond at h
  split at h
  · cases h; exact ⟨_, rfl, rfl⟩
  · cases h

end Product

variable {Blk₁ Loc₁ Blk₂ Loc₂ : Type}

/-- A footprint of the first model seen in the product: the same cells and records of the first
model, nothing of the second. -/
def Footprint.inl (f : Footprint Blk₁ Loc₁) : Footprint (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) where
  reads := Sum.elim f.reads fun _ => False
  wcells := Sum.elim f.wcells fun _ => False
  rrecs := Sum.elim f.rrecs fun _ => False
  wrecs := Sum.elim f.wrecs fun _ => False

/-- A footprint of the second model seen in the product: the same cells and records of the second
model, nothing of the first. -/
def Footprint.inr (f : Footprint Blk₂ Loc₂) : Footprint (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) where
  reads := Sum.elim (fun _ => False) f.reads
  wcells := Sum.elim (fun _ => False) f.wcells
  rrecs := Sum.elim (fun _ => False) f.rrecs
  wrecs := Sum.elim (fun _ => False) f.wrecs

variable {μ₁ μ₂ Cell₁ Cell₂ Info₁ Info₂ Γ₁ Γ₂ : Type} {Op₁ Op₂ : Type → Type} {Err₁ Err₂ : Type}
  [MemModel μ₁ Blk₁ Loc₁ Cell₁ Info₁ Γ₁ Op₁ Err₁] [MemModel μ₂ Blk₂ Loc₂ Cell₂ Info₂ Γ₂ Op₂ Err₂]

/-- **The product of two memory models**, over the pair of their states: blocks, cells, contents,
records and errors are the sums, the global part is the pair, a request of either model runs on
its own component and keeps the other, the invariant and the rely hold componentwise, and each
error keeps its model's kind. Not an instance everywhere: `open scoped FVM.Memory.Product` makes
it one (docs: memory products, "The product model"). -/
@[instance_reducible] def MemModel.prod :
    MemModel (μ₁ × μ₂) (Blk₁ ⊕ Blk₂) (Loc₁ ⊕ Loc₂) (Cell₁ ⊕ Cell₂) (Info₁ ⊕ Info₂) (Γ₁ × Γ₂)
      (Product.Op Op₁ Op₂) (Err₁ ⊕ Err₂) where
  blkOf := Sum.map (blkOf (μ := μ₁)) (blkOf (μ := μ₂))
  run
    | .inl o, m => Product.respond (run o m.1) (fun m₁ => (m₁, m.2)) Sum.inl
    | .inr o, m => Product.respond (run o m.2) (fun m₂ => (m.1, m₂)) Sum.inr
  init := (init, init)
  cell? m := Sum.elim (fun l => (cell? m.1 l).map Sum.inl) (fun l => (cell? m.2 l).map Sum.inr)
  info? m := Sum.elim (fun b => (info? m.1 b).map Sum.inl) (fun b => (info? m.2 b).map Sum.inr)
  glob m := (glob m.1, glob m.2)
  fp
    | .inl o, m => Footprint.inl (fp o m.1)
    | .inr o, m => Footprint.inr (fp o m.2)
  Wf m := Wf m.1 ∧ Wf m.2
  GRel g g' := GRel (μ := μ₁) g.1 g'.1 ∧ GRel (μ := μ₂) g.2 g'.2
  kind := Sum.elim (kind (μ := μ₁)) (kind (μ := μ₂))

namespace Product

attribute [scoped instance] MemModel.prod

variable {β : Type}

@[simp] theorem prod_run_inl (o : Op₁ β) (m : μ₁ × μ₂) :
    run (Op.inl (Op₂ := Op₂) o) m = respond (run o m.1) (fun m₁ => (m₁, m.2)) Sum.inl := rfl

@[simp] theorem prod_run_inr (o : Op₂ β) (m : μ₁ × μ₂) :
    run (Op.inr (Op₁ := Op₁) o) m = respond (run o m.2) (fun m₂ => (m.1, m₂)) Sum.inr := rfl

@[simp] theorem prod_cell_inl (m : μ₁ × μ₂) (l : Loc₁) :
    cell? m (Sum.inl l : Loc₁ ⊕ Loc₂) = (cell? m.1 l).map Sum.inl := rfl

@[simp] theorem prod_cell_inr (m : μ₁ × μ₂) (l : Loc₂) :
    cell? m (Sum.inr l : Loc₁ ⊕ Loc₂) = (cell? m.2 l).map Sum.inr := rfl

@[simp] theorem prod_info_inl (m : μ₁ × μ₂) (b : Blk₁) :
    info? m (Sum.inl b : Blk₁ ⊕ Blk₂) = (info? m.1 b).map Sum.inl := rfl

@[simp] theorem prod_info_inr (m : μ₁ × μ₂) (b : Blk₂) :
    info? m (Sum.inr b : Blk₁ ⊕ Blk₂) = (info? m.2 b).map Sum.inr := rfl

@[simp] theorem prod_glob (m : μ₁ × μ₂) : glob m = (glob m.1, glob m.2) := rfl

@[simp] theorem prod_wf (m : μ₁ × μ₂) : Wf m ↔ Wf m.1 ∧ Wf m.2 := Iff.rfl

@[simp] theorem prod_fp_inl (o : Op₁ β) (m : μ₁ × μ₂) :
    fp (Op.inl (Op₂ := Op₂) o) m = Footprint.inl (fp o m.1) := rfl

@[simp] theorem prod_fp_inr (o : Op₂ β) (m : μ₁ × μ₂) :
    fp (Op.inr (Op₁ := Op₁) o) m = Footprint.inr (fp o m.2) := rfl

/-- A successful request of the first model ran on the first component and kept the second. -/
theorem run_inl_ok {o : Op₁ β} {m m' : μ₁ × μ₂} {v : β}
    (h : run (Op.inl (Op₂ := Op₂) o) m = .ok (v, m')) : run o m.1 = .ok (v, m'.1) ∧ m'.2 = m.2 := by
  obtain ⟨m₁, h₁, rfl⟩ := respond_eq_ok h
  exact ⟨h₁, rfl⟩

/-- A successful request of the second model ran on the second component and kept the first. -/
theorem run_inr_ok {o : Op₂ β} {m m' : μ₁ × μ₂} {v : β}
    (h : run (Op.inr (Op₁ := Op₁) o) m = .ok (v, m')) : run o m.2 = .ok (v, m'.2) ∧ m'.1 = m.1 := by
  obtain ⟨m₂, h₂, rfl⟩ := respond_eq_ok h
  exact ⟨h₂, rfl⟩

/-- **The frame laws of the product**, from those of both models. -/
scoped instance lawful [LawfulMemModel μ₁] [LawfulMemModel μ₂] : LawfulMemModel (μ₁ × μ₂) where
  wf_init := ⟨LawfulMemModel.wf_init, LawfulMemModel.wf_init⟩
  wf_run o m m' v hwf h := by
    cases o with
    | inl o =>
      obtain ⟨h₁, h₂⟩ := run_inl_ok h
      exact ⟨LawfulMemModel.wf_run o _ _ _ hwf.1 h₁, h₂ ▸ hwf.2⟩
    | inr o =>
      obtain ⟨h₂, h₁⟩ := run_inr_ok h
      exact ⟨h₁ ▸ hwf.1, LawfulMemModel.wf_run o _ _ _ hwf.2 h₂⟩
  unchanged o m m' v l hwf h hl hs := by
    cases o with
    | inl o =>
      obtain ⟨h₁, h₂⟩ := run_inl_ok h
      cases l with
      | inl l =>
        simp only [prod_cell_inl, Option.isSome_map] at hs ⊢
        rw [LawfulMemModel.unchanged o _ _ _ l hwf.1 h₁ hl hs]
      | inr l => simp only [prod_cell_inr, h₂]
    | inr o =>
      obtain ⟨h₂, h₁⟩ := run_inr_ok h
      cases l with
      | inl l => simp only [prod_cell_inl, h₁]
      | inr l =>
        simp only [prod_cell_inr, Option.isSome_map] at hs ⊢
        rw [LawfulMemModel.unchanged o _ _ _ l hwf.2 h₂ hl hs]
  unchangedRec o m m' v b hwf h hb hs := by
    cases o with
    | inl o =>
      obtain ⟨h₁, h₂⟩ := run_inl_ok h
      cases b with
      | inl b =>
        simp only [prod_info_inl, Option.isSome_map] at hs ⊢
        rw [LawfulMemModel.unchangedRec o _ _ _ b hwf.1 h₁ hb hs]
      | inr b => simp only [prod_info_inr, h₂]
    | inr o =>
      obtain ⟨h₂, h₁⟩ := run_inr_ok h
      cases b with
      | inl b => simp only [prod_info_inl, h₁]
      | inr b =>
        simp only [prod_info_inr, Option.isSome_map] at hs ⊢
        rw [LawfulMemModel.unchangedRec o _ _ _ b hwf.2 h₂ hb hs]
  glob_rel o m m' v hwf h := by
    cases o with
    | inl o =>
      obtain ⟨h₁, h₂⟩ := run_inl_ok h
      refine ⟨LawfulMemModel.glob_rel o _ _ _ hwf.1 h₁, ?_⟩
      show GRel (μ := μ₂) (glob m.2) (glob m'.2)
      rw [h₂]; exact LawfulMemModel.grel_refl _
    | inr o =>
      obtain ⟨h₂, h₁⟩ := run_inr_ok h
      refine ⟨?_, LawfulMemModel.glob_rel o _ _ _ hwf.2 h₂⟩
      show GRel (μ := μ₁) (glob m.1) (glob m'.1)
      rw [h₁]; exact LawfulMemModel.grel_refl _
  grel_refl g := ⟨LawfulMemModel.grel_refl _, LawfulMemModel.grel_refl _⟩
  grel_trans _ _ _ h h' :=
    ⟨LawfulMemModel.grel_trans _ _ _ h.1 h'.1, LawfulMemModel.grel_trans _ _ _ h.2 h'.2⟩

/-- `Option.map Sum.inl` loses nothing: equal images have equal sources. -/
theorem map_inl_inj {α γ : Type} {x y : Option α} (h : x.map (Sum.inl (β := γ)) = y.map Sum.inl) :
    x = y := by
  cases x <;> cases y <;> simp_all

/-- `Option.map Sum.inr` loses nothing: equal images have equal sources. -/
theorem map_inr_inj {α γ : Type} {x y : Option α} (h : x.map (Sum.inr (α := γ)) = y.map Sum.inr) :
    x = y := by
  cases x <;> cases y <;> simp_all

/-- **Read determinism of the product**, from that of both models. -/
scoped instance readDet [LawfulMemModel μ₁] [LawfulMemModel μ₂] [ReadDetMemModel μ₁]
    [ReadDetMemModel μ₂] : ReadDetMemModel (μ₁ × μ₂) where
  readDet o m n hm hn hg hr hrr := by
    have hg₁ : glob m.1 = glob n.1 := congrArg Prod.fst hg
    have hg₂ : glob m.2 = glob n.2 := congrArg Prod.snd hg
    cases o with
    | inl o =>
      have hr₁ : ∀ l, (fp o m.1).reads l → cell? m.1 l = cell? n.1 l :=
        fun l hl => map_inl_inj (hr (.inl l) hl)
      have hrr₁ : ∀ b, (fp o m.1).rrecs b → info? m.1 b = info? n.1 b :=
        fun b hb => map_inl_inj (hrr (.inl b) hb)
      obtain ⟨hf, ha⟩ := ReadDetMemModel.readDet o m.1 n.1 hm.1 hn.1 hg₁ hr₁ hrr₁
      refine ⟨by simp only [prod_fp_inl, hf], ?_⟩
      simp only [prod_run_inl, prod_fp_inl]
      revert ha
      cases run o m.1 with
      | error e =>
        cases run o n.1 with
        | error e' => intro ha; simp only [OutcomeAgree] at ha; simp [respond, OutcomeAgree, ha]
        | ok p => intro ha; simp [OutcomeAgree] at ha
      | ok p =>
        obtain ⟨v, m₁⟩ := p
        cases run o n.1 with
        | error e' => intro ha; simp [OutcomeAgree] at ha
        | ok q =>
          obtain ⟨w, n₁⟩ := q
          rintro ⟨rfl, he⟩
          refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
          · show (glob m₁, glob m.2) = (glob n₁, glob n.2)
            rw [he.glob, hg₂]
          · rintro (l | l) hl
            · exact congrArg (Option.map Sum.inl) (he.wcells l hl)
            · exact hl.elim
          · rintro (b | b) hb
            · exact congrArg (Option.map Sum.inl) (he.wrecs b hb)
            · exact hb.elim
          · rintro (l | l) h₁ h₂
            · simp only [prod_cell_inl, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂ ⊢
              obtain ⟨h₃, h₄⟩ := he.created l h₁ h₂
              exact ⟨h₃, by rw [h₄]⟩
            · simp only [prod_cell_inr, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
              rw [h₁] at h₂; cases h₂
          · rintro (b | b) h₁ h₂
            · simp only [prod_info_inl, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂ ⊢
              obtain ⟨h₃, h₄⟩ := he.createdRec b h₁ h₂
              exact ⟨h₃, by rw [h₄]⟩
            · simp only [prod_info_inr, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
              rw [h₁] at h₂; cases h₂
    | inr o =>
      have hr₂ : ∀ l, (fp o m.2).reads l → cell? m.2 l = cell? n.2 l :=
        fun l hl => map_inr_inj (hr (.inr l) hl)
      have hrr₂ : ∀ b, (fp o m.2).rrecs b → info? m.2 b = info? n.2 b :=
        fun b hb => map_inr_inj (hrr (.inr b) hb)
      obtain ⟨hf, ha⟩ := ReadDetMemModel.readDet o m.2 n.2 hm.2 hn.2 hg₂ hr₂ hrr₂
      refine ⟨by simp only [prod_fp_inr, hf], ?_⟩
      simp only [prod_run_inr, prod_fp_inr]
      revert ha
      cases run o m.2 with
      | error e =>
        cases run o n.2 with
        | error e' => intro ha; simp only [OutcomeAgree] at ha; simp [respond, OutcomeAgree, ha]
        | ok p => intro ha; simp [OutcomeAgree] at ha
      | ok p =>
        obtain ⟨v, m₂⟩ := p
        cases run o n.2 with
        | error e' => intro ha; simp [OutcomeAgree] at ha
        | ok q =>
          obtain ⟨w, n₂⟩ := q
          rintro ⟨rfl, he⟩
          refine ⟨rfl, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
          · show (glob m.1, glob m₂) = (glob n.1, glob n₂)
            rw [he.glob, hg₁]
          · rintro (l | l) hl
            · exact hl.elim
            · exact congrArg (Option.map Sum.inr) (he.wcells l hl)
          · rintro (b | b) hb
            · exact hb.elim
            · exact congrArg (Option.map Sum.inr) (he.wrecs b hb)
          · rintro (l | l) h₁ h₂
            · simp only [prod_cell_inl, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
              rw [h₁] at h₂; cases h₂
            · simp only [prod_cell_inr, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂ ⊢
              obtain ⟨h₃, h₄⟩ := he.created l h₁ h₂
              exact ⟨h₃, by rw [h₄]⟩
          · rintro (b | b) h₁ h₂
            · simp only [prod_info_inl, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
              rw [h₁] at h₂; cases h₂
            · simp only [prod_info_inr, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂ ⊢
              obtain ⟨h₃, h₄⟩ := he.createdRec b h₁ h₂
              exact ⟨h₃, by rw [h₄]⟩

/-- **Coherence of the product's view**, from that of both models. -/
scoped instance coherent [CoherentMemModel μ₁] [CoherentMemModel μ₂] :
    CoherentMemModel (μ₁ × μ₂) where
  create_covered o m m' v l hwf h h₁ h₂ := by
    cases o with
    | inl o =>
      obtain ⟨hr, hk⟩ := run_inl_ok h
      cases l with
      | inl l =>
        simp only [prod_cell_inl, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
        rcases CoherentMemModel.create_covered o _ _ _ l hwf.1 hr h₁ h₂ with hw | hn
        · exact .inl hw
        · exact .inr (by simp [MemModel.blkOf, hn])
      | inr l =>
        simp only [prod_cell_inr, Option.map_eq_none_iff, Option.isSome_map, hk] at h₁ h₂
        rw [h₁] at h₂; cases h₂
    | inr o =>
      obtain ⟨hr, hk⟩ := run_inr_ok h
      cases l with
      | inl l =>
        simp only [prod_cell_inl, Option.map_eq_none_iff, Option.isSome_map, hk] at h₁ h₂
        rw [h₁] at h₂; cases h₂
      | inr l =>
        simp only [prod_cell_inr, Option.map_eq_none_iff, Option.isSome_map] at h₁ h₂
        rcases CoherentMemModel.create_covered o _ _ _ l hwf.2 hr h₁ h₂ with hw | hn
        · exact .inl hw
        · exact .inr (by simp [MemModel.blkOf, hn])
  cell_live m l hwf h := by
    cases l with
    | inl l =>
      simp only [prod_cell_inl, Option.isSome_map] at h
      simpa [MemModel.blkOf] using CoherentMemModel.cell_live m.1 l hwf.1 h
    | inr l =>
      simp only [prod_cell_inr, Option.isSome_map] at h
      simpa [MemModel.blkOf] using CoherentMemModel.cell_live m.2 l hwf.2 h

end Product

end FVM.Memory

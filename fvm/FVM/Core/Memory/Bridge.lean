import FVM.Core.Memory.Sep

/-!
# From the memory laws to frame preservation and guarded locality

The bridge from the interface's laws to the separation logic (docs: memory layer, "From the laws
to locality"). Every hypothesis and conclusion about an owned part of a state is stated through the
view's parts, `InView c b m` and `ViewPart r m` (`Sep`). Over any memory model, by the type class
that each result needs:

1. **Frame preservation** (`LawfulMemModel`, from `unchanged` and `unchangedRec` alone; docs:
   memory layer, "Frame preservation"). `frame_preservation_w`: if the owned part `b` holds in
   full every *existing* item the request writes and `c` is its context, `c` composes with the new
   owned part `b.after m m'` to the new view. `frame_after_join_w` and `frame_after_join` are the
   general forms (`after` distributes over a composition inside the view); `frame_preservation` is
   the corollary for the strict coverage `Covers`. Reads need no coverage here. With
   `CoherentMemModel`, the context owns nothing in a block that has no record
   (`frame_none_of_no_record`), nor, when the owned part covers the footprint, the record of a
   block in which a successful request creates a cell (`frame_created_cell`).
2. **Guarded locality** `LocalG` (per request: a guard and a modifies relation on the global
   part, and the failures it admits; docs: memory layer, "Guarded locality"): `LocalG.of_spec_w`
   (write coverage at existing items; frame preservation only), `LocalG.of_spec` (its corollary
   with `Covers`), `LocalG.run_ok` (using a `LocalG` without failures). **The toy's
   `store_localG` (`FVM/Tests/Core/Memory/Bridge.lean`) is the template** for an instance's request:
   `apply LocalG.of_spec`, then prove `SpecAt`.
3. **Read determinism** (`ReadDetMemModel`; docs: memory layer, "Read determinism and
   transport"): `transport`, two states with the same global part containing the same owned part
   `b` that covers the footprint (reads included) at one of them have the same footprint, the same
   error or answer, the same new global part and new owned part; `LocalG.of_rep` (a spec at one
   representative state per global part and owned part); `frame_outcome_kept` (an observation of
   the context, a request whose footprint the context covers, keeps its response, as the context
   sees it, across a successful request that the owned part covers and that keeps `glob`). Read
   coverage is needed here only (the toy's `transport_needs_reads`).
4. **The induced action and its frame property** (docs: memory layer, "The induced action").
   `Induced μ o g r` is the set of responses of `o` over the invariant states with global part `g`
   whose view contains `r`: `ok` with the new global part and owned part, `err`, or `miss` when `r`
   does not cover the footprint there. `ox_frame` (`LawfulMemModel` only): for `r = c · b`, every
   response of `r` is a response of `b` with `c` composed back, or `b` misses: the
   over-approximate frame property of an action, on the derived view; `ox_frame_at` is its form at
   one state.
   `induced_det` (`ReadDetMemModel`, and the frame laws through `transport`): the induced action is
   deterministic; `ox_frame_covering` combines both into the sharp form. These use the strict
   coverage (reads included), so `miss` is stricter than failing to be `LocalG`. `frame_property`
   packages the two ingredients (frame preservation for the context, transport for the
   response).

**Footprints that name absent items** (docs: memory layer, "Footprints that name absent items").
No law forbids a footprint to name an absent item, but such an item can never be covered: an owned
part of the view holds only existing items (`Res.cell_of_join`, `Res.info_of_join`). At a state
where the footprint names an absent item there is no `Covers`, hence no `SpecAt`; the induced
action misses there, and `transport`, `LocalG.of_rep` and `frame_outcome_kept` do not apply.
`frame_preservation_w` and `LocalG.of_spec_w` ask for write coverage at existing items only and
are unaffected. Naming only existing items is a convention for instances, which keeps strict
coverage possible at every state. The toy's `load` and `store` do not follow it: they name their
cell also where it is absent, where they are undefined behaviour and no spec is wanted.

**What is derived.** Over every instance of the interface at once, the frame property of a
request on the derived view of fractional permissions (the whole memory, owned in full) is
*derived* from footprint laws on a total, deterministic handler with an unowned global part,
instead of being assumed for each action; and, from read determinism, the response seen from an
owned part covering the footprint is independent of the context, relative to the global part, so
a spec at one representative state is a guarded local action at every state
(`LocalG.of_rep`). A
block with no cells is still owned through its record, an item with a permission, so no invariant
has to exclude empty blocks (the toy's `alloc_localG 0`, `free_localG _ 0`).

**Credits.** Local actions and their frame property come from Yang and O'Hearn (2002), and are
assumed for each action in Abstract Separation Logic (Calcagno, O'Hearn and Yang, 2007), in Views
(Dinsdale-Young et al., 2013) and in the compositional symbolic execution of Lööw et al. (2025):
`ox_frame` states the latter's over-approximate frame property, with its responses `ok`, `err`
and `miss`, on the derived view. Determinism constancy comes from Raza and Gardner (2009);
`transport` states it relative to the global part. The proof of frame preservation follows the
pattern of CompCert's `Separation.v`, made generic (docs: credits, "The memory layer").
-/

namespace FVM.Memory

open MemModel LawfulMemModel ReadDetMemModel CoherentMemModel

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-! ## Definitions -/

variable (μ) in
/-- **Guarded locality of one request.** From any invariant state whose global part satisfies
the guard `G` and whose view is a context `c` composed with an owned part satisfying `pre`, the
request fails with an error that `fails` admits, or succeeds; then the global part moves as `G'`
says, and the same context composes with a new owned part satisfying `post`. -/
def LocalG {β : Type} (o : Op β) (G : Γ → Prop) (pre : MProp Blk Loc Cell Info)
    (post : β → MProp Blk Loc Cell Info) (G' : β → Γ → Γ → Prop) (fails : Err → Prop) : Prop :=
  ∀ (m : μ) b c, Wf m → G (glob m) → InView c b m → pre b →
    match run o m with
    | .ok (v, m') => G' v (glob m) (glob m') ∧ ∃ b', post v b' ∧ InView c b' m'
    | .error e => fails e

variable (μ) in
/-- **A request's spec at one state and one owned part**: `b` covers the footprint, and the
response is an error that `fails` admits, or an answer whose global move satisfies `G'` and whose
new owned part `b.after m m'` satisfies `post`. -/
def SpecAt {β : Type} (o : Op β) (post : β → MProp Blk Loc Cell Info) (G' : β → Γ → Γ → Prop)
    (fails : Err → Prop) (m : μ) (b : Res Blk Loc Cell Info) : Prop :=
  Covers b (fp o m) ∧
    match run o m with
    | .ok (v, m') => G' v (glob m) (glob m') ∧ post v (b.after m m')
    | .error e => fails e

/-- Two responses agree as seen from the owned part `b`: the same error, or the same answer, the
same new global part and the same new owned part. -/
def OwnedOutcome {β : Type} (b : Res Blk Loc Cell Info) (m₁ m₂ : μ) :
    Except Err (β × μ) → Except Err (β × μ) → Prop
  | .error e₁, .error e₂ => e₁ = e₂
  | .ok (v₁, m₁'), .ok (v₂, m₂') =>
    v₁ = v₂ ∧ glob m₁' = glob m₂' ∧ b.after m₁ m₁' = b.after m₂ m₂'
  | _, _ => False

/-- **Using a `LocalG` that admits no failure**: at a state satisfying its guard and
precondition, the request succeeds, the global part moves as `G'` says, and the same context
composes with a new owned part satisfying the post. -/
theorem LocalG.run_ok {β : Type} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {m : μ}
    {b c : Res Blk Loc Cell Info} (h : LocalG μ o G pre post G' (fun _ => False)) (hwf : Wf m)
    (hG : G (glob m)) (hj : InView c b m) (hpre : pre b) :
    ∃ v m', run o m = .ok (v, m') ∧ G' v (glob m) (glob m') ∧
      ∃ b', post v b' ∧ InView c b' m' := by
  have := h m b c hwf hG hj hpre
  revert this
  cases hr : run o m with
  | error e => exact fun h => h.elim
  | ok r => obtain ⟨v, m'⟩ := r; exact fun h => ⟨v, m', rfl, h⟩

/-- Responses of the induced action on a global part and an owned part, and its `miss`. -/
inductive IOut (β Γ Err R : Type) where
  /-- the request answers `v`, with the new global part `g` and the new owned part `r` -/
  | ok (v : β) (g : Γ) (r : R)
  /-- the request fails with `e` -/
  | err (e : Err)
  /-- the owned part does not cover the request's footprint, so it cannot tell the response -/
  | miss

/-- `m` realises the owned part `r` at global part `g`: an invariant state with that global part
whose view contains `r`. -/
def Realises (g : Γ) (r : Res Blk Loc Cell Info) (m : μ) : Prop :=
  Wf m ∧ glob m = g ∧ ViewPart r m

variable (μ) in
/-- **The induced action** of `o` on `(g, r)`: its responses over the states realising `r` at `g`:
`miss` where `r` does not cover the footprint, otherwise the error, or the answer with the new
global part and the new owned part `r.after m m'`. Coverage here is the strict `Covers` (reads
included), which `induced_det` needs; `LocalG` needs only write coverage
(`LocalG.of_spec_w`), so a request can be `LocalG` on an owned part on which its induced action
misses (the toy's `load_local_but_miss`, `FVM/Tests/Core/Memory/Bridge.lean`). -/
def Induced {β : Type} (o : Op β) (g : Γ) (r : Res Blk Loc Cell Info) :
    IOut β Γ Err (Res Blk Loc Cell Info) → Prop
  | .miss => ∃ m : μ, Realises g r m ∧ ¬ Covers r (fp o m)
  | .err e => ∃ m : μ, Realises g r m ∧ Covers r (fp o m) ∧ run o m = .error e
  | .ok v g' r' => ∃ m m' : μ, Realises g r m ∧ Covers r (fp o m) ∧ run o m = .ok (v, m') ∧
      glob m' = g' ∧ r' = r.after m m'

/-- A state realising `c · b` realises `b`. -/
theorem Realises.of_join {g : Γ} {b c r : Res Blk Loc Cell Info} {m : μ} (hR : Realises g r m)
    (hj : Res.Join c b r) : Realises g b m :=
  ⟨hR.1, hR.2.1, ViewPart.of_join hj.comm hR.2.2⟩

/-! ## Facts on the context (coherence of the view) -/

section Coherent

variable [CoherentMemModel μ]

/-- The context owns nothing in a block without a record: neither the record nor a cell
(`cell_live`). In particular nothing in a block that a request creates. -/
theorem frame_none_of_no_record {m : μ} {b c : Res Blk Loc Cell Info} (hwf : Wf m)
    (hj : InView c b m) {k : Blk} (hk : info? m k = none) :
    c.recs k = none ∧ ∀ l, blkOf (μ := μ) l = k → c.cells l = none := by
  refine ⟨Frag.frame_none_of_absent hj.2 hk, fun l hl => Frag.frame_none_of_absent hj.1 ?_⟩
  cases hc : cell? m l with
  | none => rfl
  | some x =>
    have := cell_live m l hwf (by rw [hc]; rfl)
    rw [hl, hk] at this; cases this

/-- When the owned part covers the footprint, the context does not own the record of a block in
which a successful request creates a cell (`create_covered`): either the owned part holds that
record in full, or it did not exist. -/
theorem frame_created_cell {β : Type} {o : Op β} {m m' : μ} {v : β}
    {b c : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o m = .ok (v, m'))
    (hj : InView c b m) (hcov : Covers b (fp o m)) {l : Loc}
    (hl : cell? m l = none) (hl' : (cell? m' l).isSome) : c.recs (blkOf (μ := μ) l) = none := by
  rcases create_covered o m m' v l hwf h hl hl' with hw | hn
  · exact Frag.frame_none_of_full hj.2 (hcov.wrecs _ hw)
  · exact Frag.frame_none_of_absent hj.2 hn

end Coherent

variable [LawfulMemModel μ]

/-! ## Frame preservation -/

/-- **`after` distributes over a composition inside the view** (frame preservation, general
form): if `r = c · b` is part of the view of `m` and `b` holds in full every existing item the
request writes, then after a success `r.after = c · b.after`. Uses `unchanged` and
`unchangedRec` only. -/
theorem frame_after_join_w {β : Type} {o : Op β} {m m' : μ} {v : β}
    {b c r d : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o m = .ok (v, m'))
    (hj : Res.Join c b r) (hr : InView d r m)
    (hw : ∀ l, (fp o m).wcells l → (cell? m l).isSome → Full (b.cells l))
    (hwr : ∀ k, (fp o m).wrecs k → (info? m k).isSome → Full (b.recs k)) :
    Res.Join c (b.after m m') (r.after m m') :=
  ⟨Frag.join_after_join (W := fun l => (fp o m).wcells l ∧ (cell? m l).isSome) hj.1 hr.1
      (fun l hl => hw l hl.1 hl.2)
      (fun l hn hs => unchanged o m m' v l hwf h (fun hW => hn ⟨hW, hs⟩) hs),
   Frag.join_after_join (W := fun k => (fp o m).wrecs k ∧ (info? m k).isSome) hj.2 hr.2
      (fun k hk => hwr k hk.1 hk.2)
      (fun k hn hs => unchangedRec o m m' v k hwf h (fun hW => hn ⟨hW, hs⟩) hs)⟩

/-- `frame_after_join_w` with the strict coverage. -/
theorem frame_after_join {β : Type} {o : Op β} {m m' : μ} {v : β}
    {b c r d : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o m = .ok (v, m'))
    (hj : Res.Join c b r) (hr : InView d r m) (hcov : Covers b (fp o m)) :
    Res.Join c (b.after m m') (r.after m m') :=
  frame_after_join_w hwf h hj hr (fun l hl _ => hcov.wcells l hl) (fun k hk _ => hcov.wrecs k hk)

/-- **Frame preservation with write coverage only, at existing items only.** Reads need no
coverage for frame preservation. -/
theorem frame_preservation_w {β : Type} {o : Op β} {m m' : μ} {v : β}
    {b c : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o m = .ok (v, m'))
    (hj : InView c b m)
    (hw : ∀ l, (fp o m).wcells l → (cell? m l).isSome → Full (b.cells l))
    (hwr : ∀ k, (fp o m).wrecs k → (info? m k).isSome → Full (b.recs k)) :
    InView c (b.after m m') m' := by
  have := frame_after_join_w (r := view m) (d := Res.emp) hwf h hj
    (Res.Join.emp_left_iff.2 rfl) hw hwr
  rwa [Res.after_view] at this

/-- **Frame preservation.** A request whose footprint the owned part `b` covers leaves any
context `c` intact: `c` composes with the new owned part to the new view. Uses `unchanged` and
`unchangedRec` only; the corollary of `frame_preservation_w` for the strict coverage. -/
theorem frame_preservation {β : Type} {o : Op β} {m m' : μ} {v : β}
    {b c : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o m = .ok (v, m'))
    (hj : InView c b m) (hcov : Covers b (fp o m)) :
    InView c (b.after m m') m' :=
  frame_preservation_w hwf h hj (fun l hl _ => hcov.wcells l hl) (fun k hk _ => hcov.wrecs k hk)

/-! ## Guarded locality from an owned-part spec -/

/-- **Guarded locality with write coverage only**: a request is `LocalG` when, at every
invariant state that contains an owned part satisfying `pre` under the guard, the owned part holds
in full every existing item the request writes, and the response is an error that `fails` admits
or satisfies `G'` and `post` on the new owned part. Through frame preservation only. -/
theorem LocalG.of_spec_w {β : Type} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    (hspec : ∀ (m : μ) b c, Wf m → G (glob m) → InView c b m → pre b →
      (∀ l, (fp o m).wcells l → (cell? m l).isSome → Full (b.cells l)) ∧
      (∀ k, (fp o m).wrecs k → (info? m k).isSome → Full (b.recs k)) ∧
      match run o m with
      | .ok (v, m') => G' v (glob m) (glob m') ∧ post v (b.after m m')
      | .error e => fails e) :
    LocalG μ o G pre post G' fails := by
  intro m b c hwf hG hj hpre
  obtain ⟨hw, hwr, hs⟩ := hspec m b c hwf hG hj hpre
  revert hs
  cases hr : run o m with
  | error e => exact id
  | ok r =>
    obtain ⟨v, m'⟩ := r
    rintro ⟨hG', hpost⟩
    exact ⟨hG', _, hpost, frame_preservation_w hwf hr hj hw hwr⟩

/-- **Guarded locality, spec at every state.** A request is `LocalG` when, at every invariant
state that contains an owned part satisfying `pre` under the guard, its spec `SpecAt` holds.
Through frame preservation only (no `readDet`); the corollary of `LocalG.of_spec_w` for the
strict coverage. The usual way for an instance to prove a request's `LocalG`: one `apply`. -/
theorem LocalG.of_spec {β : Type} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    (hspec : ∀ (m : μ) b c, Wf m → G (glob m) → InView c b m → pre b →
      SpecAt μ o post G' fails m b) :
    LocalG μ o G pre post G' fails :=
  LocalG.of_spec_w fun m b c hwf hG hj hpre =>
    have ⟨hcov, hs⟩ := hspec m b c hwf hG hj hpre
    ⟨fun l hl _ => hcov.wcells l hl, fun k hk _ => hcov.wrecs k hk, hs⟩

/-! ## The induced action: its over-approximate frame property -/

/-- **The over-approximate frame property of the induced action**, on the derived view (credited
in the module doc): for `r = c · b`, every response of `r` at `g` is either a `miss` of `b`, or
the same response of `b` with the part `c` composed back: the same error, or the same answer and
global part with `r' = c · b'`. Uses the frame laws only (`frame_after_join`,
`Covers.of_join`). `miss` is with the strict coverage (reads included). The `miss` disjunct is
existential over realisations; `ox_frame_at` is the per-state form, and `ox_frame_covering` the
sharp form when `b` covers somewhere (with `readDet`). -/
theorem ox_frame {β : Type} (o : Op β) {g : Γ} {b c r : Res Blk Loc Cell Info}
    (hj : Res.Join c b r) {out : IOut β Γ Err (Res Blk Loc Cell Info)}
    (h : Induced μ o g r out) :
    Induced μ o g b .miss ∨
      match out with
      | .ok v g' r' => ∃ b', Induced μ o g b (.ok v g' b') ∧ Res.Join c b' r'
      | .err e => Induced μ o g b (.err e)
      | .miss => False := by
  cases out with
  | ok v g' r' =>
    obtain ⟨m, m', hR, -, hrun, hg', rfl⟩ := h
    by_cases hb : Covers b (fp o m)
    · obtain ⟨hwf, hgm, d, hd⟩ := hR
      exact .inr ⟨b.after m m', ⟨m, m', Realises.of_join ⟨hwf, hgm, d, hd⟩ hj, hb, hrun, hg',
        rfl⟩, frame_after_join hwf hrun hj hd hb⟩
    · exact .inl ⟨m, hR.of_join hj, hb⟩
  | err e =>
    obtain ⟨m, hR, -, hrun⟩ := h
    by_cases hb : Covers b (fp o m)
    · exact .inr ⟨m, hR.of_join hj, hb, hrun⟩
    · exact .inl ⟨m, hR.of_join hj, hb⟩
  | miss =>
    obtain ⟨m, hR, hn⟩ := h
    exact .inl ⟨m, hR.of_join hj, fun hb => hn (Covers.of_join hj hb)⟩

/-- **The over-approximate frame property, per state**: at a state `m` realising `r = c · b`,
`m` realises `b`, and either `b` misses at `m`, or `r` covers the footprint at `m` too and a
success at `m` composes the part `c` with `b`'s new owned part into `r`'s
(`r.after m m' = c · b.after m m'`). An error at `m` is the same for both, the request and the
state being the same, so the statement leaves errors out. Frame laws only. -/
theorem ox_frame_at {β : Type} (o : Op β) {g : Γ} {b c r : Res Blk Loc Cell Info} {m : μ}
    (hj : Res.Join c b r) (hR : Realises g r m) :
    Realises g b m ∧ (¬ Covers b (fp o m) ∨ (Covers r (fp o m) ∧
      ∀ v m', run o m = .ok (v, m') → Res.Join c (b.after m m') (r.after m m'))) := by
  refine ⟨hR.of_join hj, ?_⟩
  by_cases hb : Covers b (fp o m)
  · obtain ⟨hwf, -, d, hd⟩ := hR
    exact .inr ⟨Covers.of_join hj hb, fun v m' hrun => frame_after_join hwf hrun hj hd hb⟩
  · exact .inl hb

section ReadDet

variable [ReadDetMemModel μ]

/-! ## Transport: where `readDet` is used -/

/-- **Transport.** Two invariant states with the same global part, containing the same owned part
`b` which covers the request's footprint at the first, have the same footprint (so `b` covers it
at the second too) and agreeing responses as seen from `b`. This is the only use of `readDet`; it
needs both directions of the created-cell clause (`readDet_symm`). -/
theorem transport {β : Type} (o : Op β) {m₁ m₂ : μ} {b c₁ c₂ : Res Blk Loc Cell Info}
    (h₁ : Wf m₁) (h₂ : Wf m₂) (hg : glob m₁ = glob m₂) (hj₁ : InView c₁ b m₁)
    (hj₂ : InView c₂ b m₂) (hcov : Covers b (fp o m₁)) :
    fp o m₂ = fp o m₁ ∧ OwnedOutcome b m₁ m₂ (run o m₁) (run o m₂) := by
  -- the owned part fixes the values on the read footprint
  have hr : ∀ l, (fp o m₁).reads l → cell? m₁ l = cell? m₂ l := by
    intro l hl
    have hs := hcov.reads l hl
    cases hb : b.cells l with
    | none => rw [hb] at hs; cases hs
    | some e => obtain ⟨p, x⟩ := e; rw [Res.cell_of_join hj₁ hb, Res.cell_of_join hj₂ hb]
  have hrr : ∀ k, (fp o m₁).rrecs k → info? m₁ k = info? m₂ k := by
    intro k hk
    have hs := hcov.rrecs k hk
    cases hb : b.recs k with
    | none => rw [hb] at hs; cases hs
    | some e => obtain ⟨p, x⟩ := e; rw [Res.info_of_join hj₁ hb, Res.info_of_join hj₂ hb]
  obtain ⟨hfp, hout⟩ := readDet o m₁ m₂ h₁ h₂ hg hr hrr
  have hout' := (readDet_symm o m₁ m₂ h₁ h₂ hg hr hrr).2
  refine ⟨hfp, ?_⟩
  revert hout hout'
  cases hrun₁ : run o m₁ with
  | error e₁ =>
    cases run o m₂ with
    | error e₂ => exact fun h _ => h
    | ok r => obtain ⟨_, _⟩ := r; exact fun h _ => h.elim
  | ok r₁ =>
    obtain ⟨v₁, m₁'⟩ := r₁
    cases hrun₂ : run o m₂ with
    | error e₂ => exact fun h _ => h.elim
    | ok r₂ =>
      obtain ⟨v₂, m₂'⟩ := r₂
      rintro ⟨hv, he⟩ ⟨-, he'⟩
      refine ⟨hv, he.glob, ?_⟩
      have hw₂ : ∀ l, ¬ (fp o m₁).wcells l → ¬ (fp o m₂).wcells l := fun l h => hfp ▸ h
      have hwr₂ : ∀ k, ¬ (fp o m₁).wrecs k → ¬ (fp o m₂).wrecs k := fun k h => hfp ▸ h
      have hcells := Frag.after_congr (a := b.cells) (W := (fp o m₁).wcells)
        (fun _ _ _ ha => Res.cell_of_join hj₁ ha) (fun _ _ _ ha => Res.cell_of_join hj₂ ha)
        (fun l hw hs => unchanged o m₁ m₁' v₁ l h₁ hrun₁ hw hs)
        (fun l hw hs => unchanged o m₂ m₂' v₂ l h₂ hrun₂ (hw₂ l hw) hs)
        he.wcells he.created he'.created
      have hrecs := Frag.after_congr (a := b.recs) (W := (fp o m₁).wrecs)
        (fun _ _ _ ha => Res.info_of_join hj₁ ha) (fun _ _ _ ha => Res.info_of_join hj₂ ha)
        (fun k hw hs => unchangedRec o m₁ m₁' v₁ k h₁ hrun₁ hw hs)
        (fun k hw hs => unchangedRec o m₂ m₂' v₂ k h₂ hrun₂ (hwr₂ k hw) hs)
        he.wrecs he.createdRec he'.createdRec
      simp only [Res.after, hcells, hrecs]

/-- **The two ingredients of a per-action frame property** (frame preservation with transport).
If the owned part `b` covers the footprint at `m = c · b`: (i) a success composes the same context
`c` with the new owned part `b.after m m'`; (ii) the response seen from `b` (error, or answer, new
global part and new owned part) is the same in every invariant state with the same global part
containing `b`, whatever its context. The composed form, on the induced action, is `ox_frame` (with
`induced_det`). -/
theorem frame_property {β : Type} (o : Op β) {m : μ} {b c : Res Blk Loc Cell Info} (hwf : Wf m)
    (hj : InView c b m) (hcov : Covers b (fp o m)) :
    (∀ v m', run o m = .ok (v, m') → InView c (b.after m m') m') ∧
    (∀ (m₂ : μ) (c₂ : Res Blk Loc Cell Info), Wf m₂ → glob m₂ = glob m →
      InView c₂ b m₂ → OwnedOutcome b m m₂ (run o m) (run o m₂)) :=
  ⟨fun _ _ h => frame_preservation hwf h hj hcov,
    fun _ _ hwf₂ hg hj₂ => (transport o hwf hwf₂ hg.symm hj hj₂ hcov).2⟩

/-- **Guarded locality, spec at one representative state.** It suffices that, for each global
part `g` satisfying the guard and owned part `b` satisfying `pre` that occur together in some
invariant state, the spec holds at one invariant state with global part `g` containing `b` (chosen
by the instance, such as a canonical small state). Through `transport`, hence `readDet`: the
response depends only on the global part and the owned part. -/
theorem LocalG.of_rep {β : Type} {o : Op β} {G : Γ → Prop} {pre : MProp Blk Loc Cell Info}
    {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop} {fails : Err → Prop}
    (hrep : ∀ (g : Γ) b, G g → pre b →
      (∃ (m : μ) (c : Res Blk Loc Cell Info), Wf m ∧ glob m = g ∧ InView c b m) →
      ∃ (m₀ : μ) (c₀ : Res Blk Loc Cell Info), Wf m₀ ∧ glob m₀ = g ∧ InView c₀ b m₀ ∧
        SpecAt μ o post G' fails m₀ b) :
    LocalG μ o G pre post G' fails := by
  intro m b c hwf hG hj hpre
  obtain ⟨m₀, c₀, hwf₀, hg₀, hj₀, hcov₀, hs₀⟩ := hrep (glob m) b hG hpre ⟨m, c, hwf, rfl, hj⟩
  obtain ⟨hfp, hout⟩ := transport o hwf₀ hwf hg₀ hj₀ hj hcov₀
  have hcov : Covers b (fp o m) := hfp ▸ hcov₀
  revert hs₀ hout
  cases run o m₀ with
  | error e₀ =>
    cases hr : run o m with
    | error e => intro hs h; exact h ▸ hs
    | ok r => obtain ⟨_, _⟩ := r; exact fun _ h => h.elim
  | ok r₀ =>
    obtain ⟨v₀, m₀'⟩ := r₀
    cases hr : run o m with
    | error e => exact fun _ h => h.elim
    | ok r =>
      obtain ⟨v, m'⟩ := r
      rintro ⟨hG', hpost⟩ ⟨rfl, hg', hafter⟩
      refine ⟨?_, _, hafter ▸ hpost, frame_preservation hwf hr hj hcov⟩
      rw [← hg₀, ← hg']; exact hG'

/-- **An observation of the context survives a request of the owned part that keeps the global
part**: if `b` covers `o₁`'s footprint at `m = c · b`, `o₁` succeeds without moving `glob`, and the
context `c` covers `o₂`'s footprint, then `o₂` has the same response before and after `o₁` as seen
from `c`. Frame preservation for the context, then `transport`. It cannot cross a request that
moves `glob`, since `transport` compares states with the same global part: which requests it
crosses depends on how much the instance puts in `glob` (with an allocation counter there, no
allocation; with the set of live blocks, no free either). -/
theorem frame_outcome_kept {β₁ β₂ : Type} {o₁ : Op β₁} (o₂ : Op β₂) {m m' : μ} {v : β₁}
    {b c : Res Blk Loc Cell Info} (hwf : Wf m) (h : run o₁ m = .ok (v, m'))
    (hg : glob m' = glob m) (hj : InView c b m)
    (hcov₁ : Covers b (fp o₁ m)) (hcov₂ : Covers c (fp o₂ m)) :
    OwnedOutcome c m m' (run o₂ m) (run o₂ m') :=
  (transport o₂ hwf (wf_run o₁ m m' v hwf h) hg.symm hj.comm
    (frame_preservation hwf h hj hcov₁).comm hcov₂).2

/-- **The induced action is deterministic**: any two responses of `o` on the same global part and
owned part are equal, `miss` included. Through `transport`, so it needs `readDet` and also
`unchanged`/`unchangedRec` (for the new owned part); coverage is the strict one (reads
included). -/
theorem induced_det {β : Type} (o : Op β) {g : Γ} {r : Res Blk Loc Cell Info}
    {out₁ out₂ : IOut β Γ Err (Res Blk Loc Cell Info)} (h₁ : Induced μ o g r out₁)
    (h₂ : Induced μ o g r out₂) : out₁ = out₂ := by
  -- transport between two realisations, from the one that covers
  have tr : ∀ {m₁ m₂ : μ}, Realises g r m₁ → Realises g r m₂ → Covers r (fp o m₁) →
      Covers r (fp o m₂) ∧ OwnedOutcome r m₁ m₂ (run o m₁) (run o m₂) := by
    intro m₁ m₂ ⟨hw₁, hg₁, d₁, hd₁⟩ ⟨hw₂, hg₂, d₂, hd₂⟩ hc
    have ⟨hfp, ho⟩ := transport o hw₁ hw₂ (hg₁.trans hg₂.symm) hd₁ hd₂ hc
    exact ⟨hfp ▸ hc, ho⟩
  cases out₁ with
  | miss =>
    obtain ⟨m₁, hR₁, hn₁⟩ := h₁
    cases out₂ with
    | miss => rfl
    | err e => obtain ⟨m₂, hR₂, hc₂, -⟩ := h₂; exact absurd (tr hR₂ hR₁ hc₂).1 hn₁
    | ok v g' r' => obtain ⟨m₂, -, hR₂, hc₂, -⟩ := h₂; exact absurd (tr hR₂ hR₁ hc₂).1 hn₁
  | err e₁ =>
    obtain ⟨m₁, hR₁, hc₁, hr₁⟩ := h₁
    have tr₁ := fun {m₂} (hR₂ : Realises g r m₂) => (tr hR₁ hR₂ hc₁).2
    cases out₂ with
    | miss => obtain ⟨m₂, hR₂, hn₂⟩ := h₂; exact absurd (tr hR₁ hR₂ hc₁).1 hn₂
    | err e₂ =>
      obtain ⟨m₂, hR₂, -, hr₂⟩ := h₂
      have := tr₁ hR₂; rw [hr₁, hr₂] at this; rw [this]
    | ok v g' r' =>
      obtain ⟨m₂, m₂', hR₂, -, hr₂, -⟩ := h₂
      have := tr₁ hR₂; rw [hr₁, hr₂] at this; exact this.elim
  | ok v₁ g₁ r₁ =>
    obtain ⟨m₁, m₁', hR₁, hc₁, hr₁, hg₁, rfl⟩ := h₁
    have tr₁ := fun {m₂} (hR₂ : Realises g r m₂) => (tr hR₁ hR₂ hc₁).2
    cases out₂ with
    | miss => obtain ⟨m₂, hR₂, hn₂⟩ := h₂; exact absurd (tr hR₁ hR₂ hc₁).1 hn₂
    | err e₂ =>
      obtain ⟨m₂, hR₂, -, hr₂⟩ := h₂
      have := tr₁ hR₂; rw [hr₁, hr₂] at this; exact this.elim
    | ok v₂ g₂ r₂ =>
      obtain ⟨m₂, m₂', hR₂, -, hr₂, hg₂, rfl⟩ := h₂
      have := tr₁ hR₂; rw [hr₁, hr₂] at this
      obtain ⟨rfl, hgl, haf⟩ := this
      subst hg₁ hg₂
      rw [hgl, haf]

/-- **The sharp over-approximate frame property** (`ox_frame` with `induced_det`): if `b` covers
the footprint at one state realising it at `g`, then every response of `r = c · b` at `g` is `b`'s
response with the part `c` composed back: the same error, or the same answer and global part with
`r' = c · b'`. In particular `r` never misses. (Nor does `b`: the proof shows it by `induced_det`,
which the statement does not export.) -/
theorem ox_frame_covering {β : Type} (o : Op β) {g : Γ} {b c r : Res Blk Loc Cell Info}
    {m₀ : μ}
    (hR₀ : Realises g b m₀) (hcov₀ : Covers b (fp o m₀)) (hj : Res.Join c b r)
    {out : IOut β Γ Err (Res Blk Loc Cell Info)} (h : Induced μ o g r out) :
    match out with
    | .ok v g' r' => ∃ b', Induced μ o g b (.ok v g' b') ∧ Res.Join c b' r'
    | .err e => Induced μ o g b (.err e)
    | .miss => False := by
  have hnm : ¬ Induced μ o g b .miss := by
    intro hm
    cases hr : run o m₀ with
    | error e =>
      have he : Induced μ o g b (.err e) := ⟨m₀, hR₀, hcov₀, hr⟩
      cases induced_det o hm he
    | ok vm =>
      obtain ⟨v, m'⟩ := vm
      have hok : Induced μ o g b (.ok v (glob m') (b.after m₀ m')) :=
        ⟨m₀, m', hR₀, hcov₀, hr, rfl, rfl⟩
      cases induced_det o hm hok
  rcases ox_frame o hj h with hm | hout
  · exact absurd hm hnm
  · exact hout

end ReadDet

end FVM.Memory

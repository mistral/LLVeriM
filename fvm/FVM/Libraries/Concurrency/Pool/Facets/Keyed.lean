import FVM.Libraries.Concurrency.Pool.Keyed
import FVM.Libraries.Concurrency.Pool.Facets.Local

/-!
# Runs that end at their fault, re-ordered by facets and keys

`Pool.Keyed` with facets for threads (`Pool.Facets`): a run that ends at its fault is re-ordered
keeping each facet's order and each key's order of the moves before the fault, and run again, at
the same oracle or at re-labelled ones (docs: pool, "Keyed re-orderings"). A detach of a thread by
another one may then change places with that thread's own moves.

* **What a move touches** (`keyTouchF`): the facets it touches (`blockAboutF`) and the keys its
  events name (`keysOf`). A keyed re-ordering of the threads keeps it
  (`SameProj.keyTouchF_of_keyTouch`).
* **Hidden state read at the keys its events name** (`keySysF`, `keyClosedF`,
  `PostUB.Reports.of_keyBlocksF`): as `keySys`, `keyClosed`, `PostUB.Reports.of_keyBlocks`.
* **Choices drawn again** (`relSysOnF`, `relClosedOnF`, `PostUB.Reports.of_relabelOnF`): as `relSysOn`,
  `relClosedOn`, `PostUB.Reports.of_relabelOn`.
-/

namespace FVM.Concurrency

open FVM FVM.Memory

variable {σ μ ε E C R M : Type}

/-! ## What a move touches -/

/-- **What a move touches, by facets**: `inl s`, the facets it touches (`blockAboutF`); `inr κ`, the
keys its events name. -/
def keyTouchF {K : Type} (ekey : E → K → Bool) (mkey : M → K → Bool) :
    Facet ⊕ K → Tid × List (Ev E M) → Bool
  | .inl s, mv => blockAboutF s mv
  | .inr κ, mv => keysOf ekey mkey mv.2 κ

/-- **A keyed re-ordering keeps each facet's order**: the moves touching a facet are among those
touching its thread. -/
theorem SameProj.keyTouchF_of_keyTouch {K : Type} {ekey : E → K → Bool} {mkey : M → K → Bool}
    {ms ms' : List (Tid × List (Ev E M))} (h : SameProj (keyTouch ekey mkey) ms ms') :
    SameProj (keyTouchF ekey mkey) ms ms' := by
  intro x
  cases x with
  | inr κ => exact h (.inr κ)
  | inl s =>
    have key : ∀ ns : List (Tid × List (Ev E M)), ns.filter (keyTouchF ekey mkey (.inl s)) =
        (ns.filter (keyTouch ekey mkey (.inl s.tid))).filter (keyTouchF ekey mkey (.inl s)) := by
      intro ns
      rw [List.filter_filter]
      exact List.filter_congr fun mv _ => by
        cases hb : blockAboutF s mv
        · simp [keyTouchF, hb]
        · simp [keyTouchF, keyTouch, hb, blockAbout_of_blockAboutF hb]
    rw [key ms, key ms', h (.inl s.tid)]

/-- **Two configurations agree on a facet** (`Cfg.AgreesF`) **or at a key** (the memory's parts
there). -/
def KAgreeF (p : Prog σ μ ε E C R M) {K H : Type} (view : μ → K → H) (k k' : Cfg σ μ E C R) :
    Facet ⊕ K → Prop
  | .inl x => Cfg.AgreesF p k k' x
  | .inr κ => view k.mem κ = view k'.mem κ

theorem KAgreeF.refl (p : Prog σ μ ε E C R M) {K H : Type} (view : μ → K → H)
    (k : Cfg σ μ E C R) : ∀ x, KAgreeF p view k k x
  | .inl _ => Cfg.AgreesF.refl p _ _
  | .inr _ => rfl

theorem KAgreeF.symm {p : Prog σ μ ε E C R M} {K H : Type} {view : μ → K → H}
    {k k' : Cfg σ μ E C R} : ∀ {x}, KAgreeF p view k k' x → KAgreeF p view k' k x
  | .inl _, h => Cfg.AgreesF.symm h
  | .inr _, h => Eq.symm h

theorem KAgreeF.trans {p : Prog σ μ ε E C R M} {K H : Type} {view : μ → K → H}
    {k₁ k₂ k₃ : Cfg σ μ E C R} :
    ∀ {x}, KAgreeF p view k₁ k₂ x → KAgreeF p view k₂ k₃ x → KAgreeF p view k₁ k₃ x
  | .inl _, h₁, h₂ => Cfg.AgreesF.trans h₁ h₂
  | .inr _, h₁, h₂ => Eq.trans h₁ h₂

/-- Configurations that agree on every facet agree on every thread. -/
theorem KAgreeF.agrees {p : Prog σ μ ε E C R M} {K H : Type} {view : μ → K → H}
    {k k' : Cfg σ μ E C R} (h : ∀ x, KAgreeF p view k k' x) (t : Tid) : Cfg.Agrees p k k' t :=
  Cfg.agrees_of_agreesF (h (.inl (.own t))) (h (.inl (.claim t)))

/-- **Configurations that agree on a thread's own facet admit its controls alike.** -/
theorem Cfg.CtlOkAt.of_agreesF {p : Prog σ μ ε E C R M} {ok : C → Prop} {k k' : Cfg σ μ E C R}
    {i : Tid} (hk : k.CtlOkAt ok i) (h : Cfg.AgreesF p k k' (.own i)) : k'.CtlOkAt ok i := by
  intro th ht
  have h' := h.1.symm
  rw [ht] at h'
  obtain ⟨th₀, h₀, he⟩ := h'.some_left
  rw [he.status]
  exact hk th₀ h₀

/-! ## Hidden state read at the keys its events name -/

/-- **A move without a fault of a program that reads the memory at the keys its events name**
depends only on the facets it touches and on the memory's parts at the keys its events name, and
sets those alike (`move_key_local` with facets). -/
theorem move_key_localF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k k' k₁ : Cfg σ μ E C R} {i : Tid} {l : List (Ev E M)} (h : MoveOk p po k i l k₁)
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x)
    (hv : ∀ κ, keysOf ekey mkey l κ = true → view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ k₁', MoveOk p po k' i l k₁' ∧ (∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x) ∧
      ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
  obtain ⟨k₁', h1, h2, h3⟩ := move_local_ofF (po' := po)
    (fun m m' => ∀ κ, keysOf ekey mkey l κ = true → view m κ = view m' κ)
    (fun th th' c l₀ r s₁ _ _ he _ hr ha => by
      obtain ⟨nx, rfl⟩ := Cfg.answer_ok ha
      obtain ⟨r', s₁', hr', hrr, hss, hxx, hvv⟩ :=
        hK.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ hr
          fun κ hκ => hv κ ((Cfg.answer_keys ekey mkey ha κ).mpr hκ)
      refine ⟨r', s₁', ?_, hrr, hss, hxx, fun κ hκ =>
        hvv κ ((Cfg.answer_keys ekey mkey ha κ).mp hκ)⟩
      rw [show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
      exact hr') (show move p po k i = some (.ret l (.ok (), k₁)) from h) hag hc
  refine ⟨k₁', h1, h2, fun κ hκ => ?_⟩
  rcases h3 with ⟨e1, e2⟩ | h3
  · rw [e1, e2]; exact hv κ hκ
  · exact h3 κ hκ

/-- **A move without a fault leaves the facets it does not touch as they were.** -/
theorem MoveOk.frameF {p : Prog σ μ ε E C R M} {po : POrc} {k k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k₁) (x : Facet) (hx : ¬ TouchesF i l x) :
    Cfg.AgreesF p k₁ k x :=
  move_frameF (show move p po k i = some (.ret l (.ok (), k₁)) from h) x hx

/-- A move touches a facet exactly when it touches it as a block. -/
theorem keyTouchF_inl {K : Type} {ekey : E → K → Bool} {mkey : M → K → Bool} {x : Facet}
    {mv : Tid × List (Ev E M)} : keyTouchF ekey mkey (.inl x) mv = true ↔ TouchesF mv.1 mv.2 x :=
  blockAboutBy_iff

/-- **The pool's moves without a fault, as a system local in facets and keys**, for a program that
reads the memory at the keys its events name (`keySys` with facets). -/
def keySysF (p : Prog σ μ ε E C R M) (po : POrc) {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) :
    BlockSys (Cfg σ μ E C R) (Tid × List (Ev E M)) (Facet ⊕ K) where
  step k mv k' := MoveOk p po k mv.1 mv.2 k'
  touch := keyTouchF ekey mkey
  agree := KAgreeF p view
  inv k := k.WaitsOk ([] : List (Tid × Fault ε))
  agree_refl k x := KAgreeF.refl p view k x
  agree_symm h := KAgreeF.symm h
  agree_trans h₁ h₂ := KAgreeF.trans h₁ h₂
  inv_step hw h := MoveOk.waitsOk hK.cond hw h
  inv_agree hw h := hw.of_agrees (KAgreeF.agrees h)
  frame := by
    intro k k' mv h x hx
    cases x with
    | inl s => exact MoveOk.frameF h s fun hs => by rw [keyTouchF_inl.mpr hs] at hx; cases hx
    | inr κ => exact move_key_frame hK h κ hx
  loc := by
    intro k k₁ k' mv hw h hag
    obtain ⟨k₁', hs', hag', hv'⟩ := move_key_localF hK h
      (fun s hs => hag (.inl s) (keyTouchF_inl.mpr hs)) (fun κ hκ => hag (.inr κ) hκ)
      (fun th q c hth hst => (hw mv.1 th hth).1 q c hst fun _ h => by cases h)
    refine ⟨k₁', hs', fun x hx => ?_⟩
    cases x with
    | inl s => exact hag' s (keyTouchF_inl.mp hx)
    | inr κ => exact hv' κ hx

/-- **The moves of a run without a fault are a run of the keyed facet system.** -/
theorem ReachMoves.keyRunsF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ k : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))} (h : ReachMoves p po k₀ ms k) :
    (keySysF p po hK).Runs k₀ ms k := by
  induction h with
  | refl => exact .nil _
  | tail _ hs ih => exact ih.append (.cons hs (.nil _))

/-- **A run of the keyed facet system continues a run without a fault.** -/
theorem keySysF_reach {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {hK : p.KeyBlind ekey mkey view} {po : POrc}
    {k₀ k k' : Cfg σ μ E C R} {ms : List (Tid × List (Ev E M))}
    (h : (keySysF p po hK).Runs k ms k') :
    ∀ {L₀ : List (Ev E M)}, Reach p po k₀ L₀ k → Reach p po k₀ (L₀ ++ logOf ms) k' := by
  induction h with
  | nil => intro L₀ h; simpa using h
  | cons hs _ ih =>
    intro L₀ h₀
    rw [logOf_cons, ← List.append_assoc]
    exact ih (.tail h₀ hs)

/-- **A run that ends at its fault is closed under re-orderings of the moves before the fault that
keep each facet's and each key's order**, the fault replayed last (`keyClosed` with facets). -/
theorem keyClosedF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ k k₁ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {ms : List (Tid × List (Ev E M))} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (hr : ReachMoves p po k₀ ms k) (he : MoveFault p po k i l f k₁)
    (ms' : List (Tid × List (Ev E M)))
    (hs : SameProj (keyTouchF ekey mkey) ms ms') :
    PostUB.FaultRun .stop p po k₀ (logOf ms' ++ l) i f := by
  have hms := hr.keyRunsF hK
  obtain ⟨t, ht, e⟩ := BlockSys.reorder (fun mv => .inl (.own mv.1))
    (fun mv => blockAboutF_self mv) ms' hw hms hs
  have hwk : k.WaitsOk ([] : List (Tid × Fault ε)) := hms.inv hw
  obtain ⟨t₁, he'⟩ := move_key_last hK he (KAgreeF.agrees e) (fun κ => e (.inr κ))
    (fun th q c hth hst => (hwk i th hth).1 q c hst fun _ h => by cases h)
  have hr' := keySysF_reach ht (k₀ := k₀) (L₀ := []) (.refl _)
  rw [List.nil_append] at hr'
  exact ⟨_, t, l, t₁, hr', he', rfl⟩

/-- **A report under one model by truncation is a report under another**, for a program that reads
the memory at the keys its events name, when every accepted log of the moves of a run that ends at
its first fault has a re-ordering of the moves before the fault keeping each facet's and each key's
order, the fault last, that the other model accepts (`PostUB.Reports.of_keyBlocks` with facets). -/
theorem PostUB.Reports.of_keyBlocksF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} (hK : p.KeyBlind ekey mkey view) {po : POrc}
    {k₀ : Cfg σ μ E C R} (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms mv, StopMoves p po k₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouchF ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) : PostUB.Reports (ε := ε) .stop Mdl' p po k₀ := by
  obtain ⟨L, i, f, hk, ⟨l, k, l', k₁, hr, he, rfl⟩, hm⟩ := h
  obtain ⟨ms, hms, rfl⟩ := hr.moves
  obtain ⟨ms', hs, hm'⟩ := hM ms (i, l') ⟨ms, k, k₁, i, l', f, hms, hk, he, rfl⟩ (by simpa using hm)
  exact ⟨_, i, f, hk, keyClosedF hK hw hms he ms' hs, by simpa using hm'⟩

/-! ## Choices drawn again at another oracle -/

/-- **A move without a fault of a thread whose controls are admitted, for a program whose steps from
them draw their choices again**, is made from a configuration that agrees at the facets and keys it
touches, at the pool oracle with the moving thread's oracle re-labelled, and ends alike there
(`move_relabel_local_on` with facets). -/
theorem move_relabel_local_onF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k k' k₁ : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (hk : k.CtlOkAt ok i) (h : MoveOk p po k i l k₁)
    (hag : ∀ x, TouchesF i l x → Cfg.AgreesF p k k' x)
    (hv : ∀ κ, keysOf ekey mkey l κ = true → view k.mem κ = view k'.mem κ)
    (hc : ∀ th q c, k.get i = some th → th.status = .blocked (.cond q c) → ∀ m m', q m = q m') :
    ∃ po' k₁', MoveOk p po' k' i l k₁' ∧ (∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x) ∧
      ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
  have h' : move p po k i = some (.ret l (.ok (), k₁)) := h
  have key : ∀ (po' : POrc) (k₁' : Cfg σ μ E C R), move p po' k' i = some (.ret l (.ok (), k₁')) →
      (∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x) →
      ((k₁.mem = k.mem ∧ k₁'.mem = k'.mem) ∨
        ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ) →
      ∃ po' k₁', MoveOk p po' k' i l k₁' ∧ (∀ x, TouchesF i l x → Cfg.AgreesF p k₁ k₁' x) ∧
        ∀ κ, keysOf ekey mkey l κ = true → view k₁.mem κ = view k₁'.mem κ := by
    intro po' k₁' h1 h2 h3
    refine ⟨po', k₁', h1, h2, fun κ hκ => ?_⟩
    rcases h3 with ⟨e1, e2⟩ | h3
    · rw [e1, e2]; exact hv κ hκ
    · exact h3 κ hκ
  by_cases hs : ∃ th c l₀ r s₁, k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret l₀ (r, s₁) ∧
      k.answer p i th l₀ (r, s₁) = .ret l (.ok (), k₁)
  · -- a step: draw its choices again from `k'`
    obtain ⟨th, c, l₀, r, s₁, hth, hst, hr, ha⟩ := hs
    obtain ⟨nx, rfl⟩ := Cfg.answer_ok ha
    have hi : Thr.OBEqv p (k.get i) (k'.get i) := (hag _ (touchesF_self i l)).1
    rw [hth] at hi
    obtain ⟨th', hth', he⟩ := hi.some_left
    obtain ⟨o', r', s₁', hr', hrr, hss, hxx, hvv⟩ :=
      hR.step i c (po.thr i) th.st k.mem k'.mem l₀ nx s₁ (hk.run hth hst) hr
        fun κ hκ => hv κ ((Cfg.answer_keys ekey mkey ha κ).mpr hκ)
    obtain ⟨k₁', h1, h2, h3⟩ := move_local_ofF (po' := po.setThr i o')
      (fun m m' => ∀ κ, keysOf ekey mkey l κ = true → view m κ = view m' κ)
      (fun th₀ th₀' c₀ l₀' r₀ s₀ hth₀ hth₀' _ hst₀ hr₀ _ => by
        rw [hth] at hth₀; cases hth₀
        rw [hth'] at hth₀'; cases hth₀'
        rw [hst] at hst₀; cases hst₀
        rw [hr] at hr₀; cases hr₀
        refine ⟨r', s₁', ?_, hrr, hss, hxx, fun κ hκ =>
          hvv κ ((Cfg.answer_keys ekey mkey ha κ).mp hκ)⟩
        rw [POrc.setThr_thr, show k'.stateOf p th' = p.L.set k'.mem th.st from (he.st k'.mem).symm]
        exact hr') h' hag hc
    exact key _ k₁' h1 h2 h3
  · -- not a step: the move reads no oracle
    obtain ⟨k₁', h1, h2, h3⟩ := move_local_ofF (po' := po) (fun _ _ => False)
      (fun th₀ _ c₀ l₀' r₀ s₀ hth₀ _ _ hst₀ hr₀ ha₀ =>
        absurd ⟨th₀, c₀, l₀', r₀, s₀, hth₀, hst₀, hr₀, ha₀⟩ hs) h' hag hc
    exact key _ k₁' h1 h2 (h3.elim .inl fun h => h.elim)

/-- **The pool's moves without a fault, each at its own pool oracle, as a system local in facets
and keys**, for a program whose steps from the controls `ok` admits draw their choices again
(`relSysOn` with facets). -/
def relSysOnF (p : Prog σ μ ε E C R M) {K H : Type} {ekey : E → K → Bool} {mkey : M → K → Bool}
    {view : μ → K → H} {ok : C → Prop} (hR : p.KeyRelabelOn ekey mkey view ok) :
    BlockSys (Cfg σ μ E C R) (Tid × List (Ev E M)) (Facet ⊕ K) where
  step k a k' := k.CtlOkAt ok a.1 ∧ ∃ po, MoveOk p po k a.1 a.2 k'
  touch := keyTouchF ekey mkey
  agree := KAgreeF p view
  inv k := k.WaitsOk ([] : List (Tid × Fault ε)) ∧ k.CtlOk ok
  agree_refl k x := KAgreeF.refl p view k x
  agree_symm h := KAgreeF.symm h
  agree_trans h₁ h₂ := KAgreeF.trans h₁ h₂
  inv_step := by
    rintro k k' a ⟨hw, hk⟩ ⟨hi, po, h⟩
    exact ⟨MoveOk.waitsOk_on hR.cond hi hw h, h.cases.ctlOk_of hR.close hk⟩
  inv_agree := by
    rintro k k' ⟨hw, hk⟩ h
    exact ⟨hw.of_agrees (KAgreeF.agrees h), hk.of_agrees (KAgreeF.agrees h)⟩
  frame := by
    rintro k k' mv ⟨hi, po, h⟩ x hx
    cases x with
    | inl s => exact MoveOk.frameF h s fun hs => by rw [keyTouchF_inl.mpr hs] at hx; cases hx
    | inr κ => exact move_key_frame_on hR.frame hi h κ hx
  loc := by
    rintro k k₁ k' mv ⟨hw, -⟩ ⟨hi, po, h⟩ hag
    have hag₀ : ∀ x, TouchesF mv.1 mv.2 x → Cfg.AgreesF p k k' x :=
      fun x hx => hag (.inl x) (keyTouchF_inl.mpr hx)
    obtain ⟨po', k₁', hs', hag', hv'⟩ := move_relabel_local_onF hR hi h hag₀
      (fun κ hκ => hag (.inr κ) hκ)
      (fun th q c hth hst => (hw mv.1 th hth).1 q c hst fun _ h => by cases h)
    refine ⟨k₁', ⟨hi.of_agreesF (hag₀ _ (touchesF_self _ _)), po', hs'⟩, fun x hx => ?_⟩
    cases x with
    | inl s => exact hag' s (keyTouchF_inl.mp hx)
    | inr κ => exact hv' κ hx

theorem relSysOnF_runs_multi {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    {hR : p.KeyRelabelOn ekey mkey view ok} {k t : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (h : (relSysOnF p hR).Runs k ms t) : MultiRuns p k ms t := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => obtain ⟨-, po, hs⟩ := hs; exact .cons po hs ih

/-- The moves of a run without a fault from admitted controls are a run of the re-labelled facet
system. -/
theorem ReachMoves.relRunsOnF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ k : Cfg σ μ E C R}
    {ms : List (Tid × List (Ev E M))} (hk₀ : k₀.CtlOk ok) (h : ReachMoves p po k₀ ms k) :
    (relSysOnF p hR).Runs k₀ ms k := by
  induction h with
  | refl => exact .nil _
  | tail hr hs ih =>
    exact ih.append (.cons ⟨(hr.ctlOk_of hR.close hk₀).ctlOkAt _, _, hs⟩ (.nil _))

/-- **A run that ends at its fault, from a start whose controls are admitted, is closed under
re-orderings of the moves before the fault that keep each facet's and each key's order, at
re-labelled oracles**, the fault replayed last (`relClosedOn` with facets). -/
theorem relClosedOnF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ k k₁ : Cfg σ μ E C R}
    (hk₀ : k₀.CtlOk ok) (hw : k₀.WaitsOk ([] : List (Tid × Fault ε)))
    {ms : List (Tid × List (Ev E M))} {i : Tid} {l : List (Ev E M)} {f : Fault ε}
    (hr : ReachMoves p po k₀ ms k) (he : MoveFault p po k i l f k₁)
    (ms' : List (Tid × List (Ev E M)))
    (hs : SameProj (keyTouchF ekey mkey) ms ms') :
    ∃ (t t₁ : Cfg σ μ E C R) (po' : POrc), MultiRuns p k₀ ms' t ∧ MoveFault p po' t i l f t₁ := by
  have hms := hr.relRunsOnF hR hk₀
  have hi₀ : (relSysOnF p hR).inv k₀ := ⟨hw, hk₀⟩
  obtain ⟨t, ht, e⟩ := BlockSys.reorder (fun mv => .inl (.own mv.1))
    (fun mv => blockAboutF_self mv) ms' hi₀ hms hs
  have hwk : k.WaitsOk ([] : List (Tid × Fault ε)) ∧ k.CtlOk ok := hms.inv hi₀
  obtain ⟨po', t₁, he'⟩ := move_relabel_last_on hR (hwk.2.ctlOkAt i) he (KAgreeF.agrees e)
    (fun κ => e (.inr κ)) (fun th q c hth hst => (hwk.1 i th hth).1 q c hst fun _ h => by cases h)
  exact ⟨t, t₁, po', relSysOnF_runs_multi ht, he'⟩

/-- **A report by truncation is a report by truncation at a re-labelled oracle**, when every
accepted log of the moves of a run that ends at its first fault has a re-ordering of the moves
before the fault keeping each facet's and each key's order, the fault last, that the other model
accepts (`PostUB.Reports.of_relabelOn` with facets). -/
theorem PostUB.Reports.of_relabelOnF {p : Prog σ μ ε E C R M} {K H : Type} {ekey : E → K → Bool}
    {mkey : M → K → Bool} {view : μ → K → H} {ok : C → Prop}
    (hR : p.KeyRelabelOn ekey mkey view ok) {po : POrc} {k₀ : Cfg σ μ E C R} (hk₀ : k₀.CtlOk ok)
    (hw : k₀.WaitsOk ([] : List (Tid × Fault ε))) (hA : p.Assembles k₀)
    {Mdl Mdl' : RunModel (Ev E M)}
    (hM : ∀ ms mv, StopMoves p po k₀ (ms ++ [mv]) → Mdl (.fin (logOf (ms ++ [mv]))) →
      ∃ ms', SameProj (keyTouchF ekey mkey) ms ms' ∧ Mdl' (.fin (logOf (ms' ++ [mv]))))
    (h : PostUB.Reports (ε := ε) .stop Mdl p po k₀) : ∃ po', PostUB.Reports (ε := ε) .stop Mdl' p po' k₀ := by
  obtain ⟨L, i, f, hk, ⟨l, k, l', k₁, hr, he, rfl⟩, hm⟩ := h
  obtain ⟨ms, hms, rfl⟩ := hr.moves
  obtain ⟨ms', hs, hm'⟩ := hM ms (i, l') ⟨ms, k, k₁, i, l', f, hms, hk, he, rfl⟩ (by simpa using hm)
  obtain ⟨t, t₁, po₁, ht, he'⟩ := relClosedOnF hR hk₀ hw hms he ms' hs
  obtain ⟨po', hf⟩ := hA ms' t t₁ po₁ i l' f ht he'
  exact ⟨po', _, i, f, hk, hf, by simpa using hm'⟩

end FVM.Concurrency

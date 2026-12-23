import FVM.Core.Memory.Prog

/-!
# The running thread's state: threaded accesses

Part of the memory layer's account of memory shared with other code (docs: memory layer,
"Memory shared with other code"; memory layer, "The running thread's state"). The state that a
request needs from the running thread and changes (which writes the thread has seen, an event
count, the thread's frames) lives in the language state `σ`, reached by a second lens
`LT : Lens σ τ` disjoint from the memory lens `L` (`LensDisjoint`, `ProgUnknown`). Hidden in the
memory state, in no cell a request reads, it breaks read determinism (a write records it). In the
global part, a thread state that every step changes (an event count) moves `glob` at every step,
so no observation of the context survives a step. A threaded family `f : τ → Op (β × τ)` takes
the thread state and answers the new one with its answer; the access `memOpT L LT ι f` reads the
thread state, runs `f t` through `memOp`, and writes the new thread state back. The type class
`MemModel`, the lens, `memOp`, `LTriple` and `ViaRun` serve as they are. Holds:

1. `getT`, `setT`, `memOpT`; the rules `LTriple.getT`, `LTriple.setT` and **the threaded
   access rule** `LTriple.memOpT`, from a `LocalG` per thread state: guard, precondition and
   postcondition may depend on the thread state read, and a fact `Ψ` reaches the final state
   (new memory, new thread state) through the request's modifies relation.
2. Unknown code: the access is `ViaRun` (`ViaRun.memOpT`, when the two lenses are disjoint and
   their writes commute; `memBlind_getT`, `memBlind_setT`), but `ViaRun` says nothing about the
   thread state, since a `pres` step may rewrite it. Threaded unknown code is `ViaRunOk` with
   `ThreadOk L LT ι F` as its other steps: threaded accesses whose family `F` admits, and
   blind steps that end on every run and leave the thread state alone (`MemBlind`, `ThPres`);
   its settled reads of the global part are `ViaRunOk.settled`, which every choice of the leaves
   admits. `ViaRunOk.keepsJ`, proved once from `ViaRunOk.keepsI`: such code whose admitted bare
   requests keep an invariant `J` joining memory and thread state at every thread state
   (`KeepsJAll`: a request that reads no thread state, such as an access to memory that no thread
   state describes) and whose admitted families keep `J` (`KeepsJ`) keeps `Wf`, every global fact
   that `GRel` keeps, and `J`. Its two instances: `ViaRunOk.keepsT`, code with any bare request and
   families that only grow the thread state (`Grows`), keeps every fact on the thread state that
   growth keeps; `ViaRunT.keepsJ`, on `ViaRunT L LT ι J`, the `abbrev` for the leaves `KeepsJAll J`
   and `KeepsJ J`. A bare `memOp L ι (f t₀)` at another thread state could break such a `J` (a
   write that records the count of `t₀`), so `ViaRunT` admits a bare request only under
   `KeepsJAll`.

The observations of the context (`frame_outcome_kept`) are kept at a fixed thread state; a
thread's next observation is at its new thread state, a different request, which a read that
depends on the thread state may answer differently on a location the step did not touch. Thread
identity is not the model's: `run` accepts any thread-state argument, and nothing in the model ties
a thread to its own state; only the shape of the code, as `ViaRunT` restricts its bare requests
(`KeepsJAll`), keeps a joint invariant.

A family generic in the carried request whose answer carries the new thread state,
`mk {β} (t : τ) (o : Op β) : TOp τ Op (β × τ)`, lives in `Type 1`, which the type class's
`Op : Type → Type` does not take, so an instance writes its threaded families itself. The
wrapper `τ × Op β`, with the new thread state a function of the old one and the answer, is at
`Type → Type`; it needs a variant of `memOpT` that writes that function's value back, and answers
that carry what the update reads.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ τ ε E : Type}

/-- Reads the running thread's state through the lens `LT`; the state is left as it is, and no
event is emitted. -/
def getT (LT : Lens σ τ) : SemM ε σ E τ :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (LT.get s), s)

/-- Replaces the running thread's state through the lens `LT`; no event is emitted. -/
def setT (LT : Lens σ τ) (t : τ) : SemM ε σ E Unit :=
  fun _ => ExceptT.mk fun s => T.ret [] (.ok (), LT.set t s)

/-- **A threaded access**: the request the thread state selects, run through `memOp`; the new
thread state written back. An error leaves the state as it was. -/
def memOpT (L : Lens σ μ) (LT : Lens σ τ) (ι : Err → ε) {β : Type}
    (f : τ → Op (β × τ)) : SemM ε σ E β := do
  let t ← getT LT
  let r ← memOp L ι (f t)
  setT LT r.2
  pure r.1

/-! ## Rules -/

section Rules

variable {L : Lens σ μ} {LT : Lens σ τ} {QE : SEAssn Blk Loc Cell Info ε σ E}
  {D : DivPost E}

theorem LTriple.getT {Q : τ → SAssn Blk Loc Cell Info σ E} :
    LTriple L (getT LT : SemM ε σ E τ) (fun o s hi => Q (LT.get s) o s hi) Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq]
  show Wf (L.get s) ∧ own (R ∗ Q (LT.get s) o s (hi ++ [])) (L.get s)
  rw [List.append_nil]
  exact ⟨hwf, hown⟩

theorem LTriple.setT (hd : LensDisjoint L LT) (t : τ)
    {Q : Unit → SAssn Blk Loc Cell Info σ E} :
    LTriple L (setT LT t : SemM ε σ E Unit) (fun o s hi => Q () o (LT.set t s) hi) Q QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  rw [wp_eq]
  show Wf (L.get (LT.set t s)) ∧
    own (R ∗ Q () o (LT.set t s) (hi ++ [])) (L.get (LT.set t s))
  rw [List.append_nil, hd.get_setT]
  exact ⟨hwf, hown⟩

variable [LawfulMemModel μ]

/-- **The threaded access rule**, from a `LocalG` per thread state. The guard follows from `Φ` at
the thread state read; `Ψ t v` holds at the final state (new memory, new thread state) through the
request's modifies relation; a failure that `fails` admits leaves the state as it was. -/
theorem LTriple.memOpT (hd : LensDisjoint L LT) {ι : Err → ε} {β : Type}
    {f : τ → Op (β × τ)} {G : τ → Γ → Prop} {pre : τ → MProp Blk Loc Cell Info}
    {post : τ → β × τ → MProp Blk Loc Cell Info} {G' : τ → β × τ → Γ → Γ → Prop}
    {fails : Err → Prop} (hloc : ∀ t, LocalG μ (f t) (G t) (pre t) (post t) (G' t) fails)
    (Φ : Assn σ E) (Ψ : τ → β → Assn σ E)
    (hG : ∀ orc s hi, Φ orc s hi → G (LT.get s) (glob (L.get s)))
    (hΨ : ∀ orc s hi m' (r : β × τ), Φ orc s hi →
      G' (LT.get s) r (glob (L.get s)) (glob m') →
      Ψ (LT.get s) r.1 orc (LT.set r.2 (L.set m' s)) hi)
    (hE : ∀ e, fails e → ∀ orc s hi r, Φ orc s hi → pre (LT.get s) r → QE (ι e) s hi r) :
    LTriple L (memOpT L LT ι f : SemM ε σ E β)
      (fun orc s hi r => Φ orc s hi ∧ pre (LT.get s) r)
      (fun v orc s hi r => ∃ t, Ψ t v orc s hi ∧ post t (v, LT.get s) r) QE D := by
  refine LTriple.bind (Q := fun t orc s hi r => (LT.get s = t ∧ Φ orc s hi) ∧ pre t r)
    (LTriple.conseq LTriple.getT (fun _ _ _ _ h => ⟨⟨rfl, h.1⟩, h.2⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun t => ?_
  refine LTriple.bind
    (Q := fun r orc s hi res => Ψ t r.1 orc (LT.set r.2 s) hi ∧ post t r res)
    (LTriple.memOp (hloc t) (fun orc s hi => LT.get s = t ∧ Φ orc s hi)
      (fun r orc s hi => Ψ t r.1 orc (LT.set r.2 s) hi)
      (fun orc s hi h => h.1 ▸ hG orc s hi h.2)
      (fun r orc s hi m' h hg => by obtain ⟨rfl, h2⟩ := h; exact hΨ orc s hi m' r h2 hg)
      (fun e hf orc s hi r h hp => hE e hf orc s hi r h.2 (h.1 ▸ hp))) fun r => ?_
  refine LTriple.bind (LTriple.conseq (LTriple.setT hd r.2
      (Q := fun _ orc s hi res => ∃ t', Ψ t' r.1 orc s hi ∧ post t' (r.1, LT.get s) res))
    (fun orc s hi res h => ⟨t, h.1, by rw [LT.get_set]; exact h.2⟩) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)) fun _ =>
      LTriple.pure (Q := fun v orc s hi res => ∃ t, Ψ t v orc s hi ∧ post t (v, LT.get s) res)
        r.1

end Rules

/-! ## Unknown code -/

/-- Reading the thread state is blind to the memory. -/
theorem memBlind_getT {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT) :
    MemBlind L (getT LT : SemM ε σ E τ) := by
  intro o s m l r s' h
  cases h
  show T.ret [] (Except.ok (LT.get (L.set m s)), L.set m s) =
    T.ret [] (Except.ok (LT.get s), L.set m s)
  rw [hd.getT_set]

/-- Writing the thread state is blind to the memory when the two lenses' writes commute. -/
theorem memBlind_setT {L : Lens σ μ} {LT : Lens σ τ}
    (hc : ∀ m t s, LT.set t (L.set m s) = L.set m (LT.set t s)) (t : τ) :
    MemBlind L (setT LT t : SemM ε σ E Unit) := by
  intro o s m l r s' h
  cases h
  show T.ret [] (Except.ok (), LT.set t (L.set m s)) = T.ret [] (Except.ok (), L.set m (LT.set t s))
  rw [hc]

/-- A threaded access is unknown code as `ViaRun` defines it, when the two lenses are disjoint
and their writes commute (as two fields of a record do). -/
theorem ViaRun.memOpT {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT)
    (hc : ∀ m t s, LT.set t (L.set m s) = L.set m (LT.set t s))
    {ι : Err → ε} {β : Type} (f : τ → Op (β × τ)) :
    ViaRun L ι (memOpT L LT ι f : SemM ε σ E β) :=
  .bind _ _ (.pres _ (memBlind_getT hd) fun _ _ _ h => by cases h) fun _ =>
    .bind _ _ (.op _) fun r =>
      .bind _ _ (.pres _ (memBlind_setT hc r.2) fun _ _ _ h => by cases h) fun _ => .pure _

/-- A step that leaves the thread state alone: every finished run ends with the same one. -/
def ThPres (LT : Lens σ τ) {α : Type} (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (r, s') → LT.get s' = LT.get s

/-- A blind step that ends on every run and leaves the thread state alone keeps every fact on
the memory and the thread state, on return and on error, for any divergence postcondition (it
cannot diverge). -/
theorem keeps_presT {L : Lens σ μ} {LT : Lens σ τ} {α : Type} {y : SemM ε σ E α}
    (hm : MemBlind L y) (ht : ThPres LT y) (hnd : ∀ o s t, y.run o s ≠ .div t)
    (A : μ → τ → Prop) (D : DivPost E) :
    Triple y (fun _ s _ => A (L.get s) (LT.get s)) (fun _ _ s _ => A (L.get s) (LT.get s))
      (fun _ s _ => A (L.get s) (LT.get s), D) := by
  refine ⟨fun o s hi hpre => ?_⟩
  rw [wp_eq]
  cases hrun : y.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    have hg := hm.memPres o s l res s' hrun
    have hgt := ht o s l res s' hrun
    cases res <;> (dsimp only; rw [hg, hgt]; exact hpre)
  | div t => exact absurd hrun (hnd o s t)

/-- A threaded family that only grows the thread state, by the order `le`. -/
def Grows (le : τ → τ → Prop) {β : Type} (f : τ → Op (β × τ)) : Prop :=
  ∀ t (m m' : μ) (r : β × τ), Wf m → run (f t) m = .ok (r, m') → le t r.2

/-- The other steps of threaded unknown code under `ViaRunOk`: threaded accesses whose family `F`
admits, and blind steps that end on every run and leave the thread state alone. `F` is
`Grows le` for code that only grows the thread state (`ViaRunOk.keepsT`), `KeepsJ J` for code
that keeps a joint invariant (`ViaRunT`). -/
inductive ThreadOk (L : Lens σ μ) (LT : Lens σ τ) (ι : Err → ε)
    (F : {β : Type} → (τ → Op (β × τ)) → Prop) : {α : Type} → SemM ε σ E α → Prop where
  /-- a threaded access whose family `F` admits -/
  | access {β : Type} (f : τ → Op (β × τ)) : F f → ThreadOk L LT ι F (memOpT L LT ι f)
  /-- a blind step that ends on every run and leaves the thread state alone -/
  | pres {α : Type} (x : SemM ε σ E α) : MemBlind L x → ThPres LT x →
      (∀ o s t, x.run o s ≠ .div t) → ThreadOk L LT ι F x

/-- A threaded family keeps the invariant `J` joining the memory and the thread state. -/
def KeepsJ (J : μ → τ → Prop) {β : Type} (f : τ → Op (β × τ)) : Prop :=
  ∀ t (m m' : μ) (r : β × τ), Wf m → J m t → run (f t) m = .ok (r, m') → J m' r.2

/-- A request keeps the joint invariant `J` at every thread state: made as a bare request, through
the memory's lens alone (`memOp`, not `memOpT`), it leaves the thread state alone, and its effect on
the memory keeps `J` whatever the thread state. -/
def KeepsJAll (J : μ → τ → Prop) {β : Type} (o : Op β) : Prop :=
  ∀ t (m m' : μ) (v : β), Wf m → J m t → run o m = .ok (v, m') → J m' t

/-- **Threaded unknown code**: `ViaRunOk` with the bare requests that keep `J` at every thread
state (`KeepsJAll`), and with threaded accesses whose families keep `J` (`KeepsJ`) and blind
steps that end on every run and leave the thread state alone as the other steps (`ThreadOk`); with
settled reads of the global part (`readSettled`), loops and error handlers. Its constructors are
those of `ViaRunOk`, with `access`, `pres` and the three that take parts (`bind`, `iter`,
`tryCatch`) restated below for `ViaRunT`, so that `.access` and `.pres` inside a part resolve
here. -/
abbrev ViaRunT (L : Lens σ μ) (LT : Lens σ τ) (ι : Err → ε) (J : μ → τ → Prop) {α : Type}
    (x : SemM ε σ E α) : Prop :=
  ViaRunOk L ι (KeepsJAll J) (ThreadOk L LT ι (KeepsJ J)) x

section ViaRunTRules

variable {L : Lens σ μ} {LT : Lens σ τ} {ι : Err → ε} {J : μ → τ → Prop}

/-- A threaded access whose family keeps `J` is threaded unknown code (`ThreadOk.access`). -/
theorem ViaRunT.access {β : Type} (f : τ → Op (β × τ)) (hf : KeepsJ J f) :
    ViaRunT L LT ι J (memOpT L LT ι f : SemM ε σ E β) :=
  ViaRunOk.other _ (ThreadOk.access f hf)

/-- A blind step that ends on every run and leaves the thread state alone is threaded unknown
code (`ThreadOk.pres`). -/
theorem ViaRunT.pres {α : Type} (x : SemM ε σ E α) (hm : MemBlind L x) (ht : ThPres LT x)
    (hnd : ∀ o s t, x.run o s ≠ .div t) : ViaRunT L LT ι J x :=
  ViaRunOk.other x (ThreadOk.pres x hm ht hnd)

/-- `ViaRunOk.bind` stated on `ViaRunT`, so that `.access` and `.pres` in its parts resolve to
`ViaRunT`'s forms. -/
theorem ViaRunT.bind {α β : Type} (x : SemM ε σ E α) (f : α → SemM ε σ E β)
    (hx : ViaRunT L LT ι J x) (hf : ∀ a, ViaRunT L LT ι J (f a)) :
    ViaRunT L LT ι J (x >>= f) :=
  ViaRunOk.bind x f hx hf

/-- `ViaRunOk.iter` stated on `ViaRunT`, for the same reason as `ViaRunT.bind`. -/
theorem ViaRunT.iter {S T' : Type} (step : S → SemM ε σ E (S ⊕ T'))
    (hstep : ∀ s, ViaRunT L LT ι J (step s)) (s : S) : ViaRunT L LT ι J (FVM.iter step s) :=
  ViaRunOk.iter step hstep s

/-- `ViaRunOk.tryCatch` stated on `ViaRunT`, for the same reason as `ViaRunT.bind`. -/
theorem ViaRunT.tryCatch {α : Type} (x : SemM ε σ E α) (h : ε → SemM ε σ E α)
    (hx : ViaRunT L LT ι J x) (hh : ∀ e, ViaRunT L LT ι J (h e)) :
    ViaRunT L LT ι J (tryCatch x h) :=
  ViaRunOk.tryCatch x h hx hh

end ViaRunTRules

variable [LawfulMemModel μ]

/-- **A threaded access keeps `Wf`, a `GRel`-stable global fact and a joint invariant** its
family keeps. -/
theorem keepsJ_memOpT {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT)
    {ι : Err → ε} (J : μ → τ → Prop) (Φ : Γ → Prop)
    (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E) {β : Type}
    {f : τ → Op (β × τ)} (hf : KeepsJ J f) :
    Triple (memOpT L LT ι f : SemM ε σ E β)
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s), D) := by
  refine Triple.bind _ _ (fun t _ s _ => (Wf (L.get s) ∧ Φ (glob (L.get s)) ∧
    J (L.get s) (LT.get s)) ∧ LT.get s = t) ⟨fun o s hi h => ?_⟩ fun t => ?_
  · rw [wp_eq]
    show (Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s)) ∧ LT.get s = LT.get s
    exact ⟨h, rfl⟩
  refine Triple.bind _ _ (fun r _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧
    J (L.get s) r.2) ⟨fun orc s hi ⟨⟨hwf, hφ, hj⟩, ht⟩ => ?_⟩ fun r => ?_
  · rw [wp_memOp]
    cases hr : MemModel.run (f t) (L.get s) with
    | error e => exact ⟨hwf, hφ, hj⟩
    | ok vs =>
      obtain ⟨r, m'⟩ := vs
      dsimp only
      rw [L.get_set]
      exact ⟨wf_run _ _ m' r hwf hr, hΦ _ _ hφ (glob_rel _ _ m' r hwf hr),
        hf t _ m' r hwf (ht ▸ hj) hr⟩
  refine Triple.bind _ _ (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧
    J (L.get s) (LT.get s)) ⟨fun o s hi ⟨hwf, hφ, hj⟩ => ?_⟩
    fun _ => Triple.pure _ (fun _ _ _ h => h)
  rw [wp_eq]
  show Wf (L.get (LT.set r.2 s)) ∧ Φ (glob (L.get (LT.set r.2 s))) ∧
    J (L.get (LT.set r.2 s)) (LT.get (LT.set r.2 s))
  rw [hd.get_setT, LT.get_set]
  exact ⟨hwf, hφ, hj⟩

/-- **Threaded unknown code keeps the invariant, every `GRel`-stable global fact and a joint
invariant `J`** that its admitted requests keep at every thread state (`hReq`) and its admitted
threaded families keep (`hF`), on return and on error, for a divergence postcondition admissible
where they hold: `ViaRunOk.keepsI` with `ThreadOk`. A settled read leaves the state alone or
raises an error. `ViaRunOk.keepsT` and `ViaRunT.keepsJ` are its two instances. -/
theorem ViaRunOk.keepsJ {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT)
    {ι : Err → ε} {Req : {β : Type} → Op β → Prop} {F : {β : Type} → (τ → Op (β × τ)) → Prop}
    {J : μ → τ → Prop} {α : Type} {x : SemM ε σ E α} (hx : ViaRunOk L ι Req (ThreadOk L LT ι F) x)
    (hReq : ∀ {β : Type} (o : Op β), Req o → KeepsJAll J o)
    (hF : ∀ {β : Type} (f : τ → Op (β × τ)), F f → KeepsJ J f)
    (Φ : Γ → Prop) (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → Φ (glob (L.get s)) →
      J (L.get s) (LT.get s) → admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s), D) := by
  refine hx.keepsI _ _ D (fun o ho => ?_) (fun y hy => ?_) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ s hi ⟨hw, hφ, hj⟩ => hD s hi hw hφ hj)
  · refine ⟨fun orc s hi ⟨hwf, hφ, hj⟩ => ?_⟩
    rw [wp_memOp]
    cases hr : MemModel.run o (L.get s) with
    | error e => exact ⟨hwf, hφ, hj⟩
    | ok vs =>
      obtain ⟨v, m'⟩ := vs
      dsimp only
      rw [L.get_set, hd.getT_set]
      exact ⟨wf_run o _ m' v hwf hr, hΦ _ _ hφ (glob_rel o _ m' v hwf hr),
        hReq o ho _ _ m' v hwf hj hr⟩
  · cases hy with
    | access f hf => exact keepsJ_memOpT hd J Φ hΦ D (hF f hf)
    | pres y hm ht hnd => exact keeps_presT hm ht hnd (fun m t => Wf m ∧ Φ (glob m) ∧ J m t) D

/-- **Threaded unknown code under `ViaRunOk` keeps the invariant, every `GRel`-stable global fact
and every thread-state fact growth keeps** (`ViaRunOk.keepsJ` with `J` a fact on the thread state
alone, which a bare request leaves as it is). -/
theorem ViaRunOk.keepsT {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT)
    {ι : Err → ε} {le : τ → τ → Prop} {α : Type} {x : SemM ε σ E α}
    (hx : ViaRunOk L ι (fun _ => True) (ThreadOk L LT ι (Grows (μ := μ) le)) x)
    (Φ : Γ → Prop) (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g')
    (A : τ → Prop) (hA : ∀ t t', A t → le t t' → A t') (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → Φ (glob (L.get s)) → A (LT.get s) →
      admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ A (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ A (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ A (LT.get s), D) :=
  ViaRunOk.keepsJ (J := fun _ t => A t) hd hx (fun _ _ _ _ _ _ _ ha _ => ha)
    (fun _ hf t _ m' r hw ha hr => hA _ _ ha (hf t _ m' r hw hr)) Φ hΦ D hD

/-- **Threaded unknown code keeps the invariant, every `GRel`-stable global fact and the joint
invariant `J`**, on return and on error, for a divergence postcondition admissible where they
hold (`ViaRunOk.keepsJ`). -/
theorem ViaRunT.keepsJ {L : Lens σ μ} {LT : Lens σ τ} (hd : LensDisjoint L LT)
    {ι : Err → ε} {J : μ → τ → Prop} {α : Type} {x : SemM ε σ E α} (hx : ViaRunT L LT ι J x)
    (Φ : Γ → Prop) (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → Φ (glob (L.get s)) →
      J (L.get s) (LT.get s) → admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)) ∧ J (L.get s) (LT.get s), D) :=
  ViaRunOk.keepsJ hd hx (fun _ h => h) (fun _ h => h) Φ hΦ D hD

end FVM.Memory

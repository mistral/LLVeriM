import FVM.Core.Memory.ProgBare
import FVM.Core.Memory.Settled
import FVM.Core.Choice.Decoders
import FVM.Core.Iter

/-!
# The language state around the memory, and unknown code

The lens of the program logic, and the settled reads and unknown code of memory shared with other
code (docs: memory layer, "The program logic"; memory layer, "Memory shared with other code").
`Prog` imports this module and re-exports it. Holds:

1. **The language state around the memory** (docs: memory layer, "A lens onto the memory"):
   `Lens σ μ` (`get`, `set`, the three lens laws; the theorems use `get_set` and `set_get`, and
   `set_set` makes a lens a very well-behaved one), `Lens.self`; two lenses onto disjoint
   components, `LensDisjoint` (the memory and a thread's state, `Thread`); `memOp L ι o`, a
   request as a program on `σ` with its errors injected by
   `ι : Err → ε` (`run_memOp`, `wp_memOp`); `memOp_self`: `memOpBare` is `memOp` at the
   identity lens. `MemPres L x` (a step that leaves the memory alone: `memPres_decode`,
   `memPres_emit`), `MemBlind L x` (a step whose runs that return neither read nor write the
   memory: `memBlind_decode`, `memBlind_emit`; `MemBlind.memPres`) and `MemIndep L F` (a fact that
   replacing the memory keeps: what a fact on the other fields needs to pass a request).
2. **Settled reads** (docs: memory layer, "Settled reads of the global part"): `readSettled L f e`,
   a read `f` of the global part that the rely settles (`Settled`), as a program: its value, or the
   error `e` while it is undefined (`memPres_readSettled`, `readSettled_noDiv`). A defined value is
   the one every later state reached by successful requests gives, whichever code issues them
   (`readSettled_steps`, from `settled_steps`).
3. **Unknown code** (docs: memory layer, "Unknown code"): one inductive, `ViaRunOk L ι Req Ok x`,
   programs built from `pure`, `throw`, the requests that `Req` admits, settled reads
   (`ViaRunOk.settled`), `>>=`, the other steps that `Ok` admits, loops (`iter`) and error
   handlers (`tryCatch`); the two leaves `Req` and `Ok` are the user's. `ViaRun L ι x` is its
   instance with every request and blind steps that end on every run (oracle reads
   `ViaRun.decode`, events `ViaRun.emit`, other fields), an `abbrev` with the constructors whose
   form differs restated (`ViaRun.op`, `ViaRun.pres`, and `bind`, `iter`, `tryCatch` so that the
   leaves inside them resolve to these). Such code reaches the memory only through the handler and
   through settled reads: any other step may not read it, since such a read is not a request and
   no law of the memory model says what it sees once requests the code does not issue run between
   its steps, while a settled read sees the same value at every state they reach
   (`readSettled_steps`). With another `Ok`, the choice is the user's, and `ViaRunOk.rely` asks of
   those steps only that they end on every run and leave the memory alone, so they may read it.
   The threaded instance `ViaRunT` is in `Thread`.
4. **What unknown code keeps**: `ViaRunOk.keepsI`, the closure and the layer's one induction on
   unknown code (an invariant `I : Assn σ E` kept by every admitted request and every `Ok` step is
   kept by the program, with the divergence postcondition admissible only where `I` holds, so
   trace safety passes with a safe history in `I`); `ViaRun.keeps_inv` (`Wf` and every
   global fact that `GRel` keeps, through `keeps_memOp`: `wf_run`, `glob_rel`, and `keeps_pres`),
   `ViaRun.rely_inv` and `ViaRunOk.rely` (the global part moves within `GRel` from its start:
   `grel_refl`, `grel_trans`); `ViaRun.keeps`, `ViaRun.rely`: the corollaries for a divergence
   postcondition admissible after every history.

The local triple, its rules and the error kinds are in `Prog`.

**Credits.** `Lens` and its three laws are the very well-behaved lenses of Foster et al. (2007);
`ViaRun.rely` reads `GRel` as a rely, from rely-guarantee reasoning (Jones, 1983) (docs: credits,
"The memory layer").
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-! ## The language state around the memory -/

/-- **A lens** onto a component `μ` of a language state `σ`, with the three lens laws: the memory,
or another component such as the running thread's state (`Thread`). -/
structure Lens (σ μ : Type) where
  /-- the component -/
  get : σ → μ
  /-- replace the component -/
  set : μ → σ → σ
  /-- reading after writing gives what was written -/
  get_set : ∀ m s, get (set m s) = m
  /-- writing what was read changes nothing -/
  set_get : ∀ s, set (get s) s = s
  /-- the last write wins -/
  set_set : ∀ m m' s, set m' (set m s) = set m' s

/-- The identity lens: the whole state is the component, for a language whose whole state is the
memory. -/
def Lens.self (μ : Type) : Lens μ μ :=
  ⟨fun m => m, fun m _ => m, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- **Two lenses onto disjoint components** of the language state: writing through either leaves
what the other reads. The second lens `LT` reaches a component other than the memory (a thread's
state, `Thread`). -/
structure LensDisjoint {τ : Type} (L : Lens σ μ) (LT : Lens σ τ) : Prop where
  /-- writing through the second lens leaves the memory alone -/
  get_setT : ∀ t s, L.get (LT.set t s) = L.get s
  /-- writing the memory leaves what the second lens reads alone -/
  getT_set : ∀ m s, LT.get (L.set m s) = LT.get s

/-- A request as a program on the language state: the handler on the memory component,
its errors injected by `ι`; an error leaves the state as it was. No event is emitted. -/
def memOp (L : Lens σ μ) (ι : Err → ε) {β : Type} (o : Op β) : SemM ε σ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match MemModel.run o (L.get s) with
    | .ok (v, m') => (.ok v, L.set m' s)
    | .error e => (.error (ι e), s))

theorem run_memOp (L : Lens σ μ) (ι : Err → ε) {β : Type} (o : Op β) (orc : Orc) (s : σ) :
    (memOp L ι o : SemM ε σ E β).run orc s = T.ret [] (match MemModel.run o (L.get s) with
      | .ok (v, m') => (.ok v, L.set m' s)
      | .error e => (.error (ι e), s)) := rfl

theorem wp_memOp (L : Lens σ μ) (ι : Err → ε) {β : Type} (o : Op β) (Q : β → Assn σ E)
    (EU : ε → σ → List E → Prop) (D : DivPost E) (orc : Orc) (s : σ) (h : List E) :
    wp (memOp L ι o : SemM ε σ E β) Q (EU, D) orc s h =
      match MemModel.run o (L.get s) with
      | .ok (v, m') => Q v orc (L.set m' s) h
      | .error e => EU (ι e) s h := by
  rw [wp_eq, run_memOp]
  cases MemModel.run o (L.get s) with
  | ok vs => obtain ⟨v, s'⟩ := vs; simp
  | error e => simp

/-- `memOpBare` is `memOp` at the identity lens with no injection. -/
theorem memOp_self {β : Type} (o : Op β) :
    (memOp (Lens.self μ) id o : SemM Err μ E β) = memOpBare o := rfl

/-- A step that leaves the memory alone: every finished run ends with the same memory. -/
def MemPres (L : Lens σ μ) {α : Type} (x : SemM ε σ E α) : Prop :=
  ∀ o s l r s', x.run o s = .ret l (r, s') → L.get s' = L.get s

/-- A fact about the state outside the memory: replacing the memory keeps it. What a fact about
the other fields needs to pass a request. -/
def MemIndep (L : Lens σ μ) (F : Assn σ E) : Prop :=
  ∀ o s h m, F o s h → F o (L.set m s) h

theorem memPres_decode {L : Lens σ μ} {α : Type} [HasTicks σ]
    (hT : ∀ s t, L.get (HasTicks.setTicks s t) = L.get s) (k : ChoiceKind) (dec : Nat → α) :
    MemPres L (decode k dec : SemM ε σ E α) := by
  intro o s l r s' h
  have : s' = HasTicks.bump s k := by cases h; rfl
  rw [this]; exact hT _ _

theorem memPres_emit {L : Lens σ μ} (e : E) : MemPres L (emit e : SemM ε σ E Unit) := by
  intro o s l r s' h
  cases h; rfl

/-- **A step blind to the memory**: every run of it that returns, from a state whose memory is
replaced, does what it does from the state itself, the same replacement made in the state it ends
in. So the answer, events and effect on the other fields of a run that returns do not depend on
the memory, and such a run leaves the memory alone (`MemBlind.memPres`). A step that reads the
memory outside the handler makes a read that is not a request, which no law of the memory model
orders with the requests other code runs on the same memory; a blind step makes none on its runs
that return. A run that does not return is not constrained: a step that diverges with events read
off the memory is blind. Unknown code therefore asks its blind steps to end on every run
(`ViaRun.pres`, `ThreadOk.pres`, `ViaRunT.pres`). -/
def MemBlind (L : Lens σ μ) {α : Type} (x : SemM ε σ E α) : Prop :=
  ∀ o s m l r s', x.run o s = .ret l (r, s') → x.run o (L.set m s) = .ret l (r, L.set m s')

/-- A step blind to the memory leaves it alone on every run that returns: the replacement by the
memory it already holds changes nothing. -/
theorem MemBlind.memPres {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} (hx : MemBlind L x) :
    MemPres L x := by
  intro o s l r s' h
  have h' := hx o s (L.get s) l r s' h
  rw [L.set_get, h] at h'
  injection h' with _ h'
  injection h' with _ h'
  rw [h', L.get_set]

/-- An oracle read is blind to the memory when the counters lie outside it: writing the counters
and writing the memory commute. -/
theorem memBlind_decode {L : Lens σ μ} {α : Type} [HasTicks σ]
    (hT : ∀ s m t, HasTicks.setTicks (L.set m s) t = L.set m (HasTicks.setTicks s t))
    (k : ChoiceKind) (dec : Nat → α) : MemBlind L (decode k dec : SemM ε σ E α) := by
  have hticks : ∀ s m, HasTicks.ticks (L.set m s) = HasTicks.ticks s := fun s m => by
    conv => lhs; rw [← HasTicks.setTicks_ticks s, ← hT]
    exact HasTicks.ticks_setTicks _ _
  intro o s m l r s' h
  cases h
  show T.ret [] (Except.ok (dec (o.get k (HasTicks.tick (L.set m s) k))),
      HasTicks.bump (L.set m s) k) =
    T.ret [] (Except.ok (dec (o.get k (HasTicks.tick s k))), L.set m (HasTicks.bump s k))
  simp only [HasTicks.tick, HasTicks.bump, hticks, hT]

theorem memBlind_emit {L : Lens σ μ} (e : E) : MemBlind L (emit e : SemM ε σ E Unit) := by
  intro o s m l r s' h
  cases h; rfl

/-! ## Settled reads of the global part -/

/-- **A settled read of the global part, as a program**: the value the read `f` gives at the
current global part, or the error `e` while it is undefined (of an item that does not exist yet);
the state is left as it is. Where `f` is settled (`Settled`), a defined value is the one every later
state reached by successful requests gives, whichever code issues them (`readSettled_steps`):
which of those states the read sees does not matter, and unknown code may make it outside the
handler (`ViaRunOk.settled`). The undefined case is an error and not a value: `none` may become
defined after a later request, so code that went on from it would branch on whether that request
had run yet, which no law of the memory model orders. -/
def readSettled (L : Lens σ μ) {β : Type} (f : Γ → Option β) (e : ε) : SemM ε σ E β :=
  fun _ => ExceptT.mk fun s => T.ret [] (match f (glob (L.get s)) with
    | some b => (.ok b, s)
    | none => (.error e, s))

theorem run_readSettled (L : Lens σ μ) {β : Type} (f : Γ → Option β) (e : ε) (o : Orc)
    (s : σ) : (readSettled L f e : SemM ε σ E β).run o s = T.ret [] (match f (glob (L.get s)) with
      | some b => (.ok b, s)
      | none => (.error e, s)) := rfl

/-- A settled read leaves the state alone. -/
theorem memPres_readSettled (L : Lens σ μ) {β : Type} (f : Γ → Option β) (e : ε) :
    MemPres L (readSettled L f e : SemM ε σ E β) := by
  intro o s l r s' h
  rw [run_readSettled] at h
  cases hf : f (glob (L.get s)) <;> rw [hf] at h <;> cases h <;> rfl

/-- A settled read never diverges. -/
theorem readSettled_noDiv (L : Lens σ μ) {β : Type} (f : Γ → Option β) (e : ε) :
    ∀ o s t, (readSettled L f e : SemM ε σ E β).run o s ≠ .div t := by
  intro o s t h
  rw [run_readSettled] at h
  cases h

/-- **A defined settled read gives the same answer at every later state** reached from a
well-formed memory by successful requests, of this code or any other (`Steps`, through
`settled_steps`): made at `s` or at any such `s'`, it answers `a`. -/
theorem readSettled_steps [LawfulMemModel μ] {L : Lens σ μ} {β : Type} {f : Γ → Option β}
    (hf : Settled μ f) (e : ε) {s s' : σ} {a : β} (hwf : Wf (L.get s))
    (ha : f (glob (L.get s)) = some a) (hs : Steps (L.get s) (L.get s')) (o : Orc) :
    (readSettled L f e : SemM ε σ E β).run o s' = T.ret [] (.ok a, s') := by
  rw [run_readSettled, settled_steps hf hs hwf ha]

/-! ## Unknown code -/

/-- **Unknown code, by its leaves**: programs built from `pure`, `throw`, the requests that `Req`
admits, settled reads of the global part (`readSettled`), `>>=`, the other steps that `Ok` admits,
loops and error handlers. The two leaves are the user's: `ViaRun` admits every request and the
blind steps that end on every run, `ViaRunT` (`Thread`) the requests and threaded accesses that
keep a joint invariant. Nothing here keeps an `Ok` step from reading the memory: that is the
choice of `Ok`. -/
inductive ViaRunOk (L : Lens σ μ) (ι : Err → ε) (Req : {β : Type} → Op β → Prop)
    (Ok : {α : Type} → SemM ε σ E α → Prop) : {α : Type} → SemM ε σ E α → Prop where
  /-- returning a value, without touching the memory -/
  | pure {α : Type} (a : α) : ViaRunOk L ι Req Ok (pure a)
  /-- raising an error, without touching the memory -/
  | throw {α : Type} (e : ε) : ViaRunOk L ι Req Ok (throw e : SemM ε σ E α)
  /-- one request that `Req` admits, on the memory component, its error mapped by `ι` -/
  | op {β : Type} (o : Op β) : Req o → ViaRunOk L ι Req Ok (memOp L ι o : SemM ε σ E β)
  /-- a read of a fact of the global part that, once defined, no later request changes
  (`Settled`); undefined, it is the error `e` -/
  | settled {β : Type} (f : Γ → Option β) (e : ε) : Settled μ f →
      ViaRunOk L ι Req Ok (readSettled L f e : SemM ε σ E β)
  /-- one such program, then another chosen by its answer -/
  | bind {α β : Type} (x : SemM ε σ E α) (f : α → SemM ε σ E β) :
      ViaRunOk L ι Req Ok x → (∀ a, ViaRunOk L ι Req Ok (f a)) → ViaRunOk L ι Req Ok (x >>= f)
  /-- a step the parameter `Ok` admits -/
  | other {α : Type} (x : SemM ε σ E α) : Ok x → ViaRunOk L ι Req Ok x
  /-- a loop whose body is such a program -/
  | iter {S T' : Type} (step : S → SemM ε σ E (S ⊕ T')) :
      (∀ s, ViaRunOk L ι Req Ok (step s)) → ∀ s, ViaRunOk L ι Req Ok (FVM.iter step s)
  /-- such a program with an error handler, itself such a program -/
  | tryCatch {α : Type} (x : SemM ε σ E α) (h : ε → SemM ε σ E α) :
      ViaRunOk L ι Req Ok x → (∀ e, ViaRunOk L ι Req Ok (h e)) →
        ViaRunOk L ι Req Ok (tryCatch x h)

/-- **Programs that reach the memory only through the handler and settled reads**: `ViaRunOk`
with every request, and with blind steps that end on every run as the other steps (oracle
reads `ViaRun.decode`, events `ViaRun.emit`, updates of other fields). A step that reads the
memory is a request or a settled read. Its constructors are those of `ViaRunOk`, with `op`, `pres`
and the three that take parts (`bind`, `iter`, `tryCatch`) restated below for `ViaRun`, so that
`.op` and `.pres` inside a part resolve here. -/
abbrev ViaRun (L : Lens σ μ) (ι : Err → ε) {α : Type} (x : SemM ε σ E α) : Prop :=
  ViaRunOk L ι (fun _ => True) (fun y => MemBlind L y ∧ ∀ o s t, y.run o s ≠ .div t) x

section ViaRunRules

variable {L : Lens σ μ} {ι : Err → ε}

/-- Every request is unknown code (`ViaRunOk.op`, whose condition `ViaRun` makes `True`). -/
theorem ViaRun.op {β : Type} (o : Op β) : ViaRun L ι (memOp L ι o : SemM ε σ E β) :=
  ViaRunOk.op o trivial

/-- A blind step that ends on every run is unknown code (`ViaRunOk.other`). -/
theorem ViaRun.pres {α : Type} (x : SemM ε σ E α) (hm : MemBlind L x)
    (hnd : ∀ o s t, x.run o s ≠ .div t) : ViaRun L ι x :=
  ViaRunOk.other x ⟨hm, hnd⟩

/-- `ViaRunOk.bind` stated on `ViaRun`, so that `.op` and `.pres` in its parts resolve to `ViaRun`'s
forms. -/
theorem ViaRun.bind {α β : Type} (x : SemM ε σ E α) (f : α → SemM ε σ E β) (hx : ViaRun L ι x)
    (hf : ∀ a, ViaRun L ι (f a)) : ViaRun L ι (x >>= f) :=
  ViaRunOk.bind x f hx hf

/-- `ViaRunOk.iter` stated on `ViaRun`, for the same reason as `ViaRun.bind`. -/
theorem ViaRun.iter {S T' : Type} (step : S → SemM ε σ E (S ⊕ T'))
    (hstep : ∀ s, ViaRun L ι (step s)) (s : S) : ViaRun L ι (FVM.iter step s) :=
  ViaRunOk.iter step hstep s

/-- `ViaRunOk.tryCatch` stated on `ViaRun`, for the same reason as `ViaRun.bind`. -/
theorem ViaRun.tryCatch {α : Type} (x : SemM ε σ E α) (h : ε → SemM ε σ E α) (hx : ViaRun L ι x)
    (hh : ∀ e, ViaRun L ι (h e)) : ViaRun L ι (tryCatch x h) :=
  ViaRunOk.tryCatch x h hx hh

end ViaRunRules

/-- An oracle read is unknown code when the counters lie outside the memory: writing the counters
and writing the memory commute. -/
theorem ViaRun.decode {L : Lens σ μ} {ι : Err → ε} {α : Type} [HasTicks σ]
    (hT : ∀ s m t, HasTicks.setTicks (L.set m s) t = L.set m (HasTicks.setTicks s t))
    (k : ChoiceKind) (dec : Nat → α) : ViaRun L ι (FVM.decode k dec : SemM ε σ E α) :=
  .pres _ (memBlind_decode hT k dec) fun _ _ _ h => by cases h

/-- An event is unknown code. -/
theorem ViaRun.emit {L : Lens σ μ} {ι : Err → ε} (e : E) :
    ViaRun L ι (FVM.SemM.emit e : SemM ε σ E Unit) :=
  .pres _ (memBlind_emit e) fun _ _ _ h => by cases h
/-- **Unknown code keeps any invariant its pieces keep** (the closure behind every `keeps` and
`rely` of the layer, proved once here): `I` kept by every request that `Req` admits and every `Ok`
step, raised errors in `EI`, a caught error resumable under `I`, and the divergence postcondition
admissible after every history `I` allows. A settled read needs no hypothesis of its own: it leaves
the state alone, or raises an error (`hthrow`). -/
theorem ViaRunOk.keepsI {L : Lens σ μ} {ι : Err → ε} {Req : {β : Type} → Op β → Prop}
    {Ok : {α : Type} → SemM ε σ E α → Prop} {α : Type} {x : SemM ε σ E α}
    (hx : ViaRunOk L ι Req Ok x) (I : Assn σ E) (EI : ε → σ → List E → Prop) (D : DivPost E)
    (hop : ∀ {β : Type} (o : Op β), Req o →
      Triple (memOp L ι o : SemM ε σ E β) I (fun _ => I) (EI, D))
    (hother : ∀ {β : Type} (y : SemM ε σ E β), Ok y → Triple y I (fun _ => I) (EI, D))
    (hthrow : ∀ e o s h, I o s h → EI e s h) (hcatch : ∀ e o s h, EI e s h → I o s h)
    (hD : ∀ o s h, I o s h → admissible (fun t => D (Str.prepend h t))) :
    Triple x I (fun _ => I) (EI, D) := by
  induction hx with
  | pure a => exact Triple.pure a (fun _ _ _ h => h)
  | throw e =>
    refine ⟨fun o s h hI => ?_⟩
    rw [wp_eq, run_throw]
    show EI e s (h ++ [])
    rw [List.append_nil]; exact hthrow e o s h hI
  | op o ho => exact hop o ho
  | settled f e _ =>
    refine ⟨fun o s h hI => ?_⟩
    rw [wp_eq, run_readSettled]
    cases f (glob (L.get s)) with
    | some b => show I o s (h ++ []); rw [List.append_nil]; exact hI
    | none => show EI e s (h ++ []); rw [List.append_nil]; exact hthrow e o s h hI
  | bind x f _ _ ihx ihf => exact Triple.bind x f _ ihx ihf
  | other y hy => exact hother y hy
  | iter step _ s₀ ih =>
    revert s₀
    apply iter.fixpoint_induct step (fun g => ∀ s, Triple (g s) I (fun _ => I) (EI, D))
    · exact admissible_pi_apply (β := fun _ => SemM ε σ E _) _
        fun s => adm_triple _ _ _ D fun o s' hi hI => hD o s' hi hI
    · intro g ihg s
      refine Triple.bind _ _ _ (ih s) fun r => ?_
      cases r with
      | inl s' => exact ihg s'
      | inr t => exact Triple.pure t (fun _ _ _ h => h)
  | tryCatch x h _ _ ihx ihh =>
    exact ⟨fun o s hi hI => wp_tryCatch_of x h _ EI o s hi
      (wp_mono (fun _ _ _ _ hq => hq)
        (fun e s' hi' he => (ihh e).le_wp o s' hi' (hcatch e o s' hi' he))
        (ihx.le_wp o s hi hI))⟩

/-- A request keeps `Wf` and a `GRel`-stable global fact (`wf_run`, `glob_rel`). -/
theorem keeps_memOp [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} (Φ : Γ → Prop)
    (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E) {β : Type} (o : Op β) :
    Triple (memOp L ι o : SemM ε σ E β) (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)), D) := by
  refine ⟨fun orc s h ⟨hwf, hφ⟩ => ?_⟩
  rw [wp_memOp]
  cases hr : MemModel.run o (L.get s) with
  | error e => exact ⟨hwf, hφ⟩
  | ok vs =>
    obtain ⟨v, m'⟩ := vs
    dsimp only; rw [L.get_set]
    exact ⟨wf_run o _ m' v hwf hr, hΦ _ _ hφ (glob_rel o _ m' v hwf hr)⟩

/-- A step that leaves the memory alone and ends on every run keeps any fact on the memory. -/
theorem keeps_pres {L : Lens σ μ} {α : Type} {x : SemM ε σ E α} (hx : MemPres L x)
    (hnd : ∀ o s t, x.run o s ≠ .div t) (A : μ → Prop) (D : DivPost E) :
    Triple x (fun _ s _ => A (L.get s)) (fun _ _ s _ => A (L.get s))
      (fun _ s _ => A (L.get s), D) := by
  refine ⟨fun o s h hpre => ?_⟩
  rw [wp_eq]
  cases hrun : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    have hg := hx o s l res s' hrun
    cases res <;> (dsimp only; rw [hg]; exact hpre)
  | div t => exact absurd hrun (hnd o s t)

/-- **Unknown code keeps the invariant and every `GRel`-stable global fact**, on return, on error,
through error handlers and loops, for a divergence postcondition admissible after every history
where the invariant holds: each request keeps `Wf` (`wf_run`) and moves the global part within
`GRel` (`glob_rel`); settled reads and the other steps leave the memory alone
(`MemBlind.memPres`). -/
theorem ViaRun.keeps_inv [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRun L ι x)
    (Φ : Γ → Prop) (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → Φ (glob (L.get s)) →
      admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)), D) :=
  ViaRunOk.keepsI hx _ _ D (fun o _ => keeps_memOp Φ hΦ D o)
    (fun _ ⟨hm, hnd⟩ => keeps_pres hm.memPres hnd (fun m => Wf m ∧ Φ (glob m)) D)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ s hi ⟨hw, hφ⟩ => hD s hi hw hφ)

/-- `keeps_inv` for a divergence postcondition admissible after every history. -/
theorem ViaRun.keeps [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRun L ι x)
    (Φ : Γ → Prop) (hΦ : ∀ g g', Φ g → GRel (μ := μ) g g' → Φ g') (D : DivPost E)
    (hD : ∀ hi, admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ Φ (glob (L.get s)), D) :=
  hx.keeps_inv Φ hΦ D fun _ hi _ _ => hD hi

/-- **Unknown code moves the global part only as the rely allows**, from its start: the rely
`GRel` read as a two-state relation (`grel_refl` and `grel_trans` are used here and in
`ViaRunOk.rely`). -/
theorem ViaRun.rely_inv [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRun L ι x) (g₀ : Γ) (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → GRel (μ := μ) g₀ (glob (L.get s)) →
      admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ glob (L.get s) = g₀)
      (fun _ _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)), D) := by
  refine ⟨fun o s h ⟨hwf, hg⟩ => ?_⟩
  exact (hx.keeps_inv (fun g => GRel (μ := μ) g₀ g) (fun _ _ h₁ h₂ => grel_trans _ _ _ h₁ h₂) D
    hD).le_wp o s h ⟨hwf, hg ▸ grel_refl _⟩

/-- `rely_inv` for a divergence postcondition admissible after every history. -/
theorem ViaRun.rely [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRun L ι x) (g₀ : Γ) (D : DivPost E)
    (hD : ∀ hi, admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ glob (L.get s) = g₀)
      (fun _ _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)), D) :=
  hx.rely_inv g₀ D fun _ hi _ _ => hD hi

/-- **Unknown code with chosen other steps moves the global part only as the rely allows**, from
its start, when its other steps end on every run and leave the memory alone: a corollary of
`keepsI`, with the divergence postcondition admissible only where the invariant holds. The other
steps may read the memory (`MemPres` only): this is a fact about the code's own run, not a claim
about what those reads see when other code's requests run between its steps; `ViaRun` avoids the
question by admitting, besides requests, only steps blind to the memory (`MemBlind`) and settled
reads (`readSettled_steps`). -/
theorem ViaRunOk.rely [LawfulMemModel μ] {L : Lens σ μ} {ι : Err → ε}
    {Req : {β : Type} → Op β → Prop} {Ok : {α : Type} → SemM ε σ E α → Prop} {α : Type}
    {x : SemM ε σ E α} (hx : ViaRunOk L ι Req Ok x)
    (hOk : ∀ {β : Type} (y : SemM ε σ E β), Ok y → MemPres L y ∧ ∀ o s t, y.run o s ≠ .div t)
    (g₀ : Γ) (D : DivPost E)
    (hD : ∀ (s : σ) (hi : List E), Wf (L.get s) → GRel (μ := μ) g₀ (glob (L.get s)) →
      admissible (fun t => D (Str.prepend hi t))) :
    Triple x (fun _ s _ => Wf (L.get s) ∧ glob (L.get s) = g₀)
      (fun _ _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)))
      (fun _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)), D) := by
  refine ⟨fun o s h ⟨hwf, hg⟩ => ?_⟩
  exact (hx.keepsI (fun _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s)))
    (fun _ s _ => Wf (L.get s) ∧ GRel (μ := μ) g₀ (glob (L.get s))) D
    (fun o _ => keeps_memOp (fun g => GRel (μ := μ) g₀ g)
      (fun _ _ h₁ h₂ => grel_trans _ _ _ h₁ h₂) D o)
    (fun y hy => keeps_pres (hOk y hy).1 (hOk y hy).2
      (fun m => Wf m ∧ GRel (μ := μ) g₀ (glob m)) D)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ s hi ⟨hw, hr⟩ => hD s hi hw hr)).le_wp o s h
    ⟨hwf, hg ▸ grel_refl _⟩

end FVM.Memory

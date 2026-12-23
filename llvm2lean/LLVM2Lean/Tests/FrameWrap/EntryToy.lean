import LLVM2Lean.FrameWrap.Entry
import LLVM2Lean.FrameWrap.StepConj

/-!
# A toy that enters: the poll interrupts a primitive's frame

The wrapper is not vacuous: in a toy whose `main` calls the primitive `raise`, `raise`'s frame takes
two steps; its first step marks an entry pending, so the poll before its second step pushes the
entry call `handler` above it, and the handler runs before `raise` returns, as a synchronous
handler must. A fuel-bounded run of the wrapped machine at a fixed oracle computes the trace by
`rfl` (`toy_run`): `raise`'s first event, the handler's, `raise`'s second, then `main`'s. The plain
toy, where `raise` names no function, emits only `main`'s (`toy_plain_run`).

The quiet hypothesis is not vacuous either (`toy_quietOn`): the functions `k` and `h` (`k` calls
`h`, neither names a primitive) satisfy `QuietOn F I QT ST PT` with `QT` the states where no entry
is pending, `ST` the calls of `k` and `h` and `PT` their frames, so the refinements of
`LLVM2Lean.FrameWrap.Entry` apply to those calls from those states, both ways. From a state where
an entry is pending, the handler runs before `k`'s first step (`toy_pending_run`), so the
hypothesis fails over every state (`toy_quietOn_all_vacuous`). With hooks that never enter (`I0`),
the equation applies as it is.
-/

namespace FrameWrapTests.EntryToy

open FVM FVM.SemM FrameWrap Std.WP

/-- The toy's calls: a function, or the primitive `raise`. -/
inductive TCall where
  | fn (f : Nat)
  | raise

/-- A frame: the function, the position, the last call's result. -/
structure TFr where
  f : Nat
  pc : Nat
  acc : Nat

/-- The toy's state: the counters, and whether an entry is pending. -/
structure TSt where
  ticks : Ticks := {}
  pending : Bool := false

instance : HasTicks TSt where
  ticks s := s.ticks
  setTicks s t := { s with ticks := t }
  ticks_setTicks _ _ := rfl
  setTicks_ticks _ := rfl
  setTicks_setTicks _ _ _ := rfl

abbrev TM := SemM Unit TSt Nat

/-- The plain toy. `main` (0): call `raise`, then emit 2 and return 10 plus its result. `handler`
(1): emit 1, return 0. `k` (2): call `h`, then return its result plus 1. `h` (3): return 7. `raise`
names no function of the plain toy: its frame returns 0 at once. -/
def F : FrameSem TM TCall TFr Nat where
  init
    | .fn f => pure ⟨f, 0, 0⟩
    | .raise => pure ⟨99, 0, 0⟩
  fstep fr := match fr.f, fr.pc with
    | 0, 0 => pure (.inr (.inr (.raise, fr)))
    | 0, _ => do emit 2; pure (.inr (.inl (fr.acc + 10)))
    | 1, _ => do emit 1; pure (.inr (.inl 0))
    | 2, 0 => pure (.inr (.inr (.fn 3, fr)))
    | 2, _ => pure (.inr (.inl (fr.acc + 1)))
    | 3, _ => pure (.inr (.inl 7))
    | _, _ => pure (.inr (.inl 0))
  resume fr r := pure (.inl ⟨fr.f, fr.pc + 1, r⟩)

/-- The poll's continuation on the pending flag: clear it and enter `handler`, or enter nothing. -/
def entryOn : Bool → TM (Option TCall)
  | true => do modify fun s : TSt => { s with pending := false }; pure (some (.fn 1))
  | false => pure none

/-- The toy's hooks: `raise` is a primitive of two steps (the first emits 3 and marks an entry
pending, the second emits 4 and returns 0); the poll enters `handler` when an entry is pending; an
interrupted frame continues after the handler. -/
def I : EntryHooks TM TCall TFr Nat Nat where
  prim?
    | .raise => some 0
    | .fn _ => none
  primStep
    | 0 => do emit 3; modify fun s : TSt => { s with pending := true }; pure (.inl 1)
    | _ + 1 => do emit 4; pure (.inr 0)
  poll _ := get >>= fun s => entryOn s.pending
  leave b _ := pure (.inl b)

/-- The machine at a fixed oracle, for at most `n` steps, with its trace. -/
def runFuel {ε σ E C Fr R : Type} (G : FrameSem (SemM ε σ E) C Fr R) (o : Orc) :
    Nat → MState C Fr R → σ → Option (List E × Except ε R × σ)
  | 0, _, _ => none
  | n + 1, s, st => match (mstep G s).run o st with
    | .ret l (.ok (.inl s'), st') => (fun x => (l ++ x.1, x.2)) <$> runFuel G o n s' st'
    | .ret l (.ok (.inr r), st') => some (l, .ok r, st')
    | .ret l (.error e, st') => some (l, .error e, st')
    | .div _ => none

/-- An oracle (the toy reads none). -/
def o₀ : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- **The handler runs inside `raise`**: between `raise`'s two events, before `main` goes on. -/
theorem toy_run : runFuel (withEntry F I) o₀ 30 (.call (.fn 0) []) {} =
    some ([3, 1, 4, 2], .ok 10, {}) := by
  rfl

/-- The plain toy: `raise` returns at once, and no handler runs. -/
theorem toy_plain_run : runFuel F o₀ 30 (.call (.fn 0) []) {} = some ([2], .ok 10, {}) := by
  rfl

/-- **An entry pending at the start** runs the handler before `k`'s first step. -/
theorem toy_pending_run :
    runFuel (withEntry F I) o₀ 30 (.call (.fn 2) []) { pending := true } =
      some ([1], .ok 8, {}) := by
  rfl

/-- `k` runs through the wrapper as through the plain toy from a state where no entry is
pending. -/
theorem toy_quiet_run : runFuel (withEntry F I) o₀ 30 (.call (.fn 2) []) {} =
    runFuel F o₀ 30 (.call (.fn 2) []) {} := by
  rfl

/-! ## The hypothesis holds on a quiet part -/

/-- The quiet states: no entry pending. -/
def QT (s : TSt) : Prop := s.pending = false

/-- The calls of the quiet part: `k` and `h`, a set closed under the call graph that names no
primitive. -/
def ST (c : TCall) : Prop := c = .fn 2 ∨ c = .fn 3

/-- The frames of `k` and `h`. -/
def PT (fr : TFr) : Prop := fr.f = 2 ∨ fr.f = 3

/-- **The quiet hypothesis holds on `k` and `h` from quiet states**, although `main` reaches a
primitive and the handler (`toy_run`). -/
theorem toy_quietOn : QuietOn F I QT ST PT where
  poll _ _ _ s hq := by
    obtain ⟨t, p⟩ := s
    simp only [QT] at hq
    subst hq
    rfl
  prim c hc := by rcases hc with rfl | rfl <;> rfl
  init c hc := by
    rcases hc with rfl | rfl
    · exact ensures_pure (Or.inl rfl)
    · exact ensures_pure (Or.inr rfl)
  fstep fr hP := by
    obtain ⟨f, pc, acc⟩ := fr
    rcases hP with hf | hf <;> simp only at hf <;> subst hf
    · cases pc
      · exact ensures_pure ⟨Or.inr rfl, Or.inl rfl⟩
      · exact ensures_pure trivial
    · exact ensures_pure trivial
  resume _ _ hP := ensures_pure hP
  keeps_init c hc := by rcases hc with rfl | rfl <;> exact SemM.Preserves.pure' _
  keeps_fstep fr hP := by
    obtain ⟨f, pc, acc⟩ := fr
    rcases hP with hf | hf <;> simp only at hf <;> subst hf
    · cases pc <;> exact SemM.Preserves.pure' _
    · exact SemM.Preserves.pure' _
  keeps_resume _ _ _ := SemM.Preserves.pure' _

/-- **The hypothesis fails over every state**: where an entry is pending, the poll at `k`'s frame
enters the handler. -/
theorem toy_quietOn_all_vacuous : ¬ QuietOn F I (fun _ => True) ST PT := by
  intro h
  have hp := h.poll ⟨2, 0, 0⟩ (Or.inl rfl) o₀ { pending := true } trivial
  nomatch hp

/-! ## The refinements, both ways, on the quiet part -/

theorem ri : ∀ c, Reloc (F.init c) := by
  intro c
  cases c <;> exact reloc_pure _

theorem rf : ∀ fr, Reloc (F.fstep fr) := by
  intro fr
  simp only [F]
  split <;> first
    | exact reloc_pure _
    | exact reloc_bind (reloc_emit _) fun _ => reloc_pure _

theorem rr : ∀ fr r, Reloc (F.resume fr r) := fun _ _ => reloc_pure _

/-- Clearing or marking the pending flag commutes with the internal counter. -/
theorem reloc_setPending (b : Bool) :
    Reloc (modify fun s : TSt => { s with pending := b } : TM PUnit) :=
  reloc_modify fun _ _ => rfl

theorem rpoll : ∀ b, Reloc (I.poll b) := by
  intro _
  refine reloc_get_bind (fun _ _ => rfl) fun s => ?_
  cases s.pending
  · exact reloc_pure _
  · exact reloc_bind (reloc_setPending false) fun _ => reloc_pure _

theorem rprim : ∀ p, Reloc (I.primStep p) := by
  intro p
  cases p
  · exact reloc_bind (reloc_emit _) fun _ =>
      reloc_bind (reloc_setPending true) fun _ => reloc_pure _
  · exact reloc_bind (reloc_emit _) fun _ => reloc_pure _

theorem rleave : ∀ b r, Reloc (I.leave b r) := fun _ _ => reloc_pure _

/-- The wrapped toy refines the plain one frame-wise on the quiet part. -/
theorem toy_frameRefinedBy (U : Unit → Prop) :
    FrameRefinedBy (EntryCall ST) (EntryFrame PT) (· = ·) U (EqQ QT) F (withEntry F I) :=
  withEntry_frameRefinedBy F I QT ST PT toy_quietOn ri rf rr

/-- The plain toy refines the wrapped one frame-wise on the quiet part. -/
theorem toy_frameRefinedBy_rev (U : Unit → Prop) :
    FrameRefinedBy (fun c' c => EntryCall ST c c') (fun e f => EntryFrame PT f e) (· = ·) U
      (EqQ QT) (withEntry F I) F :=
  withEntry_frameRefinedBy_rev F I QT ST PT toy_quietOn ri rf rr rpoll rprim rleave

/-- `k`'s calls agree both ways from quiet states. -/
example (U : Unit → Prop) :
    RefinedBy U (· = ·) (EqQ QT) (callBig F (.fn 2)) (callBig (withEntry F I) (.fn 2)) ∧
      RefinedBy U (· = ·) (EqQ QT) (callBig (withEntry F I) (.fn 2)) (callBig F (.fn 2)) :=
  ⟨withEntry_callBig_refines F I QT ST PT toy_quietOn ri rf rr _ (Or.inl rfl),
    withEntry_callBig_refines_rev F I QT ST PT toy_quietOn ri rf rr rpoll rprim rleave _
      (Or.inl rfl)⟩

/-- A triple of `k`'s plain call from quiet states carries to the wrapped call. -/
example (U : Unit → Prop) {pre : Assn TSt Nat} {post : Nat → Assn TSt Nat}
    {EU : Unit → TSt → List Nat → Prop} {D : DivPost Nat} (hub : ∀ e s l, EU e s l → ¬ U e)
    (hpreQ : ∀ o s l, pre o s l → QT s)
    (hpreInt : ∀ i i' env s l, pre ⟨i, env⟩ s l → pre ⟨i', env⟩ s l)
    (hpostInt : ∀ a i i' env s l, post a ⟨i', env⟩ s l → post a ⟨i, env⟩ s l)
    (hsrc : Triple (callBig F (.fn 2)) pre post (EU, D)) :
    Triple (callBig (withEntry F I) (.fn 2)) pre post (EU, D) :=
  withEntry_triple (U := U) F I QT ST PT toy_quietOn ri rf rr _ (Or.inl rfl) hub hpreQ hpreInt
    hpostInt hsrc

/-- The event step of the wrapped toy simulates the plain one from the quiet configurations, which
the plain machine keeps. -/
example (o : Orc) :
    StepConjOn (QuietCfg QT ST PT) (SemM.machineStep F o) (SemM.machineStep (withEntry F I) o)
      liftCfgE id ∧ StepKeeps (SemM.machineStep F o) (QuietCfg QT ST PT) :=
  ⟨machineStep_withEntry_quiet F I QT ST PT toy_quietOn o, quietCfg_keeps toy_quietOn o⟩

/-! ## Hooks that never enter: the equation -/

/-- Hooks that name no primitive and never enter. -/
def I0 : EntryHooks TM TCall TFr Nat Unit where
  prim? _ := none
  primStep _ := pure (.inr 0)
  poll _ := pure none
  leave b _ := pure (.inl b)

/-- Transparency as an equation on the toy: `main`'s wrapped call is its plain call. -/
example : callBig (withEntry F I0) (.fn 0) = callBig F (.fn 0) :=
  callBig_withEntry_never F I0 (fun _ => rfl) (fun _ => rfl) _

end FrameWrapTests.EntryToy

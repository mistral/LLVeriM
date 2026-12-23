import FVM.Libraries.Concurrency.Pool.Run
import FVM.Core.Effects.Adequacy
import FVM.Core.Iteration.Laws
import FVM.Core.Trace.Map

/-!
# Conservative extension: a pool of one thread runs as that thread

A pool of one thread has that thread's trace (docs: pool, "A pool of one thread"). A
sequential program is a loop `iter st c₀` over `SemM` (docs: base layer, "A loop is a step
function"); as a pool program (`Prog.ofSeq`) its step makes no pool request (no spawn, join or
block), `.inl c` going on and `.inr r` finishing. **`run_single`**: the run of the pool of that
one thread, at the pool oracle `po`, is the run of the loop at the thread's oracle
`po.thr .root`, event for event (each tagged with the root id), to the end: the same result or
error, in the same final state, or the same divergence with the same stream, finite or infinite.
With the default `ext` the pool adds no memory event.

The proof is a lockstep simulation (`iter_sim`): the scheduler picks among the threads that can
move (`Cfg.pick`), so the one thread moves at every pool step, and the pool stops in the step
that finishes it. The event map is a morphism of the trace base that commutes with `iter`
(`T.mapEv_iterMorph`, `FVM.Core.Trace.Map`; docs: base layer, "Changing the monad under a loop").
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-! ## A sequential program as a pool program -/

/-- The end of a sequential loop's step: `.inl c` goes on, `.inr r` finishes. -/
def Next.ofSum : C ⊕ R → Next σ μ C R
  | .inl c => .cont c
  | .inr r => .done r

/-- **A sequential program for the pool**: the loop body `st`, with no pool request and no memory
event; `κ` classifies its errors (`Prog.kind`, which only the rules for what follows undefined
behaviour read). The default, every error `ub` (`Prog.defaultKind`), is `Prog.kind`'s; an instance
whose errors are not all undefined behaviour (an exit, a trap, an instruction set's fatal fault)
passes its own classifier, and `run_single` holds for every one. -/
def Prog.ofSeq (L : Lens σ μ) (st : C → SemM ε σ E (C ⊕ R)) (κ : ε → ErrKind := Prog.defaultKind) :
    Prog σ μ ε E C R M :=
  { L, step := fun _ c => Next.ofSum <$> st c, kind := κ }

@[simp] theorem Prog.ofSeq_L (L : Lens σ μ) (st : C → SemM ε σ E (C ⊕ R)) {κ : ε → ErrKind} :
    (Prog.ofSeq (M := M) L st κ).L = L := rfl

theorem Prog.ofSeq_run (L : Lens σ μ) (st : C → SemM ε σ E (C ⊕ R)) {κ : ε → ErrKind} (i : Tid)
    (c : C) (o : Orc) (s : σ) : ((Prog.ofSeq (M := M) L st κ).step i c).run o s =
      (fun q => (q.1.map Next.ofSum, q.2)) <$> (st c).run o s :=
  SemM.run_map _ _ _ _

/-- An event of the start's thread. -/
def tag0 (e : E) : Ev E M := (.root, .ev e)

/-- The end of a pool of one thread, read as the thread's: its result or error, in its language
state (`Cfg.stateOf`). -/
def Out.single (p : Prog σ μ ε E C R M) : Out σ μ ε E C R → Option (Except ε R × σ)
  | (.ok (), k) =>
    match k.thr with
    | [th] =>
      match th.status with
      | .done r => some (.ok r, k.stateOf p th)
      | _ => none
    | _ => none
  | (.error (_, .err e), k) =>
    match k.thr with
    | [th] => some (.error e, k.stateOf p th)
    | _ => none
  | (.error (_, .join _ _), _) => none
  | (.error (_, .bar _ _), _) => none

/-- A pool step of the start's thread alone, running: that thread moves. -/
theorem poolStep_one (p : Prog σ μ ε E C R M) (po : POrc) (n : Nat) (m : μ) (th : Thr σ μ E C R)
    {c : C} (hid : th.id = .root) (hc : th.status = .run c) :
    poolStep p po (n, ⟨m, [th], [], []⟩) = onMove n .root <$>
      (Cfg.answerT p ⟨m, [th], [], []⟩ .root th
        ((p.step .root c).run (po.thr .root) (p.L.set m th.st)) : T (Ev E M) _) := by
  simp [poolStep, Cfg.pick, Cfg.readyList, Cfg.ready, Cfg.get, hc, hid, move, Cfg.stateOf,
    Nat.mod_one]

/-- The one-thread configuration at control `c` in state `s`, with history `h`. -/
def oneCfg (L : Lens σ μ) (h : List E) (c : C) (s : σ) : Cfg σ μ E C R :=
  ⟨L.get s, [{ id := .root, st := s, status := .run c, hist := h }], [], []⟩

/-- **Conservative extension**: the pool of one sequential thread runs as the thread, at the
thread's oracle `po.thr .root`, every event tagged with the start's thread: the same trace (finite,
or the whole stream of a divergence), the same result or error, the same final state, whatever the
classification of the errors (`κ`). -/
theorem run_single (L : Lens σ μ) (st : C → SemM ε σ E (C ⊕ R)) (po : POrc) (s : σ) (c₀ : C)
    (κ : ε → ErrKind := Prog.defaultKind) :
    Out.single (Prog.ofSeq (M := M) L st κ) <$> run (Prog.ofSeq L st κ) po (Cfg.init (L.get s) s c₀)
      = some <$> T.mapEv (tag0 (M := M)) ((iter st c₀).run (po.thr .root) s) := by
  rw [SemM.run_iter, (T.mapEv_iterMorph tag0).map_iter, run, map_eq_pure_bind, map_eq_pure_bind,
    congrFun (iter_natural _ _) (0, _), congrFun (iter_natural _ _) (c₀, s)]
  refine iter_sim (fun (x : Nat × Cfg σ μ E C R) (y : C × σ) => ∃ h, x.2 = oneCfg L h y.1 y.2)
    _ _ ?_ (0, Cfg.init (L.get s) s c₀) (c₀, s) ⟨[], rfl⟩
  rintro ⟨n, k⟩ ⟨c, s₁⟩ ⟨h, hk⟩
  simp only at hk
  subst hk
  have pool : ∀ {β : Type} (y : (Nat × Cfg σ μ E C R) ⊕ Out σ μ ε E C R → T (Ev E M) β),
      (poolStep (Prog.ofSeq (M := M) L st κ) po (n, oneCfg L h c s₁) >>= y) =
      ((onMove n .root <$> (Cfg.answerT (Prog.ofSeq L st κ) (oneCfg L h c s₁) .root
        { id := .root, st := s₁, status := .run c, hist := h }
        ((fun q => (q.1.map Next.ofSum, q.2)) <$> (st c).run (po.thr .root) s₁) :
          T (Ev E M) _)) >>= y) := by
    intro β y
    rw [oneCfg, poolStep_one _ po n _ _ rfl rfl]
    simp only [Prog.ofSeq_L, L.set_get, Prog.ofSeq_run]
  cases hr : (st c).run (po.thr .root) s₁ with
  | div t =>
    refine ⟨.div (t.map tag0), ?_, ?_⟩
    · rw [pool, hr]; rfl
    · simp only [SemM.cstep, hr]; rfl
  | ret l q =>
    obtain ⟨r, s'⟩ := q
    cases r with
    | error e =>
      refine ⟨.ret (l.map tag0) (.inr (some (.error e, s'))), ?_, ?_⟩
      · rw [pool, hr]
        simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Out.single, Cfg.save,
          Cfg.stateOf, L.set_get, tagEv, tagMem, tagAccs, tag0, Prog.ofSeq, oneCfg, Cfg.upd]
      · simp only [SemM.cstep, hr]
        simp [T.map_ret, route, T.mapEv]
    | ok x =>
      cases x with
      | inr v =>
        refine ⟨.ret (l.map tag0) (.inr (some (.ok v, s'))), ?_, ?_⟩
        · rw [pool, hr]
          simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, Out.single, Cfg.after,
            Cfg.save, Cfg.stateOf, L.set_get, tagEv, tagMem, tagAccs, tag0, Prog.ofSeq, Next.ofSum,
            Next.fault, Next.evs, Next.child, Next.status, Cfg.readyList, Cfg.ready, oneCfg,
            Cfg.upd, Cfg.get, Next.kids]
        · simp only [SemM.cstep, hr]
          simp [T.map_ret, route, T.mapEv]
      | inl c' =>
        refine ⟨.ret (l.map tag0) (.inl ⟨((n + 1, oneCfg L (h ++ l) c' s'), (c', s')),
          ⟨h ++ l, rfl⟩⟩), ?_, ?_⟩
        · rw [pool, hr]
          simp [T.map_ret, Except.map, Cfg.answerT, Cfg.answer, onMove, oneCfg, Cfg.after, Cfg.save,
            tagEv, tagMem, tagAccs, tag0, Prog.ofSeq, Next.ofSum, Next.fault, Next.evs, Next.child,
            Next.status, Cfg.readyList, Cfg.ready, Cfg.upd, Cfg.get, Next.kids]
        · simp only [SemM.cstep, hr]
          simp [T.map_ret, route, T.mapEv]

end FVM.Concurrency

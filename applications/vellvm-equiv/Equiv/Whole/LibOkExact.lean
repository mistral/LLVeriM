import Equiv.Whole.Defs

/-!
# The position-exact succeeding oracles `LibOk'`

`LibOk` (`Whole/Defs.lean`) is **pointwise**: every internal answer `≠ 1` and every environment
answer `0`. That excludes the oracle choices of D-0047 (a library call that fails in LLVM2Lean,
never in Vellvm) at every position, and also every unrelated choice: block placements answer `1`
(`chooseInt` in allocas, globals, `heapAlloc`'s placement), every non-zero environment answer.
Within F4 that is harmless (addresses are unobservable); at F6 a placement is observable, so
`LibOk` must not be reused there.

`LibOk' m file o` excludes **only** the D-0047 choices, at the positions where LLVM2Lean's run
reads them. It quantifies over the configurations of `runL`'s machine (`ReachL`: the set-up
`mainSetupG`, then `Exec.machineT {}` steps, which is `runL`'s `runSetup` unfolded, `Exec.lean`:51,
`Run.lean`:119), and constrains the step of a built-in's environment frame on its first step
(`envStep`, `Sem/Env.lean`:105-149; paths under `../../llvm2lean/LLVM2Lean/IR/`):

* `malloc`: if the step reads an internal answer, the first one it reads, at index
  `n := tick s .int`, is `Libc.allocSucceeds`' (`Sem/Libc/Base.lean`:136, `allocOk` :153,
  `heapAlloc` `Sem/Libc/Stdlib.lean`:24-28; `Libc.prelude` and `withLimits` read no answer):
  `o.int n ≠ 1`. The placement answer after it is unconstrained.
* `puts`/`putchar` (`Sem/Libc/Stdio.lean`:28-43): if the step reads an environment answer, the
  first one, at `n := tick s .env`, is `outEnd?`'s (`Base.lean`:636): `outAct e.attrs (o.env n)` is
  neither `abort` (a trap) nor `spin` (the call never returns); if it reads a second one, at
  `n + 1`, it is `writeOrFail`'s (`Base.lean`:203; the written text is never empty: `puts` appends
  `'\n'`, `putchar` writes one byte): `o.env (n + 1)` is even (odd is EOF, with a prefix written).

"Reads" is "the step moves the counter past the index" (counters never move back: `TickRead`,
`IR/Concurrency/Bind/TicksSem.lean`). A step that ends in UB before the choice (poison argument,
`memory(...)`), a started frame (a `hang` stepping again) and exit processing constrain nothing.
`calloc`, `realloc`, `printf` and C++'s `new` read the same kinds of choices but are outside F4
(`FragmentX.libDecls`); `LibOk'` does not constrain them, so it must be extended before a fragment
admits them.

Results:
* `libOk_libOk'`: `LibOk → LibOk'` (the pointwise set is contained in the exact one).
* `libStepOk_iff_not_failStep`, `not_libOk'`: **the converse**. Not `LibOk'` gives a reached
  configuration whose step reads one of the D-0047 failing answers (`FailStep`), a theorem about
  LLVM2Lean's run; `failStep_effect_stmt` states what that step then does (`malloc` returns no
  block but null, an output call traps, hangs or returns `EOF`).
* `E1ok'`, `E1ok'.E1ok`, `E1ok'.E2`, `E1ok'.E3`: E1 at the `LibOk'` oracles.
* `Equiv.Whole.LibOkExactF4.equiv_F4'_stmt` (`Whole/LibOkExactF4.lean`): `equiv_F4` at `LibOk'`.
* `Equiv.Whole.LibOkExactExamples` : the acceptance instance (a `LibOk'` oracle that is not `LibOk`).
-/

namespace Equiv.Whole

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap)

/-- **The configurations of `runL m f args o`'s machine**: the call the set-up `mainSetupG`
returns above the start frame (`rootStack`), then every configuration one `machineT {}` step
reaches. `runL` is `Exec.finish` after `runSetup {} m (mainSetupG m f args)`, whose machine is
`runM (sem {} m) = iter (mstep (sem {} m))`, stepped at fixed oracles by `machineT`. -/
inductive ReachL (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) : MCfg → Prop
  | start {l : List Event} {c : CallTarget} {s : St} :
      (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      ReachL m f args o (.call c rootStack, s)
  | step {x x' : MCfg} {l : List Event} :
      ReachL m f args o x → machineT {} m o x = .ret l (.inl x') → ReachL m f args o x'

/-- The state after a machine step, whichever way it ends. -/
def postSt : MCfg ⊕ MEnd → St
  | .inl (_, s) => s
  | .inr (_, s) => s

/-- **The D-0047 condition on one step** of a built-in `dc` in environment frame `e`, from state
`s` to state `s'`: the choices of the module docstring, each only if the step reads it. -/
def LibChoiceOk (o : Orc) (e : EnvFrame) (dc : Decl) (s s' : St) : Prop :=
  match dc.builtin? with
  | some .malloc => HasTicks.tick s .int < HasTicks.tick s' .int → o.int (HasTicks.tick s .int) ≠ 1
  | some .puts | some .putchar =>
      (HasTicks.tick s .env < HasTicks.tick s' .env →
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .abort ∧
        Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) ≠ .spin) ∧
      (HasTicks.tick s .env + 1 < HasTicks.tick s' .env →
        o.env (HasTicks.tick s .env + 1) % 2 = 0)
  | _ => True

/-- **The step of `x` at `o` takes no D-0047 failure**: when `x` runs the first step of an
environment frame (not started, not in exit processing) of a declaration `dc`, and that step
finishes at `o` (`machineT`), `LibChoiceOk` holds of it. Other configurations: no condition. -/
def LibStepOk (m : Module) (o : Orc) : MCfg → Prop
  | (.exec (.env e) st, s) =>
      e.exit = none → e.started = false → ∀ dc, m.decls[e.decl]? = some dc →
        ∀ l y, machineT {} m o (.exec (.env e) st, s) = .ret l y →
          LibChoiceOk o e dc s (postSt y)
  | _ => True

/-- **The position-exact succeeding oracles**: at every configuration of the
run `llvm2lean-run` makes (`startL`, `ReachL`), the step takes none of D-0047's failing answers.
Only those positions are constrained; every other answer (placements, the answers of other
external calls) is free. -/
def LibOk' (m : Module) (file : String) (o : Orc) : Prop :=
  ∀ f args, startL m file = some (f, args) → ∀ x, ReachL m f args o x → LibStepOk m o x

/-- **The D-0047 failure, positively**: a step of `x` that reads one of the failing answers. -/
def FailStep (m : Module) (o : Orc) (x : MCfg) : Prop :=
  ∃ e st s dc l y, x = (.exec (.env e) st, s) ∧ e.exit = none ∧ e.started = false ∧
    m.decls[e.decl]? = some dc ∧ machineT {} m o x = .ret l y ∧ ¬ LibChoiceOk o e dc s (postSt y)

/-! ## `LibOk` is contained in `LibOk'` -/

/-- `outAct` of the answer `0` is `ret` (`EnvAct.ofAnswer 0 = .ret`, always allowed). -/
theorem outAct_zero (a : FnAttrs) : Libc.outAct a 0 = .ret := by
  simp [Libc.outAct, EnvAct.decode, EnvAct.ofAnswer]

/-- Under `LibOk`'s two pointwise conjuncts every step's D-0047 condition holds. -/
theorem libChoiceOk_of_pointwise {o : Orc} (hi : ∀ n, o.int n ≠ 1) (he : ∀ n, o.env n = 0)
    (e : EnvFrame) (dc : Decl) (s s' : St) : LibChoiceOk o e dc s s' := by
  unfold LibChoiceOk
  split
  · exact fun _ => hi _
  · refine ⟨fun _ => ?_, fun _ => by rw [he]⟩
    rw [he, outAct_zero]; exact ⟨by decide, by decide⟩
  · refine ⟨fun _ => ?_, fun _ => by rw [he]⟩
    rw [he, outAct_zero]; exact ⟨by decide, by decide⟩
  · trivial

/-- **`LibOk → LibOk'`**: the pointwise oracles are position-exact ones. -/
theorem libOk_libOk' {m : Module} {file : String} {o : Orc} (h : LibOk m file o) :
    LibOk' m file o := by
  intro f args _ x _
  obtain ⟨ms, s⟩ := x
  cases ms with
  | exec fr st' =>
    cases fr with
    | env e => exact fun _ _ dc _ l y _ => libChoiceOk_of_pointwise h.1 h.2 e dc s (postSt y)
    | fn _ => trivial
  | call _ _ => trivial
  | ret _ _ => trivial

/-! ## The converse: off `LibOk'`, the run reads a failing answer -/

theorem libStepOk_iff_not_failStep (m : Module) (o : Orc) (x : MCfg) :
    LibStepOk m o x ↔ ¬ FailStep m o x := by
  obtain ⟨ms, s⟩ := x
  constructor
  · rintro h ⟨e, st', s', dc, l, y, hx, hex, hst, hd, hm, hn⟩
    cases hx
    exact hn (h hex hst dc hd l y hm)
  · intro h
    cases ms with
    | exec fr st' =>
      cases fr with
      | env e =>
        intro hex hst dc hd l y hm
        exact Classical.byContradiction fun hn => h ⟨e, st', s, dc, l, y, rfl, hex, hst, hd, hm, hn⟩
      | fn _ => trivial
    | call _ _ => trivial
    | ret _ _ => trivial

/-- **The converse (literal)**: an oracle that is not `LibOk'` makes `llvm2lean-run`'s run of `m`
reach a configuration whose step reads one of D-0047's failing answers: `malloc`'s
`allocSucceeds` answer `1`, an output call's `outEnd?` answer that decodes to `abort`/`spin`, or its
`writeOrFail` answer odd. -/
theorem not_libOk' {m : Module} {file : String} {o : Orc} (h : ¬ LibOk' m file o) :
    ∃ f args, startL m file = some (f, args) ∧ ∃ x, ReachL m f args o x ∧ FailStep m o x := by
  refine Classical.byContradiction fun hn => h fun f args hs x hx => ?_
  exact (libStepOk_iff_not_failStep m o x).2 fun hf => hn ⟨f, args, hs, x, hx, hf⟩

/-- `LibOk'` is exactly "no reached step reads a failing answer". -/
theorem libOk'_iff {m : Module} {file : String} {o : Orc} :
    LibOk' m file o ↔ ∀ f args, startL m file = some (f, args) →
      ∀ x, ReachL m f args o x → ¬ FailStep m o x :=
  ⟨fun h f a hs x hx => (libStepOk_iff_not_failStep m o x).1 (h f a hs x hx),
   fun h f a hs x hx => (libStepOk_iff_not_failStep m o x).2 (h f a hs x hx)⟩

/-- **What a failing step does** (statement): at a `FailStep`, if
the frame's built-in is `malloc`, the step returns no pointer but null (`heapAlloc`'s `ok = false`:
`Mem.malloc` gives `Ptr.null`); if it is `puts`/`putchar`, then either the step returns `EOF`
(`Libc.eof`, a `writeOrFail` error), or it returns no value at all (`outEnd?`: the trap, or the
frame stays, `started`, for the hang). The step may instead end in an outcome its later checks
raise (`builtinResult`, `Libc.pending`); it never returns a fresh block or a successful write. -/
def failStep_effect_stmt : Prop :=
  ∀ (m : Module) (o : Orc) (e : EnvFrame) (st : List CallFrame) (s : St) (dc : Decl)
    (l : List Event) (y : MCfg ⊕ MEnd),
    FailStep m o (.exec (.env e) st, s) → m.decls[e.decl]? = some dc →
    machineT {} m o (.exec (.env e) st, s) = .ret l y →
    (dc.builtin? = some .malloc →
      ∀ v st' s', y = .inl (.ret (.ret v) st', s') → v = .ptr (.val Ptr.null)) ∧
    ((dc.builtin? = some .puts ∨ dc.builtin? = some .putchar) →
      ∀ v st' s', y = .inl (.ret (.ret v) st', s') → v = Libc.eof)

/-! ## E1 at the position-exact oracles -/

/-- **E1 at the position-exact succeeding oracles**: `E1ok` with `LibOk` replaced by `LibOk'`.
Since `LibOk ⊆ LibOk'`, it is stronger than `E1ok` (`E1ok'.E1ok`). -/
def E1ok' (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ ∀ o, LibOk' m file o → Agree (RetRel ι) oV (ObsL (runL m f args o))

theorem E1.E1ok' {ι p m file} (h : E1 ι p m file) : E1ok' ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, fun o _ => hA o⟩

theorem E1ok'.E1ok {ι p m file} (h : E1ok' ι p m file) : E1ok ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, fun o ho => hA o (libOk_libOk' ho)⟩

theorem E1ok'.E2 {ι p m file} (h : E1ok' ι p m file) : E2 ι p m file := h.E1ok.E2

theorem E1ok'.E3 {ι p m file} (h : E1ok' ι p m file) : E3 ι p m file := h.E1ok.E3


/-! ## A checker for one deterministic run

`ReachL` is the orbit of one function (`stepL`) from one start (`startCfg`): the run is
deterministic at fixed oracles. So `LibOk'` at one oracle is decided along that run, when it ends
within a bound (`libOk'_of_check`); the acceptance instance (`LibOkExactExamples`) is checked so,
in the kernel. -/

namespace LibOkExact

/-- The configuration the set-up returns, above the start frame. -/
def startCfg (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) : Option MCfg :=
  match (mainSetupG m f args).run o St.init with
  | .ret _ (.ok c, s) => some (.call c rootStack, s)
  | _ => none

/-- One machine step that continues. -/
def stepL (m : Module) (o : Orc) (x : MCfg) : Option MCfg :=
  match machineT {} m o x with
  | .ret _ (.inl x') => some x'
  | _ => none

/-- `LibChoiceOk`, as a Boolean. -/
def libChoiceOkB (o : Orc) (e : EnvFrame) (dc : Decl) (s s' : St) : Bool :=
  match dc.builtin? with
  | some .malloc =>
      !decide (HasTicks.tick s .int < HasTicks.tick s' .int) || o.int (HasTicks.tick s .int) != 1
  | some .puts | some .putchar =>
      (!decide (HasTicks.tick s .env < HasTicks.tick s' .env) ||
        (Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) != .abort &&
         Libc.outAct e.attrs (o.env (HasTicks.tick s .env)) != .spin)) &&
      (!decide (HasTicks.tick s .env + 1 < HasTicks.tick s' .env) ||
        o.env (HasTicks.tick s .env + 1) % 2 == 0)
  | _ => true

theorem libChoiceOkB_iff {o : Orc} {e : EnvFrame} {dc : Decl} {s s' : St} :
    libChoiceOkB o e dc s s' = true ↔ LibChoiceOk o e dc s s' := by
  unfold libChoiceOkB LibChoiceOk
  generalize dc.builtin? = b
  rcases b with _ | f
  · simp
  · cases f <;> simp [Decidable.imp_iff_not_or, Nat.not_lt]

theorem libChoiceOk_of_B {o : Orc} {e : EnvFrame} {dc : Decl} {s s' : St}
    (h : libChoiceOkB o e dc s s' = true) : LibChoiceOk o e dc s s' :=
  libChoiceOkB_iff.1 h

/-- `LibStepOk`, as a Boolean (the step computed once). -/
def libStepOkB (m : Module) (o : Orc) : MCfg → Bool
  | (.exec (.env e) st, s) =>
      match e.exit, e.started, m.decls[e.decl]? with
      | none, false, some dc =>
          match machineT {} m o (.exec (.env e) st, s) with
          | .ret _ y => libChoiceOkB o e dc s (postSt y)
          | .div _ => true
      | _, _, _ => true
  | _ => true

theorem libStepOk_of_B {m : Module} {o : Orc} {x : MCfg} (h : libStepOkB m o x = true) :
    LibStepOk m o x := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | exec fr st =>
    cases fr with
    | env e =>
      intro hex hst dc hd l y hm
      simp only [libStepOkB, hex, hst, hd, hm] at h
      exact libChoiceOk_of_B h
    | fn _ => trivial
  | call _ _ => trivial
  | ret _ _ => trivial

/-- Check `libStepOkB` along the run from `x`, for at most `k` configurations; `true` only if the
run stops continuing within them. -/
def checkRun (m : Module) (o : Orc) : Nat → MCfg → Bool
  | 0, _ => false
  | k + 1, x => libStepOkB m o x && match stepL m o x with
    | some x' => checkRun m o k x'
    | none => true

/-- The configurations reached from `x` by `stepL`. -/
inductive From (m : Module) (o : Orc) (x : MCfg) : MCfg → Prop
  | refl : From m o x x
  | step {y z : MCfg} : From m o x y → stepL m o y = some z → From m o x z

theorem From.head {m : Module} {o : Orc} {x x' y : MCfg} (hs : stepL m o x = some x')
    (h : From m o x' y) : From m o x y := by
  induction h with
  | refl => exact .step .refl hs
  | step _ h2 ih => exact .step ih h2

theorem From.cases_head {m : Module} {o : Orc} {x y : MCfg} (h : From m o x y) :
    y = x ∨ ∃ x', stepL m o x = some x' ∧ From m o x' y := by
  induction h with
  | refl => exact .inl rfl
  | step _ h2 ih =>
    rcases ih with rfl | ⟨x', h1, h3⟩
    · exact .inr ⟨_, h2, .refl⟩
    · exact .inr ⟨x', h1, .step h3 h2⟩

theorem checkRun_sound {m : Module} {o : Orc} :
    ∀ k x, checkRun m o k x = true → ∀ y, From m o x y → LibStepOk m o y := by
  intro k
  induction k with
  | zero => intro x h; simp [checkRun] at h
  | succ k ih =>
    intro x h y hy
    simp only [checkRun, Bool.and_eq_true] at h
    rcases hy.cases_head with rfl | ⟨x', hs, hy'⟩
    · exact libStepOk_of_B h.1
    · rw [hs] at h
      exact ih x' h.2 y hy'

theorem from_of_reachL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x0 : MCfg}
    (h0 : startCfg m f args o = some x0) {x : MCfg} (h : ReachL m f args o x) : From m o x0 x := by
  induction h with
  | start hr => simp [startCfg, hr] at h0; subst h0; exact .refl
  | step _ hm ih => exact .step ih (by simp [stepL, hm])

/-- **`LibOk'` decided along the run**: when `startL` gives `(f, args)`, and the run from the
set-up's configuration passes `checkRun` within `k` configurations, `o` is `LibOk'`. -/
theorem libOk'_of_check {m : Module} {file : String} {o : Orc} {f : FnId} {args : M (List Val)}
    (hs : startL m file = some (f, args)) (k : Nat) (x0 : MCfg)
    (h0 : startCfg m f args o = some x0) (hc : checkRun m o k x0 = true) : LibOk' m file o := by
  intro f' args' hs' x hx
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  exact checkRun_sound k x0 hc x (from_of_reachL h0 hx)

/-- The configurations reached along the run, as a list (at most `k`). -/
def runCfgs (m : Module) (o : Orc) : Nat → MCfg → List MCfg
  | 0, _ => []
  | k + 1, x => x :: match stepL m o x with
    | some x' => runCfgs m o k x'
    | none => []

theorem runCfgs_reachL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x0 : MCfg}
    (h0 : ReachL m f args o x0) : ∀ k x, From m o x0 x → ∀ y ∈ runCfgs m o k x, ReachL m f args o y := by
  intro k
  induction k with
  | zero => intro x _ y hy; simp [runCfgs] at hy
  | succ k ih =>
    intro x hx y hy
    have hrx : ReachL m f args o x := by
      clear hy ih
      induction hx with
      | refl => exact h0
      | step _ hs ih' =>
        unfold stepL at hs
        split at hs
        · cases hs; exact .step ih' (by assumption)
        · cases hs
    simp only [runCfgs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hrx
    · split at hy
      · exact ih _ (.step hx (by assumption)) y hy
      · simp at hy

theorem reachL_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x0 : MCfg}
    (h0 : startCfg m f args o = some x0) : ReachL m f args o x0 := by
  unfold startCfg at h0
  split at h0
  · cases h0; exact .start (by assumption)
  · cases h0

/-- **A failing step found along the run** (the converse's witness, decided): a configuration of
the run whose `libStepOkB` is `false` is a `FailStep`, so the oracle is not `LibOk'`. -/
theorem failStep_of_B {m : Module} {o : Orc} {x : MCfg} (h : libStepOkB m o x = false) :
    FailStep m o x := by
  obtain ⟨ms, s⟩ := x
  cases ms with
  | exec fr st =>
    cases fr with
    | env e =>
      cases hex : e.exit with
      | some _ => simp [libStepOkB, hex] at h
      | none =>
      cases hst : e.started with
      | true => simp [libStepOkB, hex, hst] at h
      | false =>
      cases hd : m.decls[e.decl]? with
      | none => simp [libStepOkB, hex, hst, hd] at h
      | some dc =>
      cases hm : machineT {} m o (.exec (.env e) st, s) with
      | div _ => simp [libStepOkB, hex, hst, hd, hm] at h
      | ret l y =>
        simp only [libStepOkB, hex, hst, hd, hm] at h
        refine ⟨e, st, s, dc, l, y, rfl, hex, hst, hd, hm, fun hok => ?_⟩
        rw [libChoiceOkB_iff.2 hok] at h
        cases h
    | fn _ => simp [libStepOkB] at h
  | call _ _ => simp [libStepOkB] at h
  | ret _ _ => simp [libStepOkB] at h

/-- **Not `LibOk'`, decided along the run**: a configuration of the run that fails `libStepOkB`
is a reached `FailStep`, so `o` is not `LibOk'` (the converse's witness, concretely). -/
theorem not_libOk'_of_check {m : Module} {file : String} {o : Orc} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) (k : Nat) (x0 : MCfg)
    (h0 : startCfg m f args o = some x0)
    (hc : (runCfgs m o k x0).any (fun x => !libStepOkB m o x) = true) : ¬ LibOk' m file o := by
  intro h
  obtain ⟨y, hy, hb⟩ := List.any_eq_true.1 hc
  have hr := runCfgs_reachL (reachL_start h0) k x0 .refl y hy
  have hf := failStep_of_B (by simpa using hb)
  exact (libStepOk_iff_not_failStep m o y).1 (h f args hs y hr) hf

/-- `checkRun` from the set-up's configuration (`false` if the set-up does not reach `main`'s
call). A closed Boolean, so a kernel `decide` instance needs no configuration literal. -/
def checkStart (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (k : Nat) : Bool :=
  match startCfg m f args o with
  | some x0 => checkRun m o k x0
  | none => false

/-- Some configuration of the run from the set-up's configuration fails `libStepOkB`. -/
def failStart (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (k : Nat) : Bool :=
  match startCfg m f args o with
  | some x0 => (runCfgs m o k x0).any (fun x => !libStepOkB m o x)
  | none => false

theorem libOk'_of_checkStart {m : Module} {file : String} {o : Orc} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) (k : Nat)
    (hc : checkStart m f args o k = true) : LibOk' m file o := by
  unfold checkStart at hc
  split at hc
  · exact libOk'_of_check hs k _ (by assumption) hc
  · cases hc

theorem not_libOk'_of_failStart {m : Module} {file : String} {o : Orc} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) (k : Nat)
    (hc : failStart m f args o k = true) : ¬ LibOk' m file o := by
  unfold failStart at hc
  split at hc
  · exact not_libOk'_of_check hs k _ (by assumption) hc
  · cases hc

end LibOkExact

end Equiv.Whole

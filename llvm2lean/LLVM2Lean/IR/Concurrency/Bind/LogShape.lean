import LLVM2Lean.IR.Sem.Sys.Ops
import Lean
import LLVM2Lean.IR.Concurrency.Bind.Whole
import FVM.Core.Effects.Walk.Registry
import FVM.Libraries.SyncObjects.Unfold

/-!
# The operations LLVM's thread steps append to the guessing heap's log

(docs: memory model and atomic orderings, "From whole runs to in-order runs")

The bridge between the whole-run and the in-order judgements over whole steps asks every step a
run of the thread program makes, as the pool answers it, to read before it writes but for the
updates of one access (`Lab.GrpReadsFirst` and `UpdOne`, `IR/Concurrency/Bind/Whole.lean`), which
follows from a condition on the operations each run of the thread step appends to the guessing
heap's log (`LlvmLogShape`): operations that may not leave the step, then at most one operation,
then operations that may not enter it (`OpsShape`), only operations that may not leave a step that
spawns. This module proves that condition by an induction over the semantics, in the style of
`IR/Concurrency/Bind/TicksSem.lean`, and states the bridge with it.

**What is proved, and on which steps.** `LlvmLogShape` quantifies over every control, and is false
of every module: a setup control (`TCtlG.init`) carries any computation, one that writes then reads
included (`LLVM2Lean/Tests/IR/Concurrency/Bind/LogShape.lean`, `not_llvmLogShape_empty`). The condition is
proved from every state, on the controls `CtlLog` admits (every control but a setup that does not
append a step's shape, as `CtlTicks` for the oracle reads, and the suspended frames `FrameOk`
admits), for the modules `ModOk` admits (`llvmLogShapeOn`, from `tstep_appends` and
`tstep_spawnOk`): every call's arguments and return have a step's shape (`callArgsOk`, checked
against every callee the module declares, so a call can be excluded by another function's `writable`
or `byval` parameters: no call passes two `writable` arguments, nor a `byval` one before a
`writable` one, since over this heap a store-back reads the bytes it stores back in the write pass,
`gStoreBack`, `argsShp`; no call passes a `byval` argument with a result that asks `dereferenceable`
bytes, `callResOk`; no intrinsic call's result asks any), decided by `Module.logOk`
(`Module.logOk_iff`). The check pass of a call's arguments only reads, and the write pass's shape is
the arguments' in turn (`evalCallArgs_appends`). The controls are kept by the runs from a start
whose setup appends a step's shape (`ReachMoves.good`: no step starts a setup, `tstep_ctlLog`), so
every move of a run that ends at its first fault has the step shape (`stopMoves_shape`), which is
what the bridge uses (`llvm_reports_stop_whole_iff_logShape`, under SC
`llvmSC_reports_stop_whole_iff_logShape`, under RC11 `llvmRC11_reports_stop_whole_iff_logShape`).

**`initializes` parameters have the shape.** A read through such a parameter of bytes the callee
has not yet written reads them as poison (`checkRead`, then the read, then `poisonInits`, which
writes nothing): reads, and at most a write. The effect check itself writes nothing (`checkEffect`), so the
summaries hold from every state, whatever shadows its activations carry. Admitting them gains the
log shape and the bridges between the judgements (`llvm_reports_stop_whole_iff_logShape`) for the
runs that stop before such a parameter is finalized, and no threaded safety claim:
* over the guessing heap, a normal return through such a parameter's shadow is `unsupported`
  (`finalizeInit`'s `.finalize`, `IR/Concurrency/Bind/Guess.lean`);
* `Module.SafeThreads` holds of no module a consistent run of which returns through such a
  parameter's shadow: the run ends `unsupported` there (`IR/Concurrency/Safety.lean`).

**Phases and shapes.** The operations of a step are read in order by a three-state automaton
(`OpPh`): `rd` while every operation so far may not leave the step, `wr` once one that may has been
read (the middle one, or the first of the writes), after which only operations that may not enter
may follow, and `bad` when one that may enter comes after that. Operations have the shape exactly
when the automaton started at `rd` does not end at `bad` (`opsShape_of_run`). What a computation
appends is summarised by a **shape** (`Shp`): where the automaton may end from each of the two good
phases. Five shapes occur: nothing (`Shp.nil`, the phases kept; a fence too, which neither enters
nor leaves), reads (`Shp.rd`), writes (`Shp.wr`), the shape of a step (`Shp.sh`) and anything
(`Shp.top`). The shape of a sequence is the composition (`Shp.seq`: reads then writes are a
step's shape, writes then reads anything).

**The summaries** (`LogS S x`, `LogAt S x s`): every run of `x` that terminates (by a value or an
error) ends with the log extended by operations of shape `S`. A spawning step's operations are
reads (`SpawnOk`).

**One registered lemma per definition** that runs in the monad, `X_appends : LogS S (X ..)`
(`@[semwalk]`: the walker's registry, `FVM/Core/Effects/Walk/Registry.lean`, keyed by the statement,
so the lemmas elaborate in parallel), proved by unfolding `X` and closing the goal with `log_shape`,
whose step (`log_step`) chooses the rule by the head of the computation and finds a definition's
lemma in the registry (`appendsLemmas`); at a bind it computes the shape of the first part
(`synthShp`: the lemmas' shapes, sequences, the join of branches, loops) and asks the rest for
what is left of the goal's shape (`Shp.res`). A shape given by the arguments (an argument's
attributes, `argCls`) is read off an equation or a bound in the context, and a
bind whose first part a hypothesis says what it returns (`Rets`) gives that to the rest (a callee's
parameters are among the module's, `Code.paramAttrs_rets`). A definition added to the semantics
needs its registered lemma before its callers (`log_step` stops at a head it has no rule for). The
shape is an index the walk computes, so `log_step` is a walker of its own over the shared registry,
not `semwalk`.
-/

open Lean Elab Tactic Meta

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
variable {w : Who}

/-! ## Phases -/

/-- **Where the operations of a step have got to**, read in order (module doc). -/
inductive OpPh where
  /-- every operation so far may not leave the step -/
  | rd
  /-- one that may leave has been read: only operations that may not enter may follow -/
  | wr
  /-- an operation that may enter came after one that may leave -/
  | bad
  deriving DecidableEq, Repr, Inhabited

namespace OpPh

/-- The phases in order. -/
def rank : OpPh → Nat
  | rd => 0
  | wr => 1
  | bad => 2

instance : LE OpPh := ⟨fun a b => a.rank ≤ b.rank⟩

instance (a b : OpPh) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- The later of two phases. -/
def max : OpPh → OpPh → OpPh
  | bad, _ | _, bad => bad
  | wr, _ | _, wr => wr
  | rd, rd => rd

/-- **One operation read**: from `rd`, one that may not leave keeps `rd`; from `wr`, one that may
not enter keeps `wr`. -/
def next : OpPh → BOp → OpPh
  | rd, o => bif o.noLeave then rd else wr
  | wr, o => bif o.noEnter then wr else bad
  | bad, _ => bad

/-- The phase after the operations `ops`. -/
def run (p : OpPh) (ops : List BOp) : OpPh := ops.foldl next p

theorem le_refl (a : OpPh) : a ≤ a := Nat.le_refl _

theorem le_of_ble {a b : OpPh} (h : Nat.ble a.rank b.rank = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem le_trans {a b c : OpPh} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

theorem next_mono {p q : OpPh} (h : p ≤ q) (o : BOp) : next p o ≤ next q o := by
  revert h
  cases hl : o.noLeave <;> cases he : o.noEnter <;> cases p <;> cases q <;>
    simp only [next, hl, he, Bool.cond_true, Bool.cond_false] <;> decide

theorem le_next (p : OpPh) (o : BOp) : p ≤ next p o := by
  cases hl : o.noLeave <;> cases he : o.noEnter <;> cases p <;>
    simp only [next, hl, he, Bool.cond_true, Bool.cond_false] <;> decide

theorem run_cons (p : OpPh) (o : BOp) (l : List BOp) : run p (o :: l) = run (next p o) l := rfl

theorem run_append (p : OpPh) (l₁ l₂ : List BOp) : run p (l₁ ++ l₂) = run (run p l₁) l₂ :=
  List.foldl_append ..

theorem run_bad (l : List BOp) : run bad l = bad := by
  induction l with
  | nil => rfl
  | cons o l ih => exact ih

theorem run_mono {p q : OpPh} (h : p ≤ q) (l : List BOp) : run p l ≤ run q l := by
  induction l generalizing p q with
  | nil => exact h
  | cons o l ih => exact ih (next_mono h o)

theorem le_run (p : OpPh) (l : List BOp) : p ≤ run p l := by
  induction l generalizing p with
  | nil => exact le_refl p
  | cons o l ih => exact le_trans (le_next p o) (ih _)

/-- From `wr`, operations that do not end at `bad` may not enter. -/
theorem noEnter_of_run_wr {l : List BOp} (h : run wr l ≤ wr) : ∀ o ∈ l, o.noEnter = true := by
  induction l with
  | nil => intro _ h; cases h
  | cons o l ih =>
    intro o' ho
    rw [run_cons] at h
    cases he : o.noEnter with
    | false =>
      simp only [next, he, Bool.cond_false, run_bad] at h
      exact absurd h (by decide)
    | true =>
      simp only [next, he, Bool.cond_true] at h
      rcases List.mem_cons.mp ho with rfl | ho
      · exact he
      · exact ih h o' ho

/-- From `rd`, operations that end at `rd` may not leave. -/
theorem noLeave_of_run_rd {l : List BOp} (h : run rd l ≤ rd) : ∀ o ∈ l, o.noLeave = true := by
  induction l with
  | nil => intro _ h; cases h
  | cons o l ih =>
    intro o' ho
    rw [run_cons] at h
    cases he : o.noLeave with
    | false =>
      simp only [next, he, Bool.cond_false] at h
      exact absurd (le_trans (le_run wr l) h) (by decide)
    | true =>
      simp only [next, he, Bool.cond_true] at h
      rcases List.mem_cons.mp ho with rfl | ho
      · exact he
      · exact ih h o' ho

end OpPh

/-- **Operations the automaton takes from `rd` to `wr` or before have the shape** (`OpsShape`):
those read while at `rd`, then the one that moved it to `wr`, then those that kept it there. -/
theorem opsShape_of_run {ops : List BOp} (h : OpPh.run .rd ops ≤ .wr) : OpsShape ops := by
  induction ops with
  | nil => exact ⟨[], [], [], rfl, by simp, by simp, by simp⟩
  | cons o l ih =>
    rw [OpPh.run_cons] at h
    cases he : o.noLeave with
    | true =>
      simp only [OpPh.next, he, Bool.cond_true] at h
      obtain ⟨rs, u, ws, rfl, hu, hr, hw⟩ := ih h
      refine ⟨o :: rs, u, ws, rfl, hu, fun o' ho => ?_, hw⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact he
      · exact hr o' ho
    | false =>
      simp only [OpPh.next, he, Bool.cond_false] at h
      exact ⟨[], [o], l, rfl, by simp, by simp, OpPh.noEnter_of_run_wr h⟩

/-! ## Shapes -/

/-- **The shape of what a computation appends**: the phase it may end at from `rd` (`fr`) and from
`wr` (`fw`). -/
structure Shp where
  /-- the latest phase from `rd` -/
  fr : OpPh
  /-- the latest phase from `wr` -/
  fw : OpPh
  deriving DecidableEq, Repr, Inhabited

namespace Shp

/-- Nothing that moves a phase: no operation, or fences. -/
abbrev nil : Shp := ⟨.rd, .wr⟩
/-- Operations that may not leave a step. -/
abbrev rd : Shp := ⟨.rd, .bad⟩
/-- Operations that may not enter a step. -/
abbrev wr : Shp := ⟨.wr, .wr⟩
/-- The shape of a step: reads, at most one operation, writes. -/
abbrev sh : Shp := ⟨.wr, .bad⟩
/-- Anything. -/
abbrev top : Shp := ⟨.bad, .bad⟩

/-- The phase a computation of shape `S` may end at from `p`. -/
def app (S : Shp) : OpPh → OpPh
  | .rd => S.fr
  | .wr => S.fw
  | .bad => .bad

instance : LE Shp := ⟨fun a b => a.fr ≤ b.fr ∧ a.fw ≤ b.fw⟩

instance (a b : Shp) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.fr ≤ b.fr ∧ a.fw ≤ b.fw))

/-- `a ≤ b`, as a test that evaluates with free variables around. -/
def ble (a b : Shp) : Bool := Nat.ble a.fr.rank b.fr.rank && Nat.ble a.fw.rank b.fw.rank

theorem le_of_ble {a b : Shp} (h : a.ble b = true) : a ≤ b := by
  simp only [ble, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩

/-- **Operations of shape `S`**: from `rd` and from `wr` the automaton ends within `S`. -/
def Has (S : Shp) (ops : List BOp) : Prop := OpPh.run .rd ops ≤ S.fr ∧ OpPh.run .wr ops ≤ S.fw

/-- **First `a`, then `b`.** -/
def seq (a b : Shp) : Shp := ⟨b.app a.fr, b.app a.fw⟩

/-- **Either.** -/
def sup (a b : Shp) : Shp := ⟨a.fr.max b.fr, a.fw.max b.fw⟩

/-- **Any number of times**: the shape itself when it is idempotent, else anything. -/
def star (a : Shp) : Shp := if a.seq a ≤ a ∧ nil ≤ a then a else top

/-- The five shapes, latest first. -/
def all : List Shp := [top, sh, wr, rd, nil]

/-- **What is left of `S` after `a`**: the latest `b` with `a` then `b` within `S` (the join of
those that are, which is one, `seq` distributing over `sup`). -/
def res (S a : Shp) : Shp :=
  (all.filter fun b => (a.seq b).ble S).foldl sup nil

theorem le_refl (a : Shp) : a ≤ a := ⟨OpPh.le_refl _, OpPh.le_refl _⟩

theorem le_trans {a b c : Shp} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨OpPh.le_trans h₁.1 h₂.1, OpPh.le_trans h₁.2 h₂.2⟩

theorem Has.app {S : Shp} {l : List BOp} (h : S.Has l) : ∀ p, OpPh.run p l ≤ S.app p
  | .rd => h.1
  | .wr => h.2
  | .bad => by rw [OpPh.run_bad]; exact OpPh.le_refl _

theorem Has.mono {S T : Shp} {l : List BOp} (h : S.Has l) (hle : S ≤ T) : T.Has l :=
  ⟨OpPh.le_trans h.1 hle.1, OpPh.le_trans h.2 hle.2⟩

theorem Has.seq {a b : Shp} {l₁ l₂ : List BOp} (h₁ : a.Has l₁) (h₂ : b.Has l₂) :
    (a.seq b).Has (l₁ ++ l₂) := by
  have key : ∀ p q, OpPh.run p l₁ ≤ q → OpPh.run p (l₁ ++ l₂) ≤ b.app q := fun p q hp => by
    rw [OpPh.run_append]
    exact OpPh.le_trans (OpPh.run_mono hp l₂) (h₂.app q)
  exact ⟨key .rd a.fr h₁.1, key .wr a.fw h₁.2⟩

theorem nil_has : nil.Has [] := ⟨OpPh.le_refl _, OpPh.le_refl _⟩

theorem has_nil {S : Shp} (h : nil ≤ S) : S.Has [] := nil_has.mono h

/-- **Operations of a step's shape have the shape** (`OpsShape`). -/
theorem Has.opsShape {ops : List BOp} (h : sh.Has ops) : OpsShape ops := opsShape_of_run h.1

/-- **Operations of the shape of reads may not leave a step.** -/
theorem Has.noLeave {ops : List BOp} (h : rd.Has ops) : ∀ o ∈ ops, o.noLeave = true :=
  OpPh.noLeave_of_run_rd h.1

end Shp

namespace Shp

theorem le_sup_left (a b : Shp) : a ≤ a.sup b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem le_sup_right (a b : Shp) : b ≤ a.sup b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

theorem seq_nil_le (S : Shp) : S.seq nil ≤ S := by
  obtain ⟨a, b⟩ := S; cases a <;> cases b <;> decide

theorem nil_seq_le (S : Shp) : nil.seq S ≤ S := by
  obtain ⟨a, b⟩ := S; cases a <;> cases b <;> decide

end Shp

/-! ## The summaries -/

section Summaries
variable {pick : Pick}

/-- **From state `s`, `x` appends operations of shape `S`**: every run of `x` that terminates
(by a value or an error) ends with the log extended by operations of shape `S`. -/
def LogAt {α : Type} (S : Shp) (x : MG (GMem pick) α) (s : StG (GMem pick)) : Prop :=
  ∀ o l r s₁, x.run o s = .ret l (r, s₁) → ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧ S.Has ops

/-- **`x` appends operations of shape `S`**, from every state (`LogAt`). -/
def LogS {α : Type} (S : Shp) (x : MG (GMem pick) α) : Prop := ∀ s, LogAt S x s

namespace LogAt
variable {α β : Type} {S a b : Shp} {s : StG (GMem pick)}

theorem mono {x : MG (GMem pick) α} (h : LogAt a x s) (hle : a ≤ S) : LogAt S x s :=
  fun o l r s₁ hr =>
    let ⟨ops, h2, h3⟩ := h o l r s₁ hr
    ⟨ops, h2, h3.mono hle⟩

/-- A computation that appends nothing. -/
theorem of_keep {x : MG (GMem pick) α} (hS : Shp.nil ≤ S)
    (h : ∀ o l r s₁, x.run o s = .ret l (r, s₁) → s₁.mem.log = s.mem.log) : LogAt S x s :=
  fun o l r s₁ hr => ⟨[], by rw [h o l r s₁ hr, List.append_nil], Shp.has_nil hS⟩

theorem pure (v : α) (hS : Shp.nil ≤ S) : LogAt S (Pure.pure v : MG (GMem pick) α) s :=
  of_keep hS fun _ _ _ _ h => by cases h; rfl

theorem throw (e : Outcome) (hS : Shp.nil ≤ S) : LogAt S (MonadExcept.throw e : MG (GMem pick) α) s :=
  of_keep hS fun _ _ _ _ h => by cases h; rfl

theorem get (hS : Shp.nil ≤ S) : LogAt S (MonadState.get : MG (GMem pick) (StG (GMem pick))) s :=
  of_keep hS fun _ _ _ _ h => by cases h; rfl

theorem set {s' : StG (GMem pick)} (hS : Shp.nil ≤ S)
    (hl : s'.mem.log = s.mem.log) : LogAt S (MonadStateOf.set s' : MG (GMem pick) PUnit) s :=
  of_keep hS fun _ _ _ _ hr => by cases hr; exact hl

/-- A `set` that appends `ops` to the log. -/
theorem set_log {s' : StG (GMem pick)} (ops : List BOp) (hS : S.Has ops)
    (hl : s'.mem.log = s.mem.log ++ ops) :
    LogAt S (MonadStateOf.set s' : MG (GMem pick) PUnit) s :=
  fun _ _ _ _ hr => by cases hr; exact ⟨ops, hl, hS⟩

theorem modify {f : StG (GMem pick) → StG (GMem pick)} (hS : Shp.nil ≤ S)
    (hl : (f s).mem.log = s.mem.log) :
    LogAt S (modify f : MG (GMem pick) PUnit) s :=
  of_keep hS fun _ _ _ _ hr => by cases hr; exact hl

theorem choose (k : ChoiceKind) (hS : Shp.nil ≤ S) :
    LogAt S (FVM.choose k : MG (GMem pick) Nat) s :=
  of_keep hS fun _ _ _ _ hr => by cases hr; rfl

theorem bind {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} (hx : LogAt a x s)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → LogAt b (f v) s₁)
    (hS : a.seq b ≤ S) (hb : Shp.nil ≤ b) : LogAt S (x >>= f) s := by
  intro o l r s₂ h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ops₁, hl₁, hs₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      cases h
      have hs := hs₁.seq (Shp.has_nil hb)
      rw [List.append_nil] at hs
      exact ⟨ops₁, hl₁, hs.mono hS⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret h
      obtain ⟨ops₂, hl₂, hs₂⟩ := hf o l₁ v s₁ hxr o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], (hs₁.seq hs₂).mono hS⟩

theorem tryCatch {x : MG (GMem pick) α} {h : Outcome → MG (GMem pick) α} (hx : LogAt a x s)
    (hh : ∀ o l e s₁, x.run o s = .ret l (.error e, s₁) → LogAt b (h e) s₁)
    (hS : a.seq b ≤ S) (hb : Shp.nil ≤ b) : LogAt S (tryCatch x h) s := by
  intro o l r s₂ hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    obtain ⟨ops₁, hl₁, hs₁⟩ := hx o l₁ r₁ s₁ hxr
    cases r₁ with
    | ok v =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      have hs := hs₁.seq (Shp.has_nil hb)
      rw [List.append_nil] at hs
      exact ⟨ops₁, hl₁, hs.mono hS⟩
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      obtain ⟨ops₂, hl₂, hs₂⟩ := hh o l₁ e s₁ hxr o l₂ r s₂ h₂
      exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], (hs₁.seq hs₂).mono hS⟩

theorem map {x : MG (GMem pick) α} {f : α → β} (hx : LogAt S x s) : LogAt S (f <$> x) s := by
  rw [map_eq_pure_bind]
  exact hx.bind (b := Shp.nil) (fun _ _ _ _ _ => pure _ (Shp.le_refl _)) (Shp.seq_nil_le S)
    (Shp.le_refl _)

/-- Reading the state, then going on from it. -/
theorem get_bind {f : StG (GMem pick) → MG (GMem pick) β} (hS : Shp.nil ≤ S)
    (hf : LogAt S (f s) s) : LogAt S (MonadState.get >>= f) s :=
  (get (Shp.le_refl _)).bind (b := S) (fun _ _ _ _ h => by cases h; exact hf) (Shp.nil_seq_le S) hS

/-- **A bind whose first part returns values satisfying `Q`** (`Rets`): the continuation knows it. -/
theorem bind_rets {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} {Q : α → Prop}
    (hx : LogS a x) (hq : Rets Q x)
    (hf : ∀ o l v s₁, x.run o s = .ret l (.ok v, s₁) → Q v → LogAt b (f v) s₁)
    (hS : a.seq b ≤ S) (hb : Shp.nil ≤ b) : LogAt S (x >>= f) s :=
  (hx s).bind (fun o l v s₁ h => hf o l v s₁ h (hq o s l v s₁ h)) hS hb

/-- **A computation of `LogS` shape `a` within `S`.** -/
theorem mono_s {x : MG (GMem pick) α} (hx : LogS a x) (hle : a ≤ S) : LogAt S x s :=
  (hx s).mono hle

/-- **Either branch of an `if`**, each of shape `S`: taken whole, without `split` rewriting the
goal (`log_shape_ite`). -/
theorem ite_of {c : Prop} [Decidable c] {x y : MG (GMem pick) α} (hx : LogAt S x s)
    (hy : LogAt S y s) : LogAt S (if c then x else y) s := by
  split <;> assumption

end LogAt

namespace LogS
variable {α β γ : Type} {B : Shp}

/-- A shape given by an equation. -/
theorem of_eq {a a' : Shp} {x : MG (GMem pick) α} (h : a' = a) (hx : LogS a' x) : LogS a x :=
  h ▸ hx

theorem mono {a S : Shp} {x : MG (GMem pick) α} (hx : LogS a x) (hle : a ≤ S) : LogS S x :=
  fun s => (hx s).mono hle

theorem pure (v : α) : LogS Shp.nil (Pure.pure v : MG (GMem pick) α) :=
  fun _ => LogAt.pure v (Shp.le_refl _)

theorem bind {x : MG (GMem pick) α} {f : α → MG (GMem pick) β} {a b S : Shp} (hx : LogS a x)
    (hf : ∀ v, LogS b (f v)) (hS : a.seq b ≤ S) (hb : Shp.nil ≤ b) : LogS S (x >>= f) :=
  fun s => (hx s).bind (fun _ _ v s₁ _ => hf v s₁) hS hb

/-- **A loop whose body has an idempotent shape has it.** -/
theorem forIn (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {l : List α}
    {f : α → γ → MG (GMem pick) (ForInStep γ)} (hf : ∀ a c, LogS B (f a c)) :
    ∀ c, LogS B (ForIn.forIn l c f) := by
  induction l with
  | nil => intro c s; exact LogAt.pure c hn
  | cons a l ih =>
    intro c
    rw [List.forIn_cons]
    refine bind (hf a c) (fun r => ?_) hB hn
    cases r with
    | done c' => exact fun s => LogAt.pure c' hn
    | yield c' => exact ih c'

theorem forIn_array (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {xs : Array α}
    {f : α → γ → MG (GMem pick) (ForInStep γ)} (hf : ∀ a c, LogS B (f a c)) (c : γ) :
    LogS B (ForIn.forIn xs c f) := by
  rw [← Array.forIn_toList]; exact forIn hB hn hf c

theorem forIn_range (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {r : Std.Legacy.Range}
    {f : Nat → γ → MG (GMem pick) (ForInStep γ)} (hf : ∀ a c, LogS B (f a c)) (c : γ) :
    LogS B (ForIn.forIn r c f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn hB hn hf c

theorem mapM (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {f : α → MG (GMem pick) β}
    (hf : ∀ a, LogS B (f a)) : ∀ l : List α, LogS B (l.mapM f) := by
  intro l
  induction l with
  | nil => exact fun s => LogAt.pure _ hn
  | cons a l ih =>
    rw [List.mapM_cons]
    exact bind (hf a) (fun _ => bind ih (fun _ => fun s => LogAt.pure _ (Shp.le_refl _))
      (Shp.seq_nil_le B) (Shp.le_refl _)) hB hn

theorem foldlM (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {f : β → α → MG (GMem pick) β}
    (hf : ∀ b a, LogS B (f b a)) : ∀ (l : List α) (b : β), LogS B (l.foldlM f b) := by
  intro l
  induction l with
  | nil => intro b s; exact LogAt.pure _ hn
  | cons a l ih => intro b; rw [List.foldlM_cons]; exact bind (hf b a) (fun b' => ih b') hB hn

/-- A list's effects, in order (`List.forM`), each of shape `B`, have shape `B` when `B` repeats. -/
theorem forM (hB : B.seq B ≤ B) (hn : Shp.nil ≤ B) {f : α → MG (GMem pick) PUnit}
    (hf : ∀ a, LogS B (f a)) : ∀ l : List α, LogS B (l.forM f) := by
  intro l
  induction l with
  | nil => exact fun s => LogAt.pure _ hn
  | cons a l ih => exact bind (hf a) (fun _ => ih) hB hn

end LogS

end Summaries

/-! ## The tactic -/

/-- **Side goals of a lemma** `log_step` applies (a module's hypothesis, a shape inequality):
closed by `decide` or a hypothesis; extended with `macro_rules` where needed. -/
syntax "log_side" : tactic
macro_rules | `(tactic| log_side) => `(tactic| first | decide | assumption)

/-- A closed phase, read. -/
def evalLPh? (e : Expr) : MetaM (Option OpPh) := do
  let e ← whnf e
  match e.constName? with
  | some ``OpPh.rd => return some .rd
  | some ``OpPh.wr => return some .wr
  | some ``OpPh.bad => return some .bad
  | _ => return none

/-- A closed shape, read: by evaluation, else by an equation `e = S` of the local context. -/
partial def evalShp? (e : Expr) : MetaM (Option Shp) := do
  let e₀ ← instantiateMVars e
  let e ← whnf e₀
  unless e.isAppOfArity ``Shp.mk 2 do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Shp then
        if ← withNewMCtxDepth (isDefEq (t.getArg! 1) e₀) then
          let r := t.getArg! 2
          unless r == e₀ do
            if let some S ← evalShp? r then return some S
      -- a bound `e ≤ S` of the context: an upper bound, used through `LogS.mono`
      if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Shp then
        if ← withNewMCtxDepth (isDefEq (t.getArg! 2) e₀) then
          let r := t.getArg! 3
          unless r == e₀ do
            if let some S ← evalShp? r then return some S
    return none
  unless e.isAppOfArity ``Shp.mk 2 do return none
  let some a ← evalLPh? e.appFn!.appArg! | return none
  let some b ← evalLPh? e.appArg! | return none
  return some ⟨a, b⟩

/-- A phase as a term. -/
def OpPh.toExpr : OpPh → Expr
  | .rd => mkConst ``OpPh.rd
  | .wr => mkConst ``OpPh.wr
  | .bad => mkConst ``OpPh.bad

/-- A shape as a term. -/
def Shp.toExpr (S : Shp) : Expr := mkApp2 (mkConst ``Shp.mk) S.fr.toExpr S.fw.toExpr

/-- The registered lemmas (`@[semwalk]`) about the shape of computation `x`: their conclusion
`LogS S y` unifies with `LogS ?S x`, the shape left to the lemma. Read from their statements. -/
def appendsLemmas (x : Expr) : MetaM (Array Expr) := do
  let tgt ← mkAppM ``LogS #[← mkFreshExprMVar (mkConst ``Shp), x]
  (← FVM.Walk.candidatesUnify tgt).mapM FVM.Walk.mkLemmaConst

/-- The heads that append nothing: the monad's primitives. -/
def quietHeads : List Name :=
  [``Pure.pure, ``MonadExcept.throw, ``MonadExceptOf.throw, ``throwThe, ``MonadState.get,
    ``MonadStateOf.get, ``getThe, ``modify, ``modifyThe, ``MonadStateOf.set, ``MonadState.set,
    ``FVM.choose]

mutual

/-- **The shape of computation `x`**, as the proof will find it: a lemma's or hypothesis's shape at
a definition or a local computation, the sequence of a bind's parts, the join of a branch's,
a loop's body repeated; `Shp.top` when nothing applies. -/
partial def synthShp (x : Expr) : MetaM Shp := do
  let x := x.consumeMData.headBeta
  if let .letE _ _ v b _ := x then return ← synthShp (b.instantiate1 v)
  let fn := x.getAppFn
  let args := x.getAppArgs
  if let .const c _ := fn then
    if c == ``Bind.bind && args.size == 6 then
      return (← synthShp args[4]!).seq (← synthLam args[5]! 1)
    if (c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch || c == ``tryCatchThe) &&
        args.size ≥ 2 then
      return (← synthShp args[args.size - 2]!).seq (← synthLam args[args.size - 1]! 1)
    if c == ``Functor.map && args.size == 6 then return ← synthShp args[5]!
    if quietHeads.contains c then return Shp.nil
    if c == ``ite && args.size == 5 then return (← synthShp args[3]!).sup (← synthShp args[4]!)
    if c == ``dite && args.size == 5 then
      return (← synthLam args[3]! 1).sup (← synthLam args[4]! 1)
    if c == ``ForIn.forIn && args.size ≥ 1 then return (← synthLam args[args.size - 1]! 2).star
    if c == ``List.mapM && args.size == 6 then return (← synthLam args[4]! 1).star
    if c == ``List.forM && args.size == 5 then return (← synthLam args[4]! 1).star
    if c == ``List.foldlM && args.size == 7 then return (← synthLam args[4]! 2).star
    if ← isMatcher c then
      if let some mapp ← matchMatcherApp? x then
        let mut S := Shp.nil
        for alt in mapp.alts, n in mapp.altNumParams do
          S := S.sup (← synthLam alt n)
        return S
    for e in ← appendsLemmas x do
      if let some S ← shapeVia? e x then return S
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some S ← shapeVia? d.toExpr x then return S
  return Shp.top

/-- The shape of `f` applied to `n` fresh arguments. -/
partial def synthLam (f : Expr) (n : Nat) : MetaM Shp := do
  forallBoundedTelescope (← inferType f) n fun xs _ => synthShp (mkAppN f xs).headBeta

/-- **The shape lemma or hypothesis `e : ∀ .., LogS S y` gives `x`**, if `y` unifies with `x`; a
premise `LogS ?S' k` of a lemma about a computation argument gets `k`'s shape. -/
partial def shapeVia? (e : Expr) (x : Expr) : MetaM (Option Shp) := withNewMCtxDepth do
  let (args, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType e))
  let ty := ty.consumeMData
  unless ty.isAppOfArity ``LogS 4 do return none
  unless ← isDefEq ty.appArg! x do return none
  for a in args do
    let aty ← instantiateMVars (← inferType a)
    if aty.isAppOfArity ``LogS 4 then
      let S' ← instantiateMVars aty.appFn!.appArg!
      if S'.isMVar then S'.mvarId!.assign (Shp.toExpr (← synthShp aty.appArg!))
  evalShp? (← instantiateMVars ty.appFn!.appArg!)

end

/-- Close the goal `LogS a x` by the lemma or hypothesis `e`: its premises about computations
get their shapes first (`synthShp`), then its conclusion is unified with the goal, directly or
through an equation of the context giving a shape (`LogS.of_eq`); its other premises are side
goals (`log_side`). -/
def applyAppends (g : MVarId) (e : Expr) : TacticM Bool := g.withContext do
  let st ← saveState
  let (args, _, ty) ← forallMetaTelescope (← instantiateMVars (← inferType e))
  let gt ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``LogS 4 && gt.isAppOfArity ``LogS 4 do
    restoreState st
    return false
  unless ← isDefEq ty.appArg! gt.appArg! do
    restoreState st
    return false
  for a in args do
    let aty ← instantiateMVars (← inferType a)
    if aty.isAppOfArity ``LogS 4 then
      let S' ← instantiateMVars aty.appFn!.appArg!
      if S'.isMVar then S'.mvarId!.assign (Shp.toExpr (← synthShp aty.appArg!))
  let mut target := gt
  let mut proof : Expr → MetaM Expr := fun p => pure p
  if !(← isDefEq ty gt) then
    -- through an equation `h : S' = S` of the context
    let mut found := false
    for d in ← getLCtx do
      if found || d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``Eq 3 && (t.getArg! 0).isConstOf ``Shp do continue
      let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! 2 (t.getArg! 1))
      let gt' := mkAppN gt.getAppFn (gt.getAppArgs.set! 2 (t.getArg! 2))
      if (← isDefEq ty ty') && (← isDefEq gt gt') then
        let h := d.toExpr
        proof := fun p => mkAppM ``LogS.of_eq #[h, p]
        target := ty
        found := true
    for d in ← getLCtx do
      if found || d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Shp do continue
      let ty' := mkAppN ty.getAppFn (ty.getAppArgs.set! 2 (t.getArg! 2))
      let gt' := mkAppN gt.getAppFn (gt.getAppArgs.set! 2 (t.getArg! 3))
      if (← isDefEq ty ty') && (← isDefEq gt gt') then
        let h := d.toExpr
        proof := fun p => mkAppM ``LogS.mono #[p, h]
        target := ty
        found := true
    unless found do
      restoreState st
      return false
  let pf ← proof (mkAppN e args)
  unless ← isDefEq (← inferType pf) gt do
    restoreState st
    return false
  g.assign pf
  let mut rest := []
  for a in args do
    let mv := a.mvarId!
    if ← mv.isAssigned then continue
    let t ← instantiateMVars (← mv.getType)
    if t.isAppOfArity ``LogS 4 then
      rest := rest ++ [mv]
    else if (← inferType t).isProp then
      let [] ← evalTacticAt (← `(tactic| log_side)) mv | throwError "log_step: side goal {t}"
  replaceMainGoal rest
  return true

/-- The hypotheses that may close `LogS a x`. -/
def appendsHyps (x : Expr) : TacticM (List Expr) := do
  let mut hs := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← shapeVia? d.toExpr x).isSome then hs := hs ++ [d.toExpr]
  return hs

/-- **One step towards a `LogS`/`LogAt` goal**, chosen by the head of the computation: a
primitive, a bind (the first part's shape computed, `synthShp`; the rest asked for what is left,
`Shp.res`), a branch, a loop, a registered lemma `X_appends`, or a hypothesis. -/
elab "log_step" : tactic => do
  let g ← getMainGoal
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isAppOfArity ``LogS 4 then
    let S' := t.appFn!.appArg!
    if S'.isMVar then S'.mvarId!.assign (Shp.toExpr (← synthShp t.appArg!))
    evalTactic (← `(tactic| intro _)); return
  unless t.isAppOfArity ``LogAt 5 do throwError "log_step: not a LogAt goal"
  let args := t.getAppArgs
  let some S ← evalShp? args[2]! | throwError "log_step: the shape {args[2]!} is not closed"
  -- the goal's shape as a literal
  unless args[2]! == S.toExpr do
    let g' ← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! 2 S.toExpr))
    replaceMainGoal [g']
  let x := args[3]!.consumeMData.headBeta
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if x.isLet then run (← `(tactic| dsimp only)); return
  let xargs := x.getAppArgs
  let byLemma (a : Shp) (es : List Expr) : TacticM Unit := do
    unless a.ble S do throwError "log_step: {x} has shape {repr a}, not within {repr S}"
    let aS ← Term.exprToSyntax a.toExpr
    run (← `(tactic| refine LogAt.mono_s (a := $aS) ?_ (by decide)))
    for e in es do
      if ← applyAppends (← getMainGoal) e then return
    throwError "log_step: no lemma or hypothesis closes {x}"
  match x.getAppFn with
  | .const c _ =>
    if c == ``Bind.bind && xargs.size == 6 then
      let y := xargs[4]!
      if y.getAppFn.isConstOf ``MonadState.get || y.getAppFn.isConstOf ``MonadStateOf.get then
        run (← `(tactic| refine LogAt.get_bind (by decide) ?_)); return
      let a ← synthShp y
      unless a.ble S do throwError "log_step: {y} has shape {repr a}, not within {repr S}"
      let aS ← Term.exprToSyntax a.toExpr
      let bS ← Term.exprToSyntax (S.res a).toExpr
      -- a hypothesis of the context saying what the first part returns (`Rets`)
      let mut retsHyp : Option (Expr × Expr) := none
      for d in ← getLCtx do
        if retsHyp.isSome || d.isImplementationDetail then continue
        let st ← saveState
        let (_, _, rt) ← forallMetaTelescope (← instantiateMVars d.type)
        if rt.isAppOfArity ``Rets 6 then
          if ← isDefEq rt.appArg! y then
            let q ← instantiateMVars rt.appFn!.appArg!
            unless q.hasMVar do retsHyp := some (d.toExpr, q)
        restoreState st
      if let some (e, q) := retsHyp then
        let qS ← Term.exprToSyntax q
        run (← `(tactic|
          refine LogAt.bind_rets (a := $aS) (b := $bS) (Q := $qS) ?_ ?_ (fun _ _ _ _ _ _ => ?_)
            (by decide) (by decide)))
        let gs ← getGoals
        match gs with
        | g1 :: g2 :: rest =>
          let some [] ← observing? (g2.apply e) | throwError "log_step: {e} does not give {y}"
          setGoals (g1 :: rest)
        | _ => throwError "log_step: bind_rets"
        return
      run (← `(tactic|
        refine LogAt.bind (a := $aS) (b := $bS) ?_ (fun _ _ _ _ _ => ?_) (by decide) (by decide)))
    else if (c == ``MonadExcept.tryCatch || c == ``MonadExceptOf.tryCatch ||
        c == ``tryCatchThe) && xargs.size ≥ 2 then
      let a ← synthShp xargs[xargs.size - 2]!
      unless a.ble S do throwError "log_step: {x} tries a computation of shape {repr a}"
      let aS ← Term.exprToSyntax a.toExpr
      let bS ← Term.exprToSyntax (S.res a).toExpr
      run (← `(tactic|
        refine LogAt.tryCatch (a := $aS) (b := $bS) ?_ (fun _ _ _ _ _ => ?_) (by decide)
          (by decide)))
    else if c == ``Pure.pure then run (← `(tactic| exact LogAt.pure _ (by decide)))
    else if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``throwThe then
      run (← `(tactic| exact LogAt.throw _ (by decide)))
    else if c == ``MonadState.get || c == ``MonadStateOf.get || c == ``getThe then
      run (← `(tactic| exact LogAt.get (by decide)))
    else if c == ``modify || c == ``modifyThe then
      run (← `(tactic| exact LogAt.modify (by decide) rfl))
    else if c == ``MonadStateOf.set || c == ``MonadState.set then
      run (← `(tactic| exact LogAt.set (by decide) rfl))
    else if c == ``FVM.choose then run (← `(tactic| exact LogAt.choose _ (by decide)))
    else if c == ``Functor.map && xargs.size == 6 then run (← `(tactic| refine LogAt.map ?_))
    else if c == ``ForIn.forIn || c == ``List.mapM || c == ``List.foldlM || c == ``List.forM then
      let B ← synthShp x
      unless B.ble S do throwError "log_step: the loop {x} has shape {repr B}"
      let BS ← Term.exprToSyntax B.toExpr
      run (← `(tactic| refine LogAt.mono_s (a := $BS) ?_ (by decide)))
      run (← `(tactic| first
        | refine LogS.forIn (by decide) (by decide) (fun _ _ => ?_) _
        | refine LogS.forIn_array (by decide) (by decide) (fun _ _ => ?_) _
        | refine LogS.forIn_range (by decide) (by decide) (fun _ _ => ?_) _
        | refine LogS.mapM (by decide) (by decide) (fun _ => ?_) _
        | refine LogS.forM (by decide) (by decide) (fun _ => ?_) _
        | refine LogS.foldlM (by decide) (by decide) (fun _ _ => ?_) _ _))
    else if c == ``ite || c == ``dite || (← isMatcher c) then
      run (← `(tactic| first | (dsimp only; done) | dsimp only | split))
    else
      let a ← synthShp x
      byLemma a ((← appendsLemmas x).toList ++ (← appendsHyps x))
  | .fvar _ => byLemma (← synthShp x) (← appendsHyps x)
  | _ => run (← `(tactic| dsimp only))

/-- Close a `LogS`/`LogAt` goal (`log_step` until none applies). -/
macro "log_shape" : tactic => `(tactic| ((repeat' log_step) <;> log_step))

/-- Prove `LogS S (c ..)` by unfolding `c`. -/
macro "log_def " c:ident : tactic => `(tactic| (intro s; unfold $c:ident; log_shape))

/-- `log_shape` taking each `if` by `LogAt.ite_of` before any `split` (as `tick_read_ite`): on a
body whose `let`s the walk inlines, a `split` of an `if` rewrites the whole goal and costs most of
the walk (`gep_appends`). -/
macro "log_shape_ite" : tactic =>
  `(tactic| ((repeat' (first | (with_reducible refine LogAt.ite_of ?_ ?_) | log_step)) <;> log_step))

/-! ## The requests of the guessing heap -/

section Heap
variable {pick : Pick}

/-- **The shape of a binding request's operation**: a read's, a write's, an update's (one
operation: within a step's shape), a fence's (nothing that moves a phase). -/
def BReq.shp : {β : Type} → BReq β → Shp
  | _, .read .. => .rd
  | _, .write .. => .wr
  | _, .upd .. => .sh
  | _, .fence .. => .nil

theorem BReq.shp_has {β : Type} (q : BReq β) (c : q.Ch) : q.shp.Has [BOp.of q c] := by
  cases q with
  | read m g x => exact ⟨OpPh.le_of_ble rfl, OpPh.le_of_ble rfl⟩
  | write m g x bs => exact ⟨OpPh.le_of_ble rfl, OpPh.le_of_ble rfl⟩
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    show Shp.sh.Has [BOp.upd m mf g x (f (vals c x.size)) c k]
    cases f (vals c x.size) <;> exact ⟨OpPh.le_of_ble rfl, OpPh.le_of_ble rfl⟩
  | fence m g x => exact ⟨OpPh.le_of_ble rfl, OpPh.le_of_ble rfl⟩

/-- **The shape of a content request over the guessing heap** (`gAccess`): a load or a `byval`
copy's read reads; a read-modify-write is one update; a fence moves no phase; a copy reads, then
writes, and so does a `writable` argument's store-back (`gStoreBack`: the bytes it stores back);
`free` and a lifetime marker read liveness bytes, then write, and so do a `store` and a
`memset` (`gWriteChk`, the liveness bytes of the block they write); a heap allocation reads the
end bytes of the blocks it reuses, with acquire, before its marker (`malloc`: `.rd`; `calloc` reads
them, then writes its bytes: `.sh`); the requests that are `unsupported` append nothing, and so do
the other allocations that write no byte (`alloca`, globals, functions, `stacksave`: their markers
move no phase) and the record requests that write no liveness byte; every other request writes
(the stack ends write lifetime bytes, the end of a thread's stack, `freeStack`, and hiding and
revealing write end bytes). -/
def CReq.shp : {β : Type} → CReq β → Shp
  | _, .load .. => .rd
  | _, .rmw .. => .sh
  | _, .fence _ => .nil
  | _, @CReq.copy _ _ _ _ _ _ => .sh
  | _, .byvalBytes .. => .rd
  | _, .lifetime .. => .sh
  | _, .readCStr .. => .nil
  | _, .realloc .. => .nil
  | _, .finalize _ => .nil
  | _, .poisonArg .. => .nil
  | _, .poisonParam .. => .nil
  | _, .fixedOf _ => .nil
  | _, .liveOf _ => .rd
  | _, .alloca .. => .nil
  | _, .malloc .. => .rd
  | _, .calloc .. => .sh
  | _, .allocGlobal .. => .nil
  | _, .allocFunc .. => .nil
  | _, .free .. => .sh
  | _, .freeCopy .. => .wr
  | _, .pushFrame .. => .wr
  | _, .popFrame => .wr
  | _, .freeStack _ => .wr
  | _, .stacksave .. => .nil
  | _, .stackrestore .. => .wr
  | _, .setHidden .. => .nil
  | _, .setFrameHidden .. => .nil
  | _, .setNoModRef .. => .nil
  | _, .setRegion .. => .nil
  | _, .actMark _ => .nil
  | _, .actExit => .nil
  | _, .since .. => .nil
  | _, .liveHeap => .nil
  | _, .expose _ => .nil
  | _, .store .. => .sh
  | _, .memset .. => .sh
  | _, .storeBack .. => .sh
  | _, _ => .wr

@[semwalk]
theorem ub_appends {α : Type} (w : String) : LogS Shp.nil (ub (H := GMem pick) (α := α) w) :=
  fun _ => LogAt.throw _ (Shp.le_refl _)
@[semwalk]
theorem unsupported_appends {α : Type} (w : String) :
    LogS Shp.nil (unsupported (H := GMem pick) (α := α) w) :=
  fun _ => LogAt.throw _ (Shp.le_refl _)
@[semwalk]
theorem throwIllFormed_appends {α : Type} (w : String) :
    LogS Shp.nil (throwIllFormed (m := MG (GMem pick)) (α := α) w) :=
  fun _ => LogAt.throw _ (Shp.le_refl _)
@[semwalk]
theorem liftExcept_appends {α : Type} (x : Except Outcome α) :
    LogS Shp.nil (liftExcept (H := GMem pick) x) := by
  intro s; cases x
  · exact LogAt.throw _ (Shp.le_refl _)
  · exact LogAt.pure _ (Shp.le_refl _)
@[semwalk]
theorem getAddrs_appends : LogS Shp.nil (getAddrs (H := GMem pick)) := by log_def getAddrs
@[semwalk]
theorem getMem_appends : LogS Shp.nil (getMem (H := GMem pick)) := by log_def getMem
@[semwalk]
theorem setMem_appends (m : Mem) : LogS Shp.nil (setMem (H := GMem pick) m) := by log_def setMem
@[semwalk]
theorem memRead_appends {α : Type} (f : Mem → Except Outcome α) :
    LogS Shp.nil (memRead (H := GMem pick) f) := by log_def memRead
@[semwalk]
theorem memWrite_appends (f : Mem → Except Outcome Mem) :
    LogS Shp.nil (memWrite (H := GMem pick) f) := by log_def memWrite
@[semwalk]
theorem liftMem_appends {α : Type} (f : Mem → Except Outcome (α × Mem)) :
    LogS Shp.nil (liftMem (H := GMem pick) f) := by log_def liftMem
@[semwalk]
theorem stackWrite_appends (f : Stack → Except Outcome Stack) :
    LogS Shp.nil (stackWrite (H := GMem pick) f) := by log_def stackWrite

/-- **A request run on the memory the heap holds appends nothing** (`memAccess`, `HeapMem`). -/
@[semwalk]
theorem memAccess_appends {β : Type} (r : CReq β) : LogS Shp.nil (memAccess (H := GMem pick) r) := by
  intro s; cases r <;> (unfold memAccess; log_shape)

/-- **A draw from the internal oracle appends nothing.** -/
@[semwalk]
theorem _root_.LLVM2Lean.chooseInt_appends : LogS Shp.nil (FVM.chooseInt : MG (GMem pick) Nat) :=
  fun _ => LogAt.choose _ (Shp.le_refl _)

@[semwalk]
theorem grpNext_appends : LogS Shp.nil (grpNext pick) := by log_def grpNext

/-- **Issuing a request appends its operation.** -/
@[semwalk]
theorem issue_appends {β : Type} (q : BReq β) : LogS q.shp (issue pick q) := by
  intro s o l r s₁ h
  unfold issue at h
  cases h
  exact ⟨_, rfl, BReq.shp_has q _⟩

@[semwalk]
theorem liftG_appends {β : Type} (f : GThread pick → Except Outcome (β × GThread pick)) :
    LogS Shp.nil (liftG pick f) := by log_def liftG

@[semwalk]
theorem gRd_appends : LogS Shp.nil (gRd pick) := by log_def gRd

/-- **The heap's own code appends nothing** (`kAccess`). -/
@[semwalk]
theorem kAccess_appends {β : Type} (r : CReq β) : LogS Shp.nil (kAccess pick r) := by
  intro s; unfold kAccess; exact liftG_appends _ s

/-- **The record check appends nothing**: it runs the request on the thread part (`gOwn`). -/
@[semwalk]
theorem recCheck_appends {β : Type} (r : CReq β) : LogS Shp.nil (recCheck pick r) := by
  intro s; unfold recCheck; log_shape

@[semwalk]
theorem gLiveCheck_appends (x : AccLoc) (w z : Bool) : LogS Shp.rd (gLiveCheck pick x w z) := by
  intro s; unfold gLiveCheck issueG; log_shape

@[semwalk]
theorem gLiveOf_appends (b : BlockId) : LogS Shp.rd (gLiveOf pick b) := by
  intro s; unfold gLiveOf issueG; log_shape

@[semwalk]
theorem guessRead_appends {β : Type} (r : CReq β) (md : AccMode) (x : AccLoc) :
    LogS Shp.rd (guessRead pick r md x) := by
  intro s; unfold guessRead issueG; log_shape

@[semwalk]
theorem gRmw_appends (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) (upd fail : Atomic)
    (x : AccLoc) : LogS Shp.sh (gRmw pick t p a f upd fail x) := by
  intro s; unfold gRmw issueG; log_shape

@[semwalk]
theorem gCopy_appends (r : CReq Unit) (xs xd : AccLoc) : LogS Shp.sh (gCopy pick r xs xd) := by
  intro s; unfold gCopy issueG; log_shape

@[semwalk]
theorem gWrite_appends {β : Type} (r : CReq β) : LogS Shp.wr (gWrite pick r) := by
  intro s; unfold gWrite issueG; log_shape

@[semwalk]
theorem gWriteChk_appends {β : Type} (r : CReq β) (x : AccLoc) :
    LogS Shp.sh (gWriteChk pick r x) := by
  intro s; unfold gWriteChk issueG; log_shape

@[semwalk]
theorem gStoreBack_appends (r : CReq Unit) (x : AccLoc) : LogS Shp.sh (gStoreBack pick r x) := by
  intro s; unfold gStoreBack issueG; log_shape

@[semwalk]
theorem gLifetimeEnd_appends (r : CReq Unit) (p : PPtr) :
    LogS Shp.wr (gLifetimeEnd pick r p) := by
  intro s; unfold gLifetimeEnd issueG; log_shape

@[semwalk]
theorem gMark_appends (p : Ptr) : LogS Shp.nil (gMark pick p) := by
  intro s; unfold gMark issueG; log_shape

@[semwalk]
theorem gHeapMark_appends (p : Ptr) : LogS Shp.rd (gHeapMark pick p) := by
  intro s; unfold gHeapMark issueG; log_shape

@[semwalk]
theorem gHeapAlloc_appends (r : CReq Ptr) : LogS Shp.rd (gHeapAlloc pick r) := by
  intro s; unfold gHeapAlloc; log_shape

@[semwalk]
theorem gHeapAllocW_appends (r : CReq Ptr) : LogS Shp.sh (gHeapAllocW pick r) := by
  intro s; unfold gHeapAllocW issueG; log_shape

@[semwalk]
theorem gAlloc_appends (r : CReq Ptr) : LogS Shp.nil (gAlloc pick r) := by
  intro s; unfold gAlloc; log_shape

@[semwalk]
theorem gAllocKept_appends (r : CReq Ptr) : LogS Shp.nil (gAllocKept pick r) := by
  intro s; unfold gAllocKept gKeptMark issueG; log_shape

@[semwalk]
theorem gAllocW_appends (r : CReq Ptr) : LogS Shp.wr (gAllocW pick r) := by
  intro s; unfold gAllocW issueG; log_shape

@[semwalk]
theorem gFree_appends (r : CReq Unit) (p : PPtr) : LogS Shp.sh (gFree pick r p) := by
  intro s; unfold gFree issueG; log_shape

@[semwalk]
theorem gEnds_appends {β : Type} (r : CReq β) (v : Byte) (ended : Mem → Mem → List BlockId) :
    LogS Shp.wr (gEnds pick r v ended) := by
  intro s; unfold gEnds issueG; log_shape

@[semwalk]
theorem gDead_appends {β : Type} (r : CReq β) (ended : Mem → Mem → List BlockId) :
    LogS Shp.wr (gDead pick r ended) := by
  intro s; unfold gDead issueG; log_shape

@[semwalk]
theorem gHide_appends (r : CReq Unit) (h : Bool) (bs : Mem → List BlockId) :
    LogS Shp.nil (gHide pick r h bs) := by
  intro s; unfold gHide; log_shape

@[semwalk]
theorem gTopAct_appends : LogS Shp.nil (gTopAct pick) := by
  intro s; unfold gTopAct; log_shape

@[semwalk]
theorem gPush_appends (r : CReq Unit) : LogS Shp.wr (gPush pick r) := by
  intro s; unfold gPush issueG; log_shape

@[semwalk]
theorem gPop_appends (r : CReq Unit) : LogS Shp.wr (gPop pick r) := by
  intro s; unfold gPop issueG; log_shape

@[semwalk]
theorem gLifetime_appends (r : CReq Unit) (start : Bool) (p : PPtr) :
    LogS Shp.sh (gLifetime pick r start p) := by
  intro s; unfold gLifetime issueG; log_shape

@[semwalk]
theorem gEnter_appends (r : CReq Nat) (nf : Bool) : LogS Shp.nil (gEnter pick r nf) := by
  intro s; unfold gEnter issueG; log_shape

@[semwalk]
theorem gExit_appends : LogS Shp.nil (gExit pick) := by
  intro s; unfold gExit issueG; log_shape

@[semwalk]
theorem gOrdered_appends {β : Type} {S : Shp} (r : CReq β) {k : MG (GMem pick) β}
    (hk : LogS S k) : LogS S (gOrdered pick r k) := by
  intro s; unfold gOrdered
  refine LogAt.bind (b := Shp.nil) (hk s) (fun _ _ _ _ _ => ?_) (Shp.seq_nil_le S) (Shp.le_refl _)
  refine LogAt.bind (a := Shp.nil) (b := Shp.nil) ?_ (fun _ _ _ _ _ => LogAt.pure _ (Shp.le_refl _))
    (by decide) (Shp.le_refl _)
  unfold LogHeap.ordered
  refine LogAt.get_bind (Shp.le_refl _) ?_
  split
  · exact LogAt.throw _ (Shp.le_refl _)
  · exact LogAt.pure _ (Shp.le_refl _)

-- The per-constructor case split over `CReq` in `gAccess` exceeds the default budget (200000).
set_option maxHeartbeats 1000000 in
/-- **The guessing heap's requests append operations of their shape** (`CReq.shp`). -/
@[semwalk]
theorem gAccess_appends {β : Type} (r : CReq β) : LogS r.shp (gAccess pick r) := by
  intro s
  cases r with
  | load sp t p a ur ao =>
    show LogAt Shp.rd _ s
    cases p <;>
      first
        | exact guessRead_appends _ _ _ s
        | exact LogAt.mono_s (kAccess_appends _) (Shp.le_of_ble rfl)
  | rmw t p a f upd fail =>
    show LogAt Shp.sh _ s
    cases p <;>
      first
        | exact gRmw_appends _ _ _ _ _ _ _ s
        | exact LogAt.mono_s (kAccess_appends _) (Shp.le_of_ble rfl)
  | fence a =>
    show LogAt Shp.nil (issueG pick _) s
    unfold issueG
    exact LogAt.mono_s (LogS.bind (a := Shp.nil) (b := Shp.nil) (S := Shp.nil) grpNext_appends
      (fun _ => issue_appends _) (by decide) (by decide)) (by decide)
  | copy mv d src n =>
    show LogAt Shp.sh _ s
    cases d <;> cases src <;>
      first
        | exact gCopy_appends _ _ _ s
        | exact LogAt.mono_s (kAccess_appends _) (Shp.le_of_ble rfl)
  | byvalBytes p n a ur =>
    show LogAt Shp.rd _ s
    cases p <;>
      first
        | exact guessRead_appends _ _ _ s
        | exact LogAt.mono_s (kAccess_appends _) (Shp.le_of_ble rfl)
  | lifetime start p => exact gLifetime_appends _ _ _ s
  | readCStr => exact LogAt.throw _ (Shp.le_refl _)
  | realloc => exact LogAt.throw _ (Shp.le_refl _)
  | finalize => exact LogAt.throw _ (Shp.le_refl _)
  | poisonArg => exact LogAt.throw _ (Shp.le_refl _)
  | poisonParam => exact LogAt.throw _ (Shp.le_refl _)
  | fixedOf b =>
    first
    | exact kAccess_appends _ s
    | (simp only [gAccess, CReq.shp]; exact kAccess_appends _ s)
  | liveOf b => exact gLiveOf_appends _ s
  | store sp t p v a ao =>
    show LogAt Shp.sh _ s
    cases p with
    | val q => exact gWriteChk_appends (.store sp t (.val q) v a ao) (.of q t) s
    | noprov x r sl st =>
      exact LogAt.mono_s (gWrite_appends (.store sp t (.noprov x r sl st) v a ao)) (Shp.le_of_ble rfl)
    | poison =>
      exact LogAt.mono_s (gWrite_appends (.store sp t .poison v a ao)) (Shp.le_of_ble rfl)
  | memset d v n =>
    show LogAt Shp.sh _ s
    cases d with
    | val q => exact gWriteChk_appends (.memset (.val q) v n) (CReq.locAt q n) s
    | noprov x r sl st =>
      exact LogAt.mono_s (gWrite_appends (.memset (.noprov x r sl st) v n)) (Shp.le_of_ble rfl)
    | poison =>
      exact LogAt.mono_s (gWrite_appends (.memset .poison v n)) (Shp.le_of_ble rfl)
  | storeBack p n ur =>
    show LogAt Shp.sh _ s
    cases p with
    | val q => exact gStoreBack_appends (.storeBack (.val q) n ur) (CReq.locAt q n) s
    | noprov x r sl st =>
      exact LogAt.mono_s (gWrite_appends (.storeBack (.noprov x r sl st) n ur)) (Shp.le_of_ble rfl)
    | poison =>
      exact LogAt.mono_s (gWrite_appends (.storeBack .poison n ur)) (Shp.le_of_ble rfl)
  | alloca x0 x1 x2 x3 => exact gAlloc_appends _ s
  | malloc x0 x1 x2 x3 x4 => exact gHeapAlloc_appends _ s
  | calloc x0 x1 x2 x3 => exact gHeapAllocW_appends _ s
  | allocGlobal x0 x1 x2 x3 x4 x5 x6 x7 =>
    cases x7
    · exact gAlloc_appends _ s
    · exact gAllocKept_appends _ s
  | allocFunc x0 x1 x2 => exact gAlloc_appends _ s
  | allocCopy x0 x1 x2 x3 => exact gAllocW_appends _ s
  | free x0 x1 => exact gFree_appends _ _ s
  | freeCopy x0 => exact gDead_appends _ _ s
  | pushFrame x0 x1 => exact gPush_appends _ s
  | popFrame => exact gPop_appends _ s
  | freeStack x0 => exact gEnds_appends _ _ _ s
  | stacksave x0 => exact gAlloc_appends _ s
  | stackrestore x0 => exact gDead_appends _ _ s
  | setHidden x0 x1 => exact gHide_appends _ _ _ s
  | setFrameHidden x0 => exact gHide_appends _ _ _ s
  | setNoModRef x0 x1 => exact kAccess_appends _ s
  | setRegion x0 x1 => exact kAccess_appends _ s
  | actMark nf => exact gEnter_appends _ _ s
  | actExit => exact gExit_appends s
  | since x0 x1 => exact kAccess_appends _ s
  | liveHeap => exact kAccess_appends _ s
  | expose x0 => exact kAccess_appends _ s
  | _ =>
    first
    | exact gWrite_appends _ s
    | (simp only [gAccess, CReq.shp]; exact kAccess_appends _ s)

@[semwalk]
theorem gRootMarks_appends (ms : List (Nat × Nat × Nat × Keep)) :
    LogS Shp.nil (gRootMarks pick ms) := by
  intro s; unfold gRootMarks issueG; log_shape

@[semwalk]
theorem gGrp_appends : LogS Shp.nil (gGrp pick) := by
  intro s; unfold gGrp; log_shape

/-- A read of the thread's count of groups, then `f`: `f`'s shape at the count, whatever it is. -/
theorem LogAt.gGrp_bind {β : Type} {S : Shp} {s : StG (GMem pick)} {f : Nat → MG (GMem pick) β}
    (hf : LogAt S (f s.mem.mem.grp) s) : LogAt S (gGrp pick >>= f) s :=
  fun o l r s₁ h => by
    have hg : (gGrp pick).run o s = .ret [] (.ok s.mem.mem.grp, s) := rfl
    simp only [SemM.run_bind, hg, T.ret_bind, T.prepend_nil] at h
    exact hf o l r s₁ h

/-- **A request's root marks keep its shape** (`gRoots`): they are no-op fences. -/
@[semwalk]
theorem gRoots_appends {β : Type} {S : Shp} (r : CReq β) {k : MG (GMem pick) β}
    (hk : LogS S k) : LogS S (gRoots pick r k) := by
  intro s; unfold gRoots
  refine LogAt.gGrp_bind ?_
  refine LogAt.bind (b := Shp.nil) (hk _) (fun _ _ _ _ _ => ?_) (Shp.seq_nil_le S) (Shp.le_refl _)
  refine LogAt.bind (a := Shp.nil) (b := Shp.nil) (gGrp_appends _) (fun _ _ _ _ _ => ?_)
    (by decide) (Shp.le_refl _)
  exact LogAt.bind (a := Shp.nil) (b := Shp.nil) (gRootMarks_appends _ _)
    (fun _ _ _ _ _ => LogAt.pure _ (Shp.le_refl _)) (by decide) (Shp.le_refl _)

@[semwalk]
theorem LHeap.access_appends {β : Type} (r : CReq β) :
    LogS r.shp (LHeap.access (H := GMem pick) w r) :=
  gOrdered_appends r (gRoots_appends r (gAccess_appends r))

/-- The guessing heap's OS requests are the plain ones (`osReqPlain`): they append nothing. -/
@[semwalk]
theorem LHeap.osReq_appends {β : Type} (r : OSReq β) :
    LogS Shp.nil (LHeap.osReq (H := GMem pick) w r) := by
  show LogS Shp.nil (osReqPlain r)
  intro s; cases r <;> (simp only [osReqPlain]; log_shape)

/-- The main-thread gate (`Sys.onMain`) runs the entry or is `unsupported`, which appends nothing. -/
@[semwalk]
theorem onMain_appends [Who] {α : Type} {S : Shp} {x : MG (GMem pick) α} (hx : LogS S x)
    (hS : Shp.nil ≤ S) : LogS S (Sys.onMain x) := by
  intro s; unfold Sys.onMain; split
  · exact hx s
  · exact LogAt.throw _ hS

end Heap


/-! ## The module's calls and parameters -/

/-- **The shape of ABI attributes**, from their sources, in the write pass of a call
(`makeCopies`): a `byval` copy writes the copy (its source is read in the check pass, `abiCheck`);
a `writable` argument's store-back reads the bytes it stores back, then writes them
(`gStoreBack`); anything else appends nothing. A resumption's return attributes are read through
it (`fnResume_appends`). The check pass, which only reads, comes before (`evalCallArgs_appends`). -/
def argCls (as : List ParamAttrs) : Shp :=
  if as.any (fun a => a.byval.isSome) then Shp.wr
  else if as.any (·.writable) then Shp.sh else Shp.nil

theorem argCls_cases (as : List ParamAttrs) :
    argCls as = Shp.sh ∨ argCls as = Shp.wr ∨ argCls as = Shp.nil := by
  unfold argCls; split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

theorem nil_le_argCls (as : List ParamAttrs) : Shp.nil ≤ argCls as := by
  rcases argCls_cases as with h | h | h <;> rw [h] <;> decide

/-- **The shape of the write pass of a call's arguments** from position `i` (`makeCopies`), their
sources the call site's attributes and the callee's `ps`: the arguments' shapes in turn. Two
`writable` arguments, or a `byval` argument before a `writable` one, write, then read: not a step's
shape. -/
def argsShp (ps : List ParamAttrs) : Nat → List Arg → Shp
  | _, [] => Shp.nil
  | i, a :: as => (argCls [a.attrs, ps.getD i {}]).seq (argsShp ps (i + 1) as)

namespace OpPh

theorem le_bad (p : OpPh) : p ≤ bad := by cases p <;> decide

end OpPh

namespace Shp

/-- **A shape whose phase from `rd` is no later than from `wr`** (every shape the walk computes):
its phase after a later one is later (`app_mono`). -/
abbrev Mono (S : Shp) : Prop := S.fr ≤ S.fw

theorem app_le_app {a b : Shp} (h : a ≤ b) : ∀ p : OpPh, a.app p ≤ b.app p
  | .rd => h.1
  | .wr => h.2
  | .bad => OpPh.le_refl _

theorem app_mono {S : Shp} (hS : S.Mono) : ∀ {p q : OpPh}, p ≤ q → S.app p ≤ S.app q
  | .rd, .rd, _ | .wr, .wr, _ | .bad, .bad, _ => OpPh.le_refl _
  | .rd, .wr, _ => hS
  | .rd, .bad, _ | .wr, .bad, _ => OpPh.le_bad _
  | .wr, .rd, h | .bad, .rd, h | .bad, .wr, h => absurd h (by decide)

theorem mono_seq {a b : Shp} (ha : a.Mono) (hb : b.Mono) : (a.seq b).Mono := app_mono hb ha

/-- **`seq` is monotone**, in its second part for a shape whose phases are in order. -/
theorem seq_le_seq {a a' b b' : Shp} (ha : a ≤ a') (hb : b ≤ b') (hb' : b'.Mono) :
    a.seq b ≤ a'.seq b' :=
  ⟨OpPh.le_trans (app_le_app hb _) (app_mono hb' ha.1),
    OpPh.le_trans (app_le_app hb _) (app_mono hb' ha.2)⟩

end Shp

theorem argCls_mono (as : List ParamAttrs) : (argCls as).Mono := by
  rcases argCls_cases as with h | h | h <;> rw [h] <;> decide

theorem argsShp_mono (ps : List ParamAttrs) : ∀ (i : Nat) (args : List Arg),
    (argsShp ps i args).Mono
  | _, [] => show Shp.nil.Mono from by decide
  | i, _ :: as => Shp.mono_seq (argCls_mono _) (argsShp_mono ps (i + 1) as)

/-- The parameter attributes a call's callee may declare: none (an intrinsic, a block address), a
defined function's or a declaration's (`Code.paramAttrs`). -/
def Module.paramCands (m : Module) : List (List ParamAttrs) :=
  [] :: ((m.funcs.toList.map fun fn => fn.paramAttrs.map ParamAttrs.valueChecks) ++
    m.decls.toList.map fun dc => dc.paramAttrs.map ParamAttrs.valueChecks)

/-- **Whether a call's result check reads** (`callResult` → `checkAttrsAll` → `checkDeref`): its
sources `as` ask `dereferenceable` bytes or make a `byval` copy, so the check reads the pointer's
liveness bytes (`checkDerefBytes`, through `liveOf`). -/
def resReads (as : List ParamAttrs) : Bool :=
  decide (ParamAttrs.needOf as ≠ 0) || as.any (·.byval.isSome)

/-- **Whether a call's argument ends write** (`callResult` → `checkReturnedArgs` → `argAtExit`): a
`byval` argument's copy is freed (`freeCopy`, an end-byte write; a `dead_on_return` argument's
poison is `unsupported` over the guessing heap). -/
def exitWrites (args : List Arg) : Bool := args.any (·.attrs.byval.isSome)

/-- The return attributes a call's callee may have (`CallTarget.retAttrs`): none (a block address),
a defined function's or a declaration's. -/
def Module.retCands (m : Module) : List ParamAttrs :=
  {} :: (m.funcs.toList.map (·.retAttrs) ++ m.decls.toList.map (·.retAttrs))

/-- **A call whose return reads before it writes** (`callResult`): it frees no `byval`
copy at its return (`exitWrites`), or its result asks no `dereferenceable` bytes of any callee the
module declares nor of its call site (`resReads`). Otherwise the return frees the copies, then
reads the result's liveness bytes, and its step does not read before it writes. -/
def callResOk (m : Module) (c : Call) : Bool :=
  !exitWrites c.args || m.retCands.all fun r => !resReads [r, c.retAttrs]

/-- **The parameter counts of the variadic function types the module declares** (`codeTy`): a
variadic callee's extra arguments are their own sources, past its parameters (`varargSources`). -/
def Module.varargCounts (m : Module) : List Nat :=
  (m.funcs.toList.filterMap fun fn => if fn.ty.varargs then some fn.ty.params.length else none) ++
    m.decls.toList.filterMap fun dc => if dc.ty.varargs then some dc.ty.params.length else none

/-- **A call whose arguments and return have a step's shape** (`beginCall`, `fnResume`): an
intrinsic call has no call-site `writable` or `byval` argument (`Call.intrinsicWriteRefusal?`: the
call is `unsupported`, but a store-back writes before the intrinsic's own reads) and its result asks
no `dereferenceable` bytes (`resReads`), whose check would read after the intrinsic's own writes; any other
call's write pass (`argsShp`: a copy writes, a store-back reads, then writes, `gStoreBack`), against
every callee the module declares, as a variadic one too (`varargSources`, the module's variadic
parameter counts), has the shape; and every call's return reads before it writes (`callResOk`).
The check pass reads only (`evalCallArgs_appends`). Excluded: a call with two `writable`
arguments, or a `byval` argument before a `writable` one (a store-back reads after a write); a call
with a `byval` argument whose result asks `dereferenceable` bytes; an intrinsic call
with a call-site `writable` or `byval` argument, or whose result asks `dereferenceable` bytes. The
bridge's coverage narrows, the semantics does not change. -/
def callArgsOk (m : Module) (c : Call) : Bool :=
  match c.callee with
  | .intrinsic _ => c.intrinsicWriteRefusal?.isNone && !resReads [{}, c.retAttrs] && callResOk m c
  | _ => (m.paramCands.all fun ps => (argsShp ps 0 c.args).ble Shp.sh &&
      m.varargCounts.all fun n => (argsShp (varargSources n ps c.args) 0 c.args).ble Shp.sh) &&
      callResOk m c

theorem callArgsOk_res {m : Module} {c : Call} (hc : callArgsOk m c = true) :
    callResOk m c = true := by
  unfold callArgsOk at hc
  split at hc <;> (simp only [Bool.and_eq_true] at hc; exact hc.2)

/-- **The modules whose steps have the shape** (`tstep_appends`): every call and `invoke` has
arguments and a return of a step's shape (`callArgsOk`, checked against every callee the module
declares, so a call can be excluded by another function's `writable` or `byval` parameters: no call
passes two `writable` arguments, nor a `byval` argument before a `writable` one, `argsShp`; no call
passes a `byval` argument with a result that asks `dereferenceable` bytes, `callResOk`;
no intrinsic call's result asks any). A module outside it gets no threaded claim through the bridge;
its semantics is unchanged. Decided by `Module.logOk`. No longer excluded: an `initializes`
parameter (the effect check writes nothing, and neither does a read site's `poisonInits`,
`checkEffect`), and a call with two `byval` arguments or a `writable` one
before a `byval` one (the check pass reads every source, and the write pass writes the copies after
the store-back). Admitting an `initializes` parameter gains only the log shape and the bridges, for
the runs that stop before it is finalized; the module gets no threaded safety claim: over the
guessing heap a normal return through its shadow is `unsupported` (`.finalize`), so
`Module.SafeThreads`, which asks that no consistent run ends `unsupported`, holds of no module that
reaches one. -/
structure ModOk (m : Module) : Prop where
  /-- every call's arguments -/
  call : ∀ fn ∈ m.funcs, ∀ b ∈ fn.blocks, ∀ c, Inst.call c ∈ b.insts → callArgsOk m c = true
  /-- every `invoke`'s arguments -/
  invoke : ∀ fn ∈ m.funcs, ∀ b ∈ fn.blocks, ∀ c n u, b.term = .invoke c n u →
    callArgsOk m c = true

/-- The calls of a block that `ModOk` checks. -/
def Block.logCallsOk (m : Module) (b : Block) : Bool :=
  b.insts.all (fun i => match i with | .call c => callArgsOk m c | _ => true) &&
    match b.term with
    | .invoke c _ _ => callArgsOk m c
    | _ => true

/-- **`ModOk`, decided.** -/
def Module.logOk (m : Module) : Bool :=
  m.funcs.toList.all fun fn => fn.blocks.toList.all (Block.logCallsOk m)

theorem Module.logOk_iff {m : Module} : m.logOk = true ↔ ModOk m := by
  constructor
  · intro h
    simp only [Module.logOk, List.all_eq_true, Array.mem_toList_iff] at h
    refine ⟨fun fn hfn b hb c hc => ?_, fun fn hfn b hb c n u ht => ?_⟩
    · have := h fn hfn b hb
      simp only [Block.logCallsOk, Bool.and_eq_true, List.all_eq_true] at this
      simpa using this.1 _ hc
    · have := h fn hfn b hb
      simp only [Block.logCallsOk, Bool.and_eq_true] at this
      have h2 := this.2
      rw [ht] at h2
      exact h2
  · intro hm
    simp only [Module.logOk, List.all_eq_true, Array.mem_toList_iff]
    intro fn hfn b hb
    simp only [Block.logCallsOk, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun i hi => ?_, ?_⟩
    · cases i <;> first | rfl | exact hm.call fn hfn b hb _ hi
    · split
      · exact hm.invoke fn hfn b hb _ _ _ ‹_›
      · rfl

/-- **`ModOk` is decidable** (`Module.logOk`). -/
instance (m : Module) : Decidable (ModOk m) := decidable_of_iff _ Module.logOk_iff

/-! ## The semantics over the guessing heap

One lemma per definition that runs in the monad, in the order of `IR/Concurrency/Bind/TicksSem.lean`:
nothing appended unless stated; a load, an exception header's field read, reads; a store, writes;
a read-modify-write, a copy, a `byval` argument, a step of the frame or of the thread library, a
step's shape (`Shp.sh`). -/

section Sem
variable {pk : Pick}

@[semwalk]
theorem raiseDeferred_appends {α : Type} (v : α) :
    LogS Shp.nil (raiseDeferred (H := GMem pk) v) := by
  intro s; unfold raiseDeferred fnNofreeAfter; log_shape
@[semwalk]
theorem checkForeign_appends (s : StG (GMem pk)) (b : BlockId) (x : Nat) (c : List (List Root))
    (n : Nat) (w d : Bool) : LogS Shp.nil (checkForeign (H := GMem pk) s b x c n w d) := by
  have hf : HeapReg.foreignAccess (H := GMem pk) s.mem b x c n w = .ok none := rfl
  intro s'; unfold checkForeign; rw [hf]; log_shape
@[semwalk]
theorem HeapReg.freeNote_appends (fs : List (BlockId × List (Option Ptr))) :
    LogS Shp.nil (HeapReg.freeNote (H := GMem pk) fs) :=
  fun _ => LogAt.pure () (Shp.le_refl _)
@[semwalk]
theorem HeapReg.envNote_appends (sy : Bool) (b a : Mem) :
    LogS Shp.nil (HeapReg.envNote (H := GMem pk) sy b a) :=
  fun _ => LogAt.pure () (Shp.le_refl _)

/-! ### The oracle and the monad's helpers -/

@[semwalk]
theorem _root_.LLVM2Lean.chooseEnv_appends : LogS Shp.nil (FVM.chooseEnv : MG (GMem pk) Nat) :=
  fun _ => LogAt.choose _ (Shp.le_refl _)
@[semwalk]
theorem _root_.LLVM2Lean.decode_appends {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    LogS Shp.nil (FVM.decode k dec : MG (GMem pk) α) :=
  fun _ => LogAt.of_keep (Shp.le_refl _) fun _ _ _ _ hr => by cases hr; rfl
@[semwalk]
theorem _root_.LLVM2Lean.chooseBool_appends (k : ChoiceKind) :
    LogS Shp.nil (FVM.chooseBool k : MG (GMem pk) Bool) := LLVM2Lean.decode_appends k _
@[semwalk]
theorem _root_.LLVM2Lean.chooseFin_appends (k : ChoiceKind) (n : Nat) (hn : 0 < n) :
    LogS Shp.nil (FVM.chooseFin k n hn : MG (GMem pk) (Fin n)) := LLVM2Lean.decode_appends k _
@[semwalk]
theorem _root_.LLVM2Lean.chooseBV_appends (k : ChoiceKind) (w : Nat) :
    LogS Shp.nil (FVM.chooseBV k w : MG (GMem pk) (BitVec w)) := LLVM2Lean.decode_appends k _
@[semwalk]
theorem _root_.LLVM2Lean.chooseLe_appends (k : ChoiceKind) (n : Nat) :
    LogS Shp.nil (FVM.chooseLe k n : MG (GMem pk) Nat) := LLVM2Lean.decode_appends k _
@[semwalk]
theorem _root_.LLVM2Lean.chooseGe_appends (k : ChoiceKind) (n t : Nat) :
    LogS Shp.nil (FVM.chooseGe k n t : MG (GMem pk) Nat) := LLVM2Lean.decode_appends k _
/-- Either branch: the join of their shapes. -/
@[semwalk]
theorem _root_.LLVM2Lean.either_appends {α : Type} (k : ChoiceKind) {a b : Shp}
    {x y : MG (GMem pk) α} (hx : LogS a x) (hy : LogS b y) (ha : Shp.nil ≤ a) :
    LogS (a.sup b) (FVM.either k x y) := by
  intro s
  unfold FVM.either
  refine LogAt.bind (a := Shp.nil) (b := a.sup b) (LLVM2Lean.chooseBool_appends k s)
    (fun _ _ v _ _ => ?_) (Shp.nil_seq_le _) (Shp.le_trans ha (Shp.le_sup_left ..))
  cases v
  · exact (hy _).mono (Shp.le_sup_right ..)
  · exact (hx _).mono (Shp.le_sup_left ..)
@[semwalk]
theorem _root_.LLVM2Lean.SemM.emit_appends (e : Event) :
    LogS Shp.nil (SemM.emit e : MG (GMem pk) Unit) :=
  fun _ => LogAt.of_keep (Shp.le_refl _) fun _ _ _ _ hr => by cases hr; rfl
@[semwalk]
theorem _root_.Functor.discard_appends {α : Type} {a : Shp} {x : MG (GMem pk) α}
    (hx : LogS a x) : LogS a (Functor.discard x) := by
  intro s
  show LogAt a (Functor.mapConst _ x) s
  rw [LawfulFunctor.map_const]
  exact (hx s).map
@[semwalk]
theorem _root_.Functor.mapRev_appends {α β : Type} {a : Shp} {x : MG (GMem pk) α} {f : α → β}
    (hx : LogS a x) : LogS a (x <&> f) := fun s => (hx s).map

/-! ### The state and the values -/


@[semwalk]
theorem callbacksForbidden_appends : LogS Shp.nil (callbacksForbidden (H := GMem pk)) := by
  log_def callbacksForbidden

@[semwalk]
theorem Val.asInt_appends (w v) : LogS Shp.nil (Val.asInt (m := MG (GMem pk)) w v) := by
  log_def Val.asInt
@[semwalk]
theorem Val.asIntLanes_appends (w v) : LogS Shp.nil (Val.asIntLanes (m := MG (GMem pk)) w v) := by
  log_def Val.asIntLanes
@[semwalk]
theorem Val.asPtr_appends (v) : LogS Shp.nil (Val.asPtr (m := MG (GMem pk)) v) := by log_def Val.asPtr
@[semwalk]
theorem Val.asVec_appends (v) : LogS Shp.nil (Val.asVec (m := MG (GMem pk)) v) := by log_def Val.asVec
@[semwalk]
theorem IBinOp.run_appends (op fl w) (x y : PVal w) :
    LogS Shp.nil (IBinOp.run (m := MG (GMem pk)) op fl x y) := by log_def IBinOp.run
@[semwalk]
theorem IBinOp.runLanes_appends (op fl w) (xs ys : List (PVal w)) :
    LogS Shp.nil (IBinOp.runLanes (m := MG (GMem pk)) op fl xs ys) := by log_def IBinOp.runLanes
@[semwalk]
theorem PVal.getDefined_appends (why w) (x : PVal w) :
    LogS Shp.nil (PVal.getDefined (m := MG (GMem pk)) why x) := by log_def PVal.getDefined
@[semwalk]
theorem Val.binOp_appends (op fl w a b) : LogS Shp.nil (Val.binOp (m := MG (GMem pk)) op fl w a b) := by
  log_def Val.binOp
@[semwalk]
theorem Val.icmp_appends (p sg w a b) : LogS Shp.nil (Val.icmp (m := MG (GMem pk)) p sg w a b) := by
  log_def Val.icmp
@[semwalk]
theorem Val.cast_appends (op fl w v a) : LogS Shp.nil (Val.cast (m := MG (GMem pk)) op fl w v a) := by
  log_def Val.cast
@[semwalk]
theorem Val.select1_appends (t c a b) : LogS Shp.nil (Val.select1 (m := MG (GMem pk)) t c a b) := by
  log_def Val.select1
@[semwalk]
theorem Val.select_appends (t c a b) : LogS Shp.nil (Val.select (m := MG (GMem pk)) t c a b) := by
  log_def Val.select
@[semwalk]
theorem Val.asCond_appends (w why c) : LogS Shp.nil (Val.asCond (m := MG (GMem pk)) w why c) := by
  log_def Val.asCond




@[semwalk]
theorem fnNofreeAfter_appends {α : Type} (why : Option String) (v : α) :
    LogS Shp.nil (fnNofreeAfter (H := GMem pk) why v) := by
  log_def fnNofreeAfter
@[semwalk]
theorem checkFree_appends (b via fam) : LogS Shp.nil (checkFree (H := GMem pk) b via fam) := by
  log_def checkFree
@[semwalk]
theorem checkStackFree_appends (bs note) : LogS Shp.nil (checkStackFree (H := GMem pk) bs note) := by
  log_def checkStackFree

/-- **The effect check appends nothing**: it writes nothing (nor does the read site's `poisonInits`
for the unmarked `initializes` bytes a read finds). -/
@[semwalk]
theorem checkEffect_appends (p : PPtr) (n : Nat) (w d : Bool) :
    LogS Shp.nil (checkEffect (H := GMem pk) p n w d) := by
  intro s
  unfold checkEffect
  refine LogAt.get_bind (Shp.le_refl _) ?_
  cases p with
  | val q =>
    cases hv : accessVerdict s q n w true with
    | error why =>
      simp only [hv]
      cases d && !w
      · simp only [Bool.false_eq_true, ↓reduceIte]; log_shape
      · simp only [↓reduceIte]
        cases hv' : accessVerdict s.relaxNone q n false true with
        | error why' => log_shape
        | ok v =>
          cases v with
          | none => log_shape
          | some v =>
            obtain ⟨k, acts, pz, ur⟩ := v
            log_shape
    | ok v =>
      cases v with
      | none => simp only [hv]; log_shape
      | some v =>
        obtain ⟨k, acts, pz, ur⟩ := v
        simp only [hv]
        log_shape
  | _ => (try simp only []); log_shape

/-- The effect check of a read reads the state, then checks: nothing appended. -/
@[semwalk]
theorem checkRead_appends (p : PPtr) (n : Nat) : LogS Shp.nil (checkRead (H := GMem pk) p n) := by
  log_def checkRead

/-- The read site's `poisonInits`: it writes nothing, so it appends nothing (also before a refusal
over the interpreter's cap, `Intrinsic.exec`, `Libc.execString`, whose rest is a copy). -/
@[semwalk]
theorem poisonInits_appends (z : Option InitPz) : LogS Shp.nil (poisonInits (H := GMem pk) z) := by
  log_def poisonInits

/-- The effect checks of a write, of a read-modify-write and of an atomic write: nothing
appended. -/
@[semwalk]
theorem checkWrite_appends (p : PPtr) (n : Nat) : LogS Shp.nil (checkWrite (H := GMem pk) p n) := by
  log_def checkWrite
@[semwalk]
theorem checkRmw_appends (p : PPtr) (n : Nat) : LogS Shp.nil (checkRmw (H := GMem pk) p n) := by
  log_def checkRmw
@[semwalk]
theorem checkAtomicRmw_appends (p : PPtr) (n : Nat) :
    LogS Shp.nil (checkAtomicRmw (H := GMem pk) p n) := by
  log_def checkAtomicRmw
@[semwalk]
theorem checkAtomicWrite_appends (p : PPtr) (n : Nat) :
    LogS Shp.nil (checkAtomicWrite (H := GMem pk) p n) := by
  log_def checkAtomicWrite

@[semwalk]
theorem checkEnvAccess_appends (b : BlockId) (runs : List (Nat × Nat)) (c : List (List Root))
    (w : Bool) (f : List (List Root)) : LogS Shp.nil (checkEnvAccess (H := GMem pk) b runs c w f) := by
  have hf : ∀ (m : GMem pk) (b : BlockId) (x : Nat) (c : List (List Root)) (n : Nat) (w : Bool),
      HeapReg.foreignAccess (H := GMem pk) m b x c n w = .ok none := fun _ _ _ _ _ _ => rfl
  intro s'; unfold checkEnvAccess; simp only [hf]; log_shape

/-! ### `IR/Value/Aggregate.lean` -/

@[semwalk]
theorem Val.asAgg_appends (x) :
    LogS Shp.nil (Val.asAgg (m := MG (GMem pk)) x) := by log_def Val.asAgg
@[semwalk]
theorem Val.asBytes_appends (x) :
    LogS Shp.nil (Val.asBytes (m := MG (GMem pk)) x) := by log_def Val.asBytes
@[semwalk]
theorem Val.extractElement_appends (vt w v idx) :
    LogS Shp.nil (Val.extractElement (m := MG (GMem pk)) vt w v idx) := by log_def Val.extractElement
@[semwalk]
theorem Val.insertElement_appends (vt w v e idx) :
    LogS Shp.nil (Val.insertElement (m := MG (GMem pk)) vt w v e idx) := by log_def Val.insertElement
@[semwalk]
theorem Val.shuffle_appends (t v₁ v₂ mask) :
    LogS Shp.nil (Val.shuffle (m := MG (GMem pk)) t v₁ v₂ mask) := by log_def Val.shuffle
@[semwalk]
theorem Val.extractValue_appends (a0 a1) :
    LogS Shp.nil (Val.extractValue (m := MG (GMem pk)) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => log_def Val.extractValue
  | cons i is ih => log_def Val.extractValue
@[semwalk]
theorem Val.insertValue_appends (a0 a1 a2) :
    LogS Shp.nil (Val.insertValue (m := MG (GMem pk)) a0 a1 a2) := by
  induction a2 generalizing a0 with
  | nil => log_def Val.insertValue
  | cons i is ih => log_def Val.insertValue

/-! ### `IR/Sem/Gep.lean` -/

@[semwalk]
theorem gepWalk_appends (a0 a1) : LogS Shp.nil (gepWalk (H := GMem pk) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => log_def gepWalk
  | cons i is ih => cases a0 <;> log_def gepWalk
@[semwalk]
theorem gepTerms_appends (srcTy x) :
    LogS Shp.nil (gepTerms (H := GMem pk) srcTy x) := by log_def gepTerms
@[semwalk]
theorem blockSize?_appends (b) :
    LogS Shp.nil (blockSize? (H := GMem pk) b) := by log_def blockSize?
@[semwalk]
theorem blockAddr?_appends (b) :
    LogS Shp.nil (blockAddr? (H := GMem pk) b) := by log_def blockAddr?
@[semwalk]
theorem gep_appends (fl srcTy base idxs as) :
    LogS Shp.nil (gep (H := GMem pk) fl srcTy base idxs as) := by
  intro s; unfold gep; log_shape_ite

/-! ### `IR/Sem/Operand.lean` -/

@[semwalk]
theorem Val.bitLanes_appends (w x) :
    LogS Shp.nil (Val.bitLanes (H := GMem pk) w x) := by log_def Val.bitLanes
@[semwalk]
theorem Byte.resolveR_appends (b) :
    LogS Shp.nil (Byte.resolveR (H := GMem pk) b) := by log_def Byte.resolveR
@[semwalk]
theorem Bytes.resolveR_appends (bs) :
    LogS Shp.nil (Bytes.resolveR (H := GMem pk) bs) := by log_def Bytes.resolveR
@[semwalk]
theorem Bytes.castR_appends (t bs) :
    LogS Shp.nil (Bytes.castR (H := GMem pk) t bs) := by log_def Bytes.castR
@[semwalk]
theorem bitcastLanesVal_appends (src dst v) :
    LogS Shp.nil (bitcastLanesVal (H := GMem pk) src dst v) := by log_def bitcastLanesVal
@[semwalk]
theorem bitcastVal_appends (src dst v) :
    LogS Shp.nil (bitcastVal (H := GMem pk) src dst v) := by log_def bitcastVal
@[semwalk]
theorem checkR_appends (p n a acc) :
    LogS Shp.rd (checkR (H := GMem pk) p n a acc) := by log_def checkR
@[semwalk]
theorem exposeR_appends (q) :
    LogS Shp.nil (exposeR (H := GMem pk) q) := by log_def exposeR
@[semwalk]
theorem PPtr.fixedR_appends (p) :
    LogS Shp.nil (PPtr.fixedR (H := GMem pk) p) := by log_def PPtr.fixedR
@[semwalk]
theorem PPtr.castR_appends (d p) :
    LogS Shp.nil (PPtr.castR (H := GMem pk) d p) := by log_def PPtr.castR
@[semwalk]
theorem PPtr.addrR_appends (p) :
    LogS Shp.nil (PPtr.addrR (H := GMem pk) p) := by log_def PPtr.addrR
@[semwalk]
theorem PPtr.toIntR_appends (b p) :
    LogS Shp.nil (PPtr.toIntR (H := GMem pk) b p) := by log_def PPtr.toIntR
@[semwalk]
theorem PPtr.stampR_appends (p) :
    LogS Shp.nil (PPtr.stampR (H := GMem pk) p) := by log_def PPtr.stampR
@[semwalk]
theorem castVal_appends (op fl src dst v) :
    LogS Shp.nil (castVal (H := GMem pk) op fl src dst v) := by log_def castVal
@[semwalk]
theorem Val.asIdx_appends (x) :
    LogS Shp.nil (Val.asIdx (H := GMem pk) x) := by log_def Val.asIdx
@[semwalk]
theorem addrOf_appends (what x) :
    LogS Shp.nil (addrOf (H := GMem pk) what x) := by log_def addrOf
@[semwalk]
theorem provRes_appends (ρ sl v) :
    LogS Shp.nil (provRes (H := GMem pk) ρ sl v) := by log_def provRes
mutual
@[semwalk]
theorem Const.eval_appends : (c : Const) → LogS Shp.nil (Const.eval (H := GMem pk) c)
  | .vec _ cs => by have := Const.evalList_appends cs; log_def Const.eval
  | .arr _ cs => by have := Const.evalList_appends cs; log_def Const.eval
  | .struct _ cs => by have := Const.evalList_appends cs; log_def Const.eval
  | .bin _ _ _ a b => by
    have := Const.eval_appends a; have := Const.eval_appends b; log_def Const.eval
  | .cast _ _ _ _ c => by have := Const.eval_appends c; log_def Const.eval
  | .gep _ _ b cs => by
    have := Const.eval_appends b; have := Const.evalList_appends cs; log_def Const.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by log_def Const.eval
@[semwalk]
theorem Const.evalList_appends : (cs : List Const) → LogS Shp.nil (Const.evalList (H := GMem pk) cs)
  | [] => by log_def Const.evalList
  | c :: cs => by
    have := Const.eval_appends c; have := Const.evalList_appends cs; log_def Const.evalList
end
@[semwalk]
theorem Opd.eval_appends (ρ x) :
    LogS Shp.nil (Opd.eval (H := GMem pk) ρ x) := by log_def Opd.eval
@[semwalk]
theorem Opd.evalList_appends (ρ os) :
    LogS Shp.nil (Opd.evalList (H := GMem pk) ρ os) := by log_def Opd.evalList
@[semwalk]
theorem PPtr.resolveR_appends (p n al c) :
    LogS Shp.nil (PPtr.resolveR (H := GMem pk) p n al c) := by log_def PPtr.resolveR
@[semwalk]
theorem PPtr.resolveP_appends (p n c) :
    LogS Shp.nil (PPtr.resolveP (H := GMem pk) p n c) := by log_def PPtr.resolveP

/-! ### `IR/Sem/Float.lean` -/

@[semwalk]
theorem pick_appends {w : Nat} (fp cs) :
    LogS Shp.nil (pick (H := GMem pk) (w := w) fp cs) := by log_def pick
@[semwalk]
theorem fbinVal_appends (fp op fl f a b) :
    LogS Shp.nil (fbinVal (H := GMem pk) fp op fl f a b) := by log_def fbinVal
@[semwalk]
theorem fnegVal_appends (fp fl f a) :
    LogS Shp.nil (fnegVal (H := GMem pk) fp fl f a) := by log_def fnegVal
@[semwalk]
theorem fcmpVal_appends (p fl f a b) :
    LogS Shp.nil (fcmpVal (H := GMem pk) p fl f a b) := by log_def fcmpVal
@[semwalk]
theorem fcastVal_appends (fp op fl nneg src dst v) :
    LogS Shp.nil (fcastVal (H := GMem pk) fp op fl nneg src dst v) := by log_def fcastVal
@[semwalk]
theorem fmaVal_appends (fp t a b c) :
    LogS Shp.nil (fmaVal (H := GMem pk) fp t a b c) := by log_def fmaVal
@[semwalk]
theorem fmuladdVal_appends (fp t a b c) :
    LogS Shp.nil (fmuladdVal (H := GMem pk) fp t a b c) := by log_def fmuladdVal
@[semwalk]
theorem FmaOpd.read_appends (nd f ρ o) :
    LogS Shp.nil (FmaOpd.read (H := GMem pk) nd f ρ o) := by log_def FmaOpd.read
@[semwalk]
theorem Contraction.holds_appends (ρ c) :
    LogS Shp.nil (Contraction.holds (H := GMem pk) ρ c) := by log_def Contraction.holds
@[semwalk]
theorem Contraction.cands_appends (nd f ρ own c) :
    LogS Shp.nil (Contraction.cands (H := GMem pk) nd f ρ own c) := by log_def Contraction.cands
@[semwalk]
theorem pickAlt_appends {w : Nat} (alts) :
    LogS Shp.nil (pickAlt (H := GMem pk) (w := w) alts) := by log_def pickAlt
@[semwalk]
theorem fbinCVal_appends (fp op fl f cs ρ a b) :
    LogS Shp.nil (fbinCVal (H := GMem pk) fp op fl f cs ρ a b) := by log_def fbinCVal

/-! ### `IR/Sem/Inst.lean` -/

@[semwalk]
theorem ptrIcmp_appends (p samesign a b) :
    LogS Shp.nil (ptrIcmp (H := GMem pk) p samesign a b) := by log_def ptrIcmp
@[semwalk]
theorem cmpxchgCapture_appends (t c r) :
    LogS Shp.nil (cmpxchgCapture (H := GMem pk) t c r) := by log_def cmpxchgCapture
@[semwalk]
theorem icmpVal_appends (p samesign t a b) :
    LogS Shp.nil (icmpVal (H := GMem pk) p samesign t a b) := by log_def icmpVal
@[semwalk]
theorem chooseInts_appends (n : Nat) : LogS Shp.nil (chooseInts (H := GMem pk) n) := by
  induction n with
  | zero => log_def chooseInts
  | succ n ih => log_def chooseInts
@[semwalk]
theorem freezeVal_appends (v) :
    LogS Shp.nil (freezeVal (H := GMem pk) v) := by log_def freezeVal
@[semwalk]
theorem ValMd.applyLeaf_appends (md x) :
    LogS Shp.nil (ValMd.applyLeaf (H := GMem pk) md x) := by log_def ValMd.applyLeaf
@[semwalk]
theorem ValMd.apply_appends (md v) :
    LogS Shp.nil (ValMd.apply (H := GMem pk) md v) := by log_def ValMd.apply
@[semwalk]
theorem ValMd.applyPoison_appends (md v) :
    LogS Shp.nil (ValMd.applyPoison (H := GMem pk) md v) := by log_def ValMd.applyPoison
@[semwalk]
theorem bitextractVal_appends (t src off) :
    LogS Shp.nil (bitextractVal (H := GMem pk) t src off) := by log_def bitextractVal
@[semwalk]
theorem bitinsertVal_appends (bt t base v off) :
    LogS Shp.nil (bitinsertVal (H := GMem pk) bt t base v off) := by log_def bitinsertVal
@[semwalk]
theorem volatilePre_appends (okTy what p n a acc) :
    LogS Shp.rd (volatilePre (H := GMem pk) okTy what p n a acc) := by log_def volatilePre
@[semwalk]
theorem Inst.exec_appends (ρ i ur fp sl tgt) :
    LogS Shp.sh (Inst.exec (H := GMem pk) ρ i ur fp sl tgt) := by log_def Inst.exec

/-! ### `IR/Sem/Eh.lean` -/

@[semwalk]
theorem Eh.excBlock_appends (what v) :
    LogS Shp.rd (Eh.excBlock (H := GMem pk) what v) := by log_def Eh.excBlock
@[semwalk]
theorem Eh.getField_appends (p o t) :
    LogS Shp.rd (Eh.getField (H := GMem pk) p o t) := by log_def Eh.getField
@[semwalk]
theorem Eh.setField_appends (p o t v) :
    LogS Shp.sh (Eh.setField (H := GMem pk) p o t v) := by log_def Eh.setField
@[semwalk]
theorem Eh.getPtrField_appends (what p o) :
    LogS Shp.rd (Eh.getPtrField (H := GMem pk) what p o) := by log_def Eh.getPtrField
@[semwalk]
theorem Eh.thrownType_appends (what p) :
    LogS Shp.rd (Eh.thrownType (H := GMem pk) what p) := by log_def Eh.thrownType
@[semwalk]
theorem Eh.caught_appends :
    LogS Shp.nil (Eh.caught (H := GMem pk) ) := by log_def Eh.caught
@[semwalk]
theorem Eh.setCaught_appends (e) :
    LogS Shp.nil (Eh.setCaught (H := GMem pk) e) := by log_def Eh.setCaught
@[semwalk]
theorem Eh.allocate_appends (n) :
    LogS Shp.sh (Eh.allocate (H := GMem pk) n) := by log_def Eh.allocate
@[semwalk]
theorem Eh.release_appends (p) :
    LogS Shp.sh (Eh.release (H := GMem pk) p) := by log_def Eh.release
@[semwalk]
theorem Eh.free_appends (obj) :
    LogS Shp.sh (Eh.free (H := GMem pk) obj) := by log_def Eh.free
@[semwalk]
theorem Eh.throw__appends (obj tinfo dtor) :
    LogS Shp.sh (Eh.throw_ (H := GMem pk) obj tinfo dtor) := by log_def Eh.throw_
@[semwalk]
theorem Eh.getExceptionPtr_appends (exn) :
    LogS Shp.rd (Eh.getExceptionPtr (H := GMem pk) exn) := by log_def Eh.getExceptionPtr
@[semwalk]
theorem Eh.beginCatch_appends (exn) :
    LogS Shp.rd (Eh.beginCatch (H := GMem pk) exn) := by log_def Eh.beginCatch
@[semwalk]
theorem Eh.endCatch_appends :
    LogS Shp.sh (Eh.endCatch (H := GMem pk) ) := by log_def Eh.endCatch
@[semwalk]
theorem Eh.checkResume_appends (e) :
    LogS Shp.rd (Eh.checkResume (H := GMem pk) e) := by log_def Eh.checkResume
@[semwalk]
theorem Eh.atexit_appends (dtor obj) :
    LogS Shp.nil (Eh.atexit (H := GMem pk) dtor obj) := by log_def Eh.atexit
@[semwalk]
theorem Eh.typeidFor_appends (tinfo) :
    LogS Shp.nil (Eh.typeidFor (H := GMem pk) tinfo) := by log_def Eh.typeidFor
@[semwalk]
theorem Eh.catches_appends (m h t) :
    LogS Shp.nil (Eh.catches (H := GMem pk) m h t) := by log_def Eh.catches
@[semwalk]
theorem Eh.firstCatch_appends (a0 a1 a2) : LogS Shp.nil (Eh.firstCatch (H := GMem pk) a0 a1 a2) := by
  induction a2 with
  | nil => log_def Eh.firstCatch
  | cons c cs ih => cases c <;> log_def Eh.firstCatch
@[semwalk]
theorem Eh.adjustedFor_appends (m p x) :
    LogS Shp.rd (Eh.adjustedFor (H := GMem pk) m p x) := by log_def Eh.adjustedFor
@[semwalk]
theorem Eh.landing?_appends (m lp e) :
    LogS Shp.sh (Eh.landing? (H := GMem pk) m lp e) := by log_def Eh.landing?
@[semwalk]
theorem Eh.exec_appends (f args) :
    LogS Shp.sh (Eh.exec (H := GMem pk) f args) := by log_def Eh.exec

/-! ### `IR/Sem/Havoc.lean` and `IR/Sem/Sys/Base.lean`: the draws and the start, which the raw
entry reads below the intrinsics -/

@[semwalk]
theorem chooseEnvs_appends (n : Nat) : LogS Shp.nil (chooseEnvs (H := GMem pk) n) := by
  induction n with
  | zero => log_def chooseEnvs
  | succ n ih => log_def chooseEnvs
/-- The environment's answer to a question (`Sys.draw`): oracle reads only. -/
@[semwalk]
theorem Sys.draw_appends (q : OS.Ask) : LogS Shp.nil (Sys.draw (H := GMem pk) q) := by
  log_def Sys.draw
/-- The start at the first OS entry (`Sys.ensureStarted`): OS requests and oracle reads only. -/
@[semwalk]
theorem Sys.ensureStarted_appends (cfg : SemCfg) :
    LogS Shp.nil (Sys.ensureStarted (H := GMem pk) cfg) := by
  intro s; unfold Sys.ensureStarted Sys.startAnswers; log_shape
/-- The source's word at a point of a call (`Sys.src`): OS requests and oracle reads only. -/
@[semwalk]
theorem Sys.src_appends (cfg : SemCfg) (p : Sys.Point) :
    LogS Shp.nil (Sys.src (H := GMem pk) cfg p) := by
  log_def Sys.src
/-- The answer to a question (`Sys.answer`): OS requests and oracle reads only. -/
@[semwalk]
theorem Sys.answer_appends (cfg : SemCfg) (q : OS.Ask) :
    LogS Shp.nil (Sys.answer (H := GMem pk) cfg q) := by
  log_def Sys.answer

/-! ### IR/Sem/Sys/Raw.lean: the raw entry

A call through the raw entry runs its sections in one step: the quiet ones copy nothing
(`Shp.nil`), a copy in alone reads (`Shp.rd`), and the one section with both copies reads before
it stores (`Shp.sh`), after which only quiet sections run; so the whole call has a step's shape. -/

/-- The registers' words (`Sys.rawWords`): no access; recursion on the list. -/
@[semwalk]
theorem Sys.rawWords_appends (vs : List Val) : LogS Shp.nil (Sys.rawWords (H := GMem pk) vs) := by
  induction vs with
  | nil => log_def Sys.rawWords
  | cons v vs ih => log_def Sys.rawWords
/-- A call decoded through the kernel's table (`Sys.rawDecode`): no access. -/
@[semwalk]
theorem Sys.rawDecode_appends (mem : Bool) (num : Val) (args : List Val) :
    LogS Shp.nil (Sys.rawDecode (H := GMem pk) mem num args) := by log_def Sys.rawDecode
/-- The caller's bytes read at the raw entry (`Sys.rawCopyIn`): one load. -/
@[semwalk]
theorem Sys.rawCopyIn_appends (bulk : Option Nat) (p : Val) (n : Nat) :
    LogS Shp.rd (Sys.rawCopyIn (H := GMem pk) bulk p n) := by log_def Sys.rawCopyIn
/-- The bytes stored for the caller at the raw entry (`Sys.rawCopyOut`): the checks, one store. -/
@[semwalk]
theorem Sys.rawCopyOut_appends (bulk : Option Nat) (p : Val) (bs : List UInt8) :
    LogS Shp.sh (Sys.rawCopyOut (H := GMem pk) bulk p bs) := by log_def Sys.rawCopyOut
/-- **A kernel critical section run through the raw entry's instance** (`OSOps.run` over
`Sys.rawOps`): its copy-in reads before its copy-out stores, the rest OS requests, answers and
events. -/
@[semwalk]
theorem Sys.rawRun_appends (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    LogS Shp.sh ((Sys.rawOps (H := GMem pk) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.rawOps
  dsimp only
  log_shape
/-- A section that copies nothing (`OSOps.run` over `Sys.quietOps`): no access. -/
@[semwalk]
theorem Sys.quietRun_appends (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R)
    (a : A) : LogS Shp.nil ((Sys.quietOps (H := GMem pk) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.quietOps Sys.rawOps
  dsimp only
  log_shape
/-- A section that only copies in (`OSOps.run` over `Sys.inOps`): reads only. -/
@[semwalk]
theorem Sys.inRun_appends (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    LogS Shp.rd ((Sys.inOps (H := GMem pk) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.inOps Sys.rawOps
  dsimp only
  log_shape
/-- What a section's run gives (`Sys.retOf`): no access. -/
@[semwalk]
theorem Sys.retOf_appends (r : Option (OS.Linux.Next (OS.Linux.Call Val))) :
    LogS Shp.nil (Sys.retOf (H := GMem pk) r) := by log_def Sys.retOf
/-- The section of a phase at the raw entry (`Sys.rawSection`): one section's shape. -/
@[semwalk]
theorem Sys.rawSection_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.rawSection (H := GMem pk) cfg c) := by log_def Sys.rawSection
/-- The section of a phase, copying nothing (`Sys.quietSection`): no access. -/
@[semwalk]
theorem Sys.quietSection_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.nil (Sys.quietSection (H := GMem pk) cfg c) := by log_def Sys.quietSection
/-- The section of a phase, copying in only (`Sys.inSection`): reads only. -/
@[semwalk]
theorem Sys.inSection_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.rd (Sys.inSection (H := GMem pk) cfg c) := by log_def Sys.inSection
/-- The sections that copy nothing (`Sys.rawQuiet`): no access; recursion on the fuel. -/
@[semwalk]
theorem Sys.rawQuiet_appends (cfg : SemCfg) (k : Nat) (c : OS.Linux.Call Val) :
    LogS Shp.nil (Sys.rawQuiet (H := GMem pk) cfg k c) := by
  induction k generalizing c with
  | zero => log_def Sys.rawQuiet
  | succ k ih => log_def Sys.rawQuiet
/-- A call's sections after its first copying phase (`Sys.rawCopying`): reads (a copy in alone),
then one section's shape, then no access. -/
@[semwalk]
theorem Sys.rawCopying_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.rawCopying (H := GMem pk) cfg c) := by log_def Sys.rawCopying
/-- The whole call in one step (`Sys.rawWhole`): no access, then the copying sections. -/
@[semwalk]
theorem Sys.rawWhole_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.rawWhole (H := GMem pk) cfg c) := by log_def Sys.rawWhole
/-- **A system call through the raw entry, whole in this step** (`Sys.raw`): a step's shape. -/
@[semwalk]
theorem Sys.raw_appends (cfg : SemCfg) (mem : Bool) (num : Val) (args : List Val) :
    LogS Shp.sh (Sys.raw (H := GMem pk) cfg mem num args) := by log_def Sys.raw
/-- **A raw call that goes on in a later step** (`Sys.rawResume`): the gate, then one section. -/
@[semwalk]
theorem Sys.rawResume_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.rawResume (H := GMem pk) cfg c) := by log_def Sys.rawResume

/-! ### `IR/Sem/Intrinsic.lean` -/

@[semwalk]
theorem intLanes_appends (t v) :
    LogS Shp.nil (intLanes (H := GMem pk) t v) := by log_def intLanes
@[semwalk]
theorem ofLanes_appends (w isVec xs) :
    LogS Shp.nil (ofLanes (H := GMem pk) w isVec xs) := by log_def ofLanes
@[semwalk]
theorem lanes1_appends (t f a) :
    LogS Shp.nil (lanes1 (H := GMem pk) t f a) := by log_def lanes1
@[semwalk]
theorem lanes2_appends (t f a b) :
    LogS Shp.nil (lanes2 (H := GMem pk) t f a b) := by log_def lanes2
@[semwalk]
theorem lanes3_appends (t f a b c) :
    LogS Shp.nil (lanes3 (H := GMem pk) t f a b c) := by log_def lanes3
@[semwalk]
theorem immBool_appends (v) :
    LogS Shp.nil (immBool (H := GMem pk) v) := by log_def immBool
@[semwalk]
theorem memLen_appends (w v) :
    LogS Shp.nil (memLen (H := GMem pk) w v) := by log_def memLen
@[semwalk]
theorem assumeAlignExec_appends (aw ow p a o) :
    LogS Shp.nil (assumeAlignExec (H := GMem pk) aw ow p a o) := by log_def assumeAlignExec
@[semwalk]
theorem checkInlineRanges_appends (i d s len) :
    LogS Shp.rd (checkInlineRanges (H := GMem pk) i d s len) := by log_def checkInlineRanges
/-- **The variable argument intrinsics** (`Sem/VaList.lean`): the first `va_start`
makes the areas (`alloca`s, no phase), stores the tag (a step's shape), then writes the images
(`vaFill`: a record read, then a plain write); `va_end` stores, `va_copy` is a copy's shape. -/
@[semwalk]
theorem vaBuild_appends (pr) : LogS Shp.nil (vaBuild (H := GMem pk) pr) := by log_def vaBuild
@[semwalk]
theorem vaFill_appends (p bs) : LogS Shp.wr (vaFill (H := GMem pk) p bs) := by log_def vaFill
@[semwalk]
theorem vaAreas_appends : LogS Shp.nil (vaAreas (H := GMem pk)) := by log_def vaAreas
@[semwalk]
theorem vaStartExec_appends (p) :
    LogS Shp.sh (vaStartExec (H := GMem pk) p) := by log_def vaStartExec
@[semwalk]
theorem vaEndExec_appends (p) : LogS Shp.sh (vaEndExec (H := GMem pk) p) := by log_def vaEndExec
@[semwalk]
theorem vaCopyBytes_appends (d s) :
    LogS Shp.sh (vaCopyBytes (H := GMem pk) d s) := by log_def vaCopyBytes
@[semwalk]
theorem vaCopyExec_appends (d s) :
    LogS Shp.sh (vaCopyExec (H := GMem pk) d s) := by log_def vaCopyExec
@[semwalk]
theorem copyOverlapUB_appends (d s n) :
    LogS Shp.nil (copyOverlapUB (H := GMem pk) d s n) := by log_def copyOverlapUB
@[semwalk]
theorem volatileBulk_appends (vol i d s n) :
    LogS Shp.rd (volatileBulk (H := GMem pk) vol i d s n) := by log_def volatileBulk
@[semwalk]
theorem volatileAfter_appends (vol) :
    LogS Shp.nil (volatileAfter (H := GMem pk) vol) := by log_def volatileAfter
/-- `Intrinsic.exec_appends` at one shape of the argument list, a case per intrinsic: the call
unfolded, its `match` reduced on the constructors (`simp only`), then the walk. No `split` of that
`match`: its splitter, which Lean builds anew in each module that splits it, costs about half the
default heartbeats, for the overlap of its last arm with the others. -/
macro "log_intr" : tactic => `(tactic| (
  intro i; cases i <;> (intro s; delta Intrinsic.exec; simp only; log_shape)))

section IntrShapes
variable {fty : FnTy} {cfg : SemCfg} {a b c d e : Val} {rest : List Val}

theorem Intrinsic.exec_appends_0 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i [] fty cfg) := by log_intr
theorem Intrinsic.exec_appends_1 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i [a] fty cfg) := by log_intr
theorem Intrinsic.exec_appends_2 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i [a, b] fty cfg) := by log_intr
theorem Intrinsic.exec_appends_3 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i [a, b, c] fty cfg) := by log_intr
theorem Intrinsic.exec_appends_4 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i [a, b, c, d] fty cfg) := by log_intr
theorem Intrinsic.exec_appends_5 : ∀ i : Intrinsic,
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) i (a :: b :: c :: d :: e :: rest) fty cfg) := by
  log_intr

end IntrShapes

@[semwalk]
theorem Intrinsic.exec_appends (a0 a1 a2 a3) :
    LogS Shp.sh (Intrinsic.exec (H := GMem pk) a0 a1 a2 a3) := by
  rcases a1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · exact Intrinsic.exec_appends_0 a0
  · exact Intrinsic.exec_appends_1 a0
  · exact Intrinsic.exec_appends_2 a0
  · exact Intrinsic.exec_appends_3 a0
  · exact Intrinsic.exec_appends_4 a0
  · exact Intrinsic.exec_appends_5 a0

/-! ### `IR/Sem/Frame.lean` -/

@[semwalk]
theorem Module.func?_appends (m f) :
    LogS Shp.nil (Module.func? (H := GMem pk) m f) := by log_def Module.func?
@[semwalk]
theorem Module.decl?_appends (m d) :
    LogS Shp.nil (Module.decl? (H := GMem pk) m d) := by log_def Module.decl?
@[semwalk]
theorem Func.block?_appends (fn l) :
    LogS Shp.nil (Func.block? (H := GMem pk) fn l) := by log_def Func.block?
@[semwalk]
theorem pushAct_appends (a) :
    LogS Shp.nil (pushAct (H := GMem pk) a) := by log_def pushAct

/-- **The roots of an activation append nothing.** -/
@[semwalk]
theorem bindRoots_appends (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    LogS Shp.nil (bindRoots (H := GMem pk) cfg eff ps args) := by
  intro s
  unfold bindRoots
  dsimp only
  split
  all_goals first
    | exact LogAt.pure _ (Shp.le_refl _)
    | (refine LogAt.get_bind (Shp.le_refl _) ?_
       split
       · split
         · try dsimp only
           refine LogAt.bind (a := Shp.nil) (b := Shp.nil) (LogAt.modify (Shp.le_refl _) rfl)
             (fun _ _ _ _ _ => LogAt.pure _ (Shp.le_refl _)) (by decide) (by decide)
         · exact LogAt.pure _ (Shp.le_refl _)
       · exact LogAt.pure _ (Shp.le_refl _))
@[semwalk]
theorem checkDerefBytes_appends (what attr p n) :
    LogS Shp.rd (checkDerefBytes (H := GMem pk) what attr p n) := by log_def checkDerefBytes
@[semwalk]
theorem checkAttrs_appends (what a v) :
    LogS Shp.rd (checkAttrs (H := GMem pk) what a v) := by log_def checkAttrs
@[semwalk]
theorem storeBackRead_appends (p n) :
    LogS Shp.nil (storeBackRead (H := GMem pk) p n) := by log_def storeBackRead

theorem findSome_byval_some {as : List ParamAttrs} {t : Ty} (h : as.findSome? (·.byval) = some t) :
    as.any (fun a => a.byval.isSome) = true := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    simp only [List.any_cons, Bool.or_eq_true]
    cases hb : a.byval with
    | some _ => exact Or.inl rfl
    | none =>
      simp only [List.findSome?_cons, hb] at h
      exact Or.inr (ih h)

theorem findSome_byval_none {as : List ParamAttrs} (h : as.findSome? (·.byval) = none) :
    as.any (fun a => a.byval.isSome) = false := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases hb : a.byval with
    | some _ => simp [hb] at h
    | none =>
      simp only [List.findSome?_cons, hb] at h
      simp [hb, ih h]

/-- **An argument's ABI checks in the check pass read** (`abiCheck`): a `byval` copy's source;
the copy and a `writable` argument's store-back are written by the write pass (`makeCopies`). -/
@[semwalk]
theorem byvalForbidden_appends (p : Ptr) (n al : Nat) :
    LogS Shp.rd (byvalForbidden (H := GMem pk) p n al) := by log_def byvalForbidden

@[semwalk]
theorem abiCheck_appends (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    LogS Shp.rd (abiCheck (H := GMem pk) what as need p) := by log_def abiCheck

@[semwalk]
theorem checkDeref_appends (what : String) (deref orNull : Nat) (v : Val) (as : List ParamAttrs)
    (pend : Bool) : LogS Shp.rd (checkDeref (H := GMem pk) what deref orNull v as pend) := by
  log_def checkDeref

/-- **A boundary value's attribute checks read** (`checkDeref`'s liveness read, through `liveOf`).
Not registered: its callers pick it or the plain form (`checkAttrsAll_appends_noread`). -/
theorem checkAttrsAll_appends (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : LogS Shp.rd (checkAttrsAll (H := GMem pk) what as md v pend) := by
  log_def checkAttrsAll

/-- With sources that ask no `dereferenceable` bytes and make no copy, `checkDeref` returns its
value. -/
theorem checkDeref_of_noread {what : String} {as : List ParamAttrs} {v : Val} {pend : Bool}
    (h : resReads as = false) :
    checkDeref (H := GMem pk) what (as.foldl (fun n a => max n a.derefBytes) 0)
      (as.foldl (fun n a => max n a.derefOrNull) 0) v as pend = pure v := by
  simp only [resReads, Bool.or_eq_false_iff] at h
  have h1 : ParamAttrs.needOf as = 0 := Decidable.of_not_not (of_decide_eq_false h.1)
  simp only [ParamAttrs.needOf] at h1
  unfold checkDeref
  simp only [h1, h.2, ne_eq, not_true_eq_false, decide_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte]

/-- **A boundary value's attribute checks append nothing** when its sources ask no
`dereferenceable` bytes and make no copy (`resReads`). -/
theorem checkAttrsAll_appends_noread (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (h : resReads as = false) {pend : Bool} :
    LogS Shp.nil (checkAttrsAll (H := GMem pk) what as md v pend) := by
  intro s; unfold checkAttrsAll; simp only [checkDeref_of_noread h]; log_shape

@[semwalk]
theorem checkAbi_appends (what : String) (as : List ParamAttrs) (v : Val) :
    LogS Shp.rd (checkAbi (H := GMem pk) what as v) := by log_def checkAbi

@[semwalk]
theorem checkArg_appends (what : String) (as : List ParamAttrs) (v : Val) :
    LogS Shp.rd (checkArg (H := GMem pk) what as v) := by
  intro s; unfold checkArg; have := checkAttrsAll_appends (w := w) (pk := pk); log_shape

@[semwalk]
theorem checkFinalize_appends (pr x) :
    LogS Shp.nil (checkFinalize (H := GMem pk) pr x) := by log_def checkFinalize
@[semwalk]
theorem finalizeInit_appends (i x) :
    LogS Shp.nil (finalizeInit (H := GMem pk) i x) := by log_def finalizeInit
@[semwalk]
theorem poisonInitializes_appends (pr) :
    LogS Shp.wr (poisonInitializes (H := GMem pk) pr) := by log_def poisonInitializes
@[semwalk]
theorem poisonArg_appends (n v) :
    LogS Shp.nil (poisonArg (H := GMem pk) n v) := by log_def poisonArg
@[semwalk]
theorem poisonParam_appends (a unwind x) :
    LogS Shp.nil (poisonParam (H := GMem pk) a unwind x) := by log_def poisonParam
@[semwalk]
theorem poisonRecorded_appends (i a unwind x) :
    LogS Shp.nil (poisonRecorded (H := GMem pk) i a unwind x) := by log_def poisonRecorded
@[semwalk]
theorem exitParams_appends (a0 a1 a2 a3 a4) :
    LogS Shp.nil (exitParams (H := GMem pk) a0 a1 a2 a3 a4) := by
  induction a3 generalizing a4 with
  | nil => log_def exitParams
  | cons a as ih => log_def exitParams
@[semwalk]
theorem freeCopy_appends (v) :
    LogS Shp.wr (freeCopy (H := GMem pk) v) := by log_def freeCopy
@[semwalk]
theorem poisonDead_appends (a unwind x) :
    LogS Shp.nil (poisonDead (H := GMem pk) a unwind x) := by log_def poisonDead
@[semwalk]
theorem argAtExit_appends (a unwind x) :
    LogS Shp.wr (argAtExit (H := GMem pk) a unwind x) := by log_def argAtExit
@[semwalk]
theorem enterActive_appends (m f) :
    LogS Shp.nil (enterActive (H := GMem pk) m f) := by log_def enterActive

theorem Module.func?_rets (m : Module) (f : FnId) :
    Rets (· ∈ m.funcs) (Module.func? (H := GMem pk) m f) := by
  unfold Module.func?
  split
  · rename_i fn h
    exact Rets.pure (Array.mem_of_getElem? h)
  · exact Rets.throw _

theorem Module.decl?_rets (m : Module) (d : DeclId) :
    Rets (· ∈ m.decls) (Module.decl? (H := GMem pk) m d) := by
  unfold Module.decl?
  split
  · rename_i dc h
    exact Rets.pure (Array.mem_of_getElem? h)
  · exact Rets.throw _

theorem Func.block?_rets (fn : Func) (l : Label) :
    Rets (· ∈ fn.blocks) (Func.block? (H := GMem pk) fn l) := by
  unfold Func.block?
  split
  · rename_i b h
    exact Rets.pure (Array.mem_of_getElem? h)
  · exact Rets.throw _

theorem Code.paramAttrs_rets (m : Module) (x : Code) :
    Rets (· ∈ m.paramCands) (Code.paramAttrs (H := GMem pk) m x) := by
  cases x with
  | fn f =>
    unfold Code.paramAttrs
    exact Rets.bind_of (Module.func?_rets m f) fun fn hfn => Rets.pure
      (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hfn, rfl⟩)))
  | decl d =>
    unfold Code.paramAttrs
    exact Rets.bind_of (Module.decl?_rets m d) fun dc hdc => Rets.pure
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨dc, Array.mem_toList_iff.mpr hdc, rfl⟩)))
  | block f l =>
    unfold Code.paramAttrs
    exact Rets.pure (List.mem_cons_self ..)

/-- **A callee's type is one the module declares**: a variadic one has one of the module's variadic
parameter counts (`Module.varargCounts`). -/
theorem codeTy_rets (m : Module) (x : Code) :
    Rets (fun fty : FnTy => fty.varargs = true → fty.params.length ∈ m.varargCounts)
      (codeTy (H := GMem pk) m x) := by
  cases x with
  | fn f =>
    unfold codeTy
    exact Rets.bind_of (Module.func?_rets m f) fun fn hfn => Rets.pure fun hv =>
      List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨fn, Array.mem_toList_iff.mpr hfn, by simp only [hv, ↓reduceIte]⟩)
  | decl d =>
    unfold codeTy
    exact Rets.bind_of (Module.decl?_rets m d) fun dc hdc => Rets.pure fun hv =>
      List.mem_append_right _ (List.mem_filterMap.mpr
        ⟨dc, Array.mem_toList_iff.mpr hdc, by simp only [hv, ↓reduceIte]⟩)
  | block f l =>
    unfold codeTy
    exact Rets.throw _

/-- **Entering a defined function reads, then writes**: its parameters' attribute checks read
liveness bytes (`checkAttrs`, through `liveOf`), its frame's push writes end bytes. -/
@[semwalk]
theorem initFn_appends (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    LogS Shp.sh (initFn (H := GMem pk) cfg m f args site) := by
  intro s
  unfold initFn
  refine LogAt.bind_rets (a := Shp.nil) (b := Shp.sh) (Module.func?_appends m f)
    (Module.func?_rets m f) (fun _ _ _ _ _ _ => ?_) (by decide) (by decide)
  log_shape

/-- **A variadic definition's entry** (`vaInit`): the note taken (no phase), the `byval` copies
read, `initFn`'s step, the layout recorded. -/
@[semwalk]
theorem vaTakeCall_appends : LogS Shp.nil (vaTakeCall (H := GMem pk)) := by log_def vaTakeCall
@[semwalk]
theorem vaPrep_appends (fn args ins) :
    LogS Shp.rd (vaPrep (H := GMem pk) fn args ins) := by log_def vaPrep
@[semwalk]
theorem vaInit_appends (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    LogS Shp.sh (vaInit (H := GMem pk) cfg m f args site) := by log_def vaInit
@[semwalk]
theorem init_appends (cfg : SemCfg) (m : Module) (c : CallTarget) :
    LogS Shp.sh (init (H := GMem pk) cfg m c) := by log_def init

/-! ### `IR/Sem/Step.lean` -/

@[semwalk]
theorem popFrame_appends :
    LogS Shp.wr (popFrame (H := GMem pk) ) := by log_def popFrame
@[semwalk]
theorem takeJump_appends (fn fr ρ visible pushed j) :
    LogS Shp.nil (takeJump (H := GMem pk) fn fr ρ visible pushed j) := by log_def takeJump
@[semwalk]
theorem codeTy_appends (m x) :
    LogS Shp.nil (codeTy (H := GMem pk) m x) := by log_def codeTy
@[semwalk]
theorem Callee.resolve_appends (m ρ fty callee) :
    LogS Shp.nil (Callee.resolve (H := GMem pk) m ρ fty callee) := by log_def Callee.resolve
@[semwalk]
theorem Code.paramAttrs_appends (m x) :
    LogS Shp.nil (Code.paramAttrs (H := GMem pk) m x) := by log_def Code.paramAttrs
@[semwalk]
theorem Code.retAttrs_appends (m x) :
    LogS Shp.nil (Code.retAttrs (H := GMem pk) m x) := by log_def Code.retAttrs
@[semwalk]
theorem CallTarget.retAttrs_appends (m t) :
    LogS Shp.nil (CallTarget.retAttrs (H := GMem pk) m t) := by log_def CallTarget.retAttrs

/-- **The check pass of a call's arguments reads** (`checkCallArgs`). -/
@[semwalk]
theorem checkCallArgs_appends (ρ : Env) (ps : List ParamAttrs) : ∀ (i : Nat) (args : List Arg),
    LogS Shp.rd (checkCallArgs (H := GMem pk) ρ ps i args)
  | i, [] => by log_def checkCallArgs
  | i, ⟨t, o, a⟩ :: as => by
    have ih := checkCallArgs_appends ρ ps (i + 1) as
    log_def checkCallArgs

/-- **The store-backs' write checks append nothing** (`checkStoreBacks`). -/
@[semwalk]
theorem checkStoreBacks_appends : ∀ xs : List ArgPre,
    LogS Shp.nil (checkStoreBacks (H := GMem pk) xs)
  | [] => by log_def checkStoreBacks
  | x :: xs => by
    have ih := checkStoreBacks_appends xs
    cases x <;> log_def checkStoreBacks

/-- **The refusals the checks left pending append nothing** (`raiseRefused`). -/
@[semwalk]
theorem raiseRefused_appends (pend : Option String) : ∀ xs : List ArgPre,
    LogS Shp.nil (raiseRefused (H := GMem pk) pend xs)
  | [] => by log_def raiseRefused
  | x :: xs => by
    have ih := raiseRefused_appends pend xs
    cases x <;> log_def raiseRefused

/-- **The charge of a call's copies and its release append nothing** (`chargeCopies`,
`releaseCopies`: the thread's stack). -/
@[semwalk]
theorem chargeCopies_appends (cfg : SemCfg) (n : Nat) :
    LogS Shp.nil (chargeCopies (H := GMem pk) cfg n) := by log_def chargeCopies
@[semwalk]
theorem releaseCopies_appends (n : Nat) :
    LogS Shp.nil (releaseCopies (H := GMem pk) n) := by log_def releaseCopies

/-- **The shape of what the write pass makes of what the check pass left** (`makeCopies`): a value
nothing, a `byval` copy its writes, a `writable` argument's store-back its read, then its write
(`gStoreBack`). -/
def ArgPre.shp : ArgPre → Shp
  | .val _ => Shp.nil
  | .copy .. => Shp.wr
  | .storeBack .. => Shp.sh
  | .refused _ => Shp.nil

/-- The shape of the write pass of `xs`, in turn. -/
def ArgPre.listShp : List ArgPre → Shp
  | [] => Shp.nil
  | x :: xs => x.shp.seq (listShp xs)

theorem ArgPre.listShp_cases : ∀ xs : List ArgPre, listShp xs = Shp.nil ∨ listShp xs = Shp.wr ∨
    listShp xs = Shp.sh ∨ listShp xs = Shp.top
  | [] => Or.inl rfl
  | x :: xs => by
    have hx : listShp (x :: xs) = x.shp.seq (listShp xs) := rfl
    rw [hx]
    rcases listShp_cases xs with h | h | h | h <;> rw [h] <;> cases x <;>
      (simp only [ArgPre.shp] <;> decide)

/-- **The write pass of a call's arguments** (`makeCopies`): the copies' writes, the store-backs'
reads, then writes, in turn (`ArgPre.listShp`). -/
@[semwalk]
theorem makeCopies_appends (pre : List ArgPre) :
    ∀ xs : List ArgPre, LogS (ArgPre.listShp xs) (makeCopies (H := GMem pk) pre xs)
  | [] => by log_def makeCopies
  | x :: xs => by
    have ih := makeCopies_appends pre xs
    show LogS (x.shp.seq (ArgPre.listShp xs)) _
    rcases ArgPre.listShp_cases xs with h | h | h | h <;> rw [h] at ih ⊢ <;>
      cases x <;> log_def makeCopies

theorem ArgPre.val_shp_le (v : Val) (as : List ParamAttrs) : (ArgPre.val v).shp ≤ argCls as :=
  nil_le_argCls as

theorem ArgPre.refused_shp_le (why : String) (as : List ParamAttrs) :
    (ArgPre.refused why).shp ≤ argCls as :=
  nil_le_argCls as

theorem argPre_shp_le (what : String) (as : List ParamAttrs) (v : Val) :
    (argPre what as v).shp ≤ argCls as := by
  unfold argPre
  split
  · split
    · exact nil_le_argCls as
    · exact nil_le_argCls as
  · exact nil_le_argCls as


/-- **What the check pass leaves for an argument is within its sources' shape** (`argCls`): a
`byval` copy only for a `byval` source; a store-back only for a `writable` one without `byval`. -/
theorem abiCheck_rets_cls (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Rets (fun x => x.shp ≤ argCls as) (abiCheck (H := GMem pk) what as need p) := by
  unfold abiCheck
  cases hfs : as.findSome? (·.byval) with
  | some t =>
    have hc : argCls as = Shp.wr := by
      unfold argCls; rw [findSome_byval_some hfs] <;> rfl
    have hl : ∀ n al bs pz src, (ArgPre.copy n al bs pz src).shp ≤ argCls as := fun _ _ _ _ _ => by
      rw [hc]; exact Shp.le_refl _
    repeat' (first
      | contradiction
      | exact Rets.pure (hl _ _ _ _ _)
      | exact Rets.pure (ArgPre.val_shp_le _ _)
      | exact Rets.pure (ArgPre.refused_shp_le _ _)
      | exact Rets.throw _
      | refine Rets.bind fun _ => ?_
      | dsimp only
      | split)
  | none =>
    cases hw : as.any (·.writable) with
    | true =>
      have hc : argCls as = Shp.sh := by
        unfold argCls; rw [findSome_byval_none hfs, hw] <;> rfl
      have hl : ∀ q n mask, (ArgPre.storeBack q n mask).shp ≤ argCls as := fun _ _ _ => by
        rw [hc]; exact Shp.le_refl _
      repeat' (first
        | contradiction
        | exact Rets.pure (hl _ _ _)
        | exact Rets.pure (ArgPre.val_shp_le _ _)
        | exact Rets.pure (ArgPre.refused_shp_le _ _)
        | exact Rets.throw _
        | refine Rets.bind fun _ => ?_
        | dsimp only
        | split)
    | false =>
      repeat' (first
        | contradiction
        | exact Rets.pure (ArgPre.val_shp_le _ _)
        | exact Rets.pure (ArgPre.refused_shp_le _ _)
        | exact Rets.throw _
        | refine Rets.bind fun _ => ?_
        | dsimp only
        | split)

theorem checkArg_rets_cls (what : String) (as : List ParamAttrs) (v : Val) :
    Rets (fun x => x.shp ≤ argCls as) (checkArg (H := GMem pk) what as v) := by
  unfold checkArg checkAbi
  refine Rets.bind fun v' => ?_
  split
  · split
    · split
      · exact abiCheck_rets_cls what as _ _
      · exact Rets.pure (ArgPre.val_shp_le _ as)
    · exact Rets.pure (argPre_shp_le _ as _)
  · exact Rets.pure (argPre_shp_le _ as _)

/-- **The check pass of a call's arguments leaves a write pass within their shape** (`argsShp`). -/
theorem checkCallArgs_rets_cls (ρ : Env) (ps : List ParamAttrs) : ∀ (i : Nat) (args : List Arg),
    Rets (fun xs => ArgPre.listShp xs ≤ argsShp ps i args) (checkCallArgs (H := GMem pk) ρ ps i args)
  | _, [] => by unfold checkCallArgs; exact Rets.pure (Shp.le_refl _)
  | i, ⟨t, o, a⟩ :: as => by
    unfold checkCallArgs
    refine Rets.bind fun v => Rets.bind_of (checkArg_rets_cls _ _ _) fun x hx =>
      Rets.bind_of (checkCallArgs_rets_cls ρ ps (i + 1) as) fun xs hxs => Rets.pure ?_
    exact Shp.seq_le_seq hx hxs (argsShp_mono ps (i + 1) as)

/-- **A call's arguments have a step's shape** (`evalCallArgs`) when their write pass has it
(`argsShp`): the check pass's reads, then the write pass's copies and store-backs. Not registered:
`beginCall_appends` states it, or the read-only shape of an intrinsic's arguments
(`evalCallArgs_appends_plain`), as a hypothesis. -/
theorem evalCallArgs_appends (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (args : List Arg) (h : argsShp ps i args ≤ Shp.sh) {pend : Option String} :
    LogS Shp.sh (evalCallArgs (H := GMem pk) cfg n ρ ps i args pend) := by
  intro s
  unfold evalCallArgs
  refine LogAt.bind_rets (a := Shp.rd) (b := Shp.sh)
    (Q := fun pre => ArgPre.listShp pre ≤ argsShp ps i args) (checkCallArgs_appends ρ ps i args)
    (checkCallArgs_rets_cls ρ ps i args) (fun _ _ pre _ _ hq => ?_) (by decide) (by decide)
  have hpre : ArgPre.listShp pre ≤ Shp.sh := Shp.le_trans hq h
  have hM := makeCopies_appends (w := w) (pk := pk) pre pre
  log_shape

/-- What the check pass leaves for an argument without `byval` and `writable` sources: its value,
or a refusal (a pointer without provenance asked for bytes). -/
def ArgPre.isVal : ArgPre → Prop
  | .val _ => True
  | .refused _ => True
  | _ => False

theorem argPre_isVal (what : String) (as : List ParamAttrs) (v : Val) :
    ArgPre.isVal (argPre what as v) := by
  unfold argPre
  split
  · split <;> trivial
  · trivial

theorem abiCheck_rets_val {what : String} {as : List ParamAttrs} {need : Nat} {p : Ptr}
    (hb : ∀ a ∈ as, a.byval = none ∧ a.writable = false) :
    Rets ArgPre.isVal (abiCheck (H := GMem pk) what as need p) := by
  have hfs : as.findSome? (·.byval) = none :=
    List.findSome?_eq_none_iff.mpr fun a h => by simp [(hb a h).1]
  have hw : as.any (·.writable) = false :=
    List.any_eq_false.mpr fun a h => by simp [(hb a h).2]
  unfold abiCheck
  dsimp only
  rw [hfs]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  repeat' (first
    | exact Rets.pure trivial
    | exact Rets.throw _
    | refine Rets.bind fun _ => ?_
    | split)

theorem checkArg_rets_val {what : String} {as : List ParamAttrs} {v : Val}
    (hb : ∀ a ∈ as, a.byval = none ∧ a.writable = false) :
    Rets ArgPre.isVal (checkArg (H := GMem pk) what as v) := by
  unfold checkArg checkAbi
  refine Rets.bind fun v' => ?_
  split
  · split
    · split
      · exact abiCheck_rets_val hb
      · exact Rets.pure trivial
    · exact Rets.pure (argPre_isVal _ _ _)
  · exact Rets.pure (argPre_isVal _ _ _)

theorem checkCallArgs_rets_val (ρ : Env) (ps : List ParamAttrs)
    (hps : ∀ j, (ps.getD j {}).byval = none ∧ (ps.getD j {}).writable = false) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false) →
      Rets (fun xs => ∀ x ∈ xs, ArgPre.isVal x) (checkCallArgs (H := GMem pk) ρ ps i args)
  | _, [], _ => by unfold checkCallArgs; exact Rets.pure fun _ h => by cases h
  | i, ⟨t, o, a⟩ :: as, ha => by
    unfold checkCallArgs
    refine Rets.bind fun v => Rets.bind_of (checkArg_rets_val ?_) fun x hx =>
      Rets.bind_of (checkCallArgs_rets_val ρ ps hps (i + 1) as
        fun b hb => ha b (List.mem_cons_of_mem _ hb)) fun xs hxs => Rets.pure ?_
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ha _ (List.mem_cons_self ..)
      · exact hps i
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hxs y hy

theorem makeCopies_appends_val (pre : List ArgPre) : ∀ xs : List ArgPre,
    (∀ x ∈ xs, ArgPre.isVal x) → LogS Shp.nil (makeCopies (H := GMem pk) pre xs)
  | [], _ => by log_def makeCopies
  | .val _ :: xs, h => by
    intro s
    unfold makeCopies
    exact LogAt.bind (a := Shp.nil) (b := Shp.nil)
      (makeCopies_appends_val pre xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) s)
      (fun _ _ _ _ _ => LogAt.pure _ (Shp.le_refl _)) (Shp.seq_nil_le _) (Shp.le_refl _)
  | .copy .. :: _, h => (h _ (List.mem_cons_self ..)).elim
  | .storeBack .. :: _, h => (h _ (List.mem_cons_self ..)).elim
  | .refused _ :: _, _ => by log_def makeCopies

/-- **The arguments of a call without `byval` and `writable` sources only read**: no copy, no
store-back (an intrinsic's, `beginCall`). -/
theorem evalCallArgs_appends_plain (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs)
    (hps : ∀ j, (ps.getD j {}).byval = none ∧ (ps.getD j {}).writable = false) (i : Nat)
    (args : List Arg) (ha : ∀ a ∈ args, a.attrs.byval = none ∧ a.attrs.writable = false)
    {pend : Option String} :
    LogS Shp.rd (evalCallArgs (H := GMem pk) cfg n ρ ps i args pend) := by
  intro s
  unfold evalCallArgs
  refine LogAt.bind (a := Shp.rd) (b := Shp.nil) (checkCallArgs_appends ρ ps i args s)
    (fun o l xs s₁ hr => ?_) (by decide) (by decide)
  have hv := checkCallArgs_rets_val ρ ps hps i args ha o s l xs s₁ hr
  exact LogAt.bind (a := Shp.nil) (b := Shp.nil) (checkStoreBacks_appends xs s₁)
    (fun _ _ _ s₂ _ => LogAt.bind (a := Shp.nil) (b := Shp.nil) (raiseRefused_appends pend xs s₂)
      (fun _ _ _ s₃ _ => LogAt.bind (a := Shp.nil) (b := Shp.nil) (chargeCopies_appends cfg n s₃)
        (fun _ _ _ s₄ _ => makeCopies_appends_val xs xs hv s₄) (by decide) (by decide))
      (by decide) (by decide))
    (by decide) (by decide)

/-- **A call's argument ends write** (`argAtExit`: a `byval` copy freed). Not registered: its
caller (`callResult`) picks it or the plain form (`checkReturnedArgs_appends_nowrite`). -/
theorem checkReturnedArgs_appends (a0 a1 a2 a3) :
    LogS Shp.wr (checkReturnedArgs (H := GMem pk) a0 a1 a2 a3) := by
  induction a2 generalizing a3 with
  | nil => log_def checkReturnedArgs
  | cons a as ih => cases a3 <;> log_def checkReturnedArgs

/-- **A call's argument ends append nothing** when it passes no `byval` argument (`exitWrites`): a
`dead_on_return` argument's poison is `unsupported` over the guessing heap. -/
theorem checkReturnedArgs_appends_nowrite (ret : Ty) (v : Val) :
    ∀ (args : List Arg) (xs : List Val), exitWrites args = false →
      LogS Shp.nil (checkReturnedArgs (H := GMem pk) ret v args xs)
  | [], xs, _ => by cases xs <;> log_def checkReturnedArgs
  | _ :: _, [], _ => by log_def checkReturnedArgs
  | ⟨t, o, a⟩ :: as, x :: xs, h => by
    simp only [exitWrites, List.any_cons, Bool.or_eq_false_iff] at h
    have ih := checkReturnedArgs_appends_nowrite ret v as xs h.2
    intro s; unfold checkReturnedArgs
    simp only [argAtExit, h.1, Bool.false_eq_true, ↓reduceIte]
    log_shape
@[semwalk]
theorem unwindArgs_appends (a0 a1) : LogS Shp.nil (unwindArgs (H := GMem pk) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => log_def unwindArgs
  | cons a as ih => cases a1 <;> log_def unwindArgs
@[semwalk]
theorem unwindCopies_appends (a0 a1) : LogS Shp.wr (unwindCopies (H := GMem pk) a0 a1) := by
  induction a0 generalizing a1 with
  | nil => log_def unwindCopies
  | cons a as ih => cases a1 <;> log_def unwindCopies

/-- **A call's return writes, then reads nothing** when its result asks no `dereferenceable` bytes
(`resReads`): the copies freed, the result's checks plain. -/
theorem callResult_appends_noread (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (h : resReads [callee, c.retAttrs] = false) (late : CalleeLate := {}) :
    LogS Shp.wr (callResult (H := GMem pk) c callee args v late) := by
  intro s; unfold callResult
  have := checkReturnedArgs_appends (w := w) (pk := pk)
  have := checkAttrsAll_appends_noread (w := w) (pk := pk) "call result" [callee, c.retAttrs]
    c.md v h (pend := false)
  log_shape

/-- **A call's return reads, and writes nothing** when it passes no `byval` argument
(`exitWrites`): the result's checks read its liveness bytes (`liveOf`). -/
theorem callResult_appends_nowrite (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (h : exitWrites c.args = false) (late : CalleeLate := {}) :
    LogS Shp.rd (callResult (H := GMem pk) c callee args v late) := by
  intro s; unfold callResult
  have := checkReturnedArgs_appends_nowrite (w := w) (pk := pk) c.fty.ret v c.args args h
  have := checkAttrsAll_appends (w := w) (pk := pk)
  log_shape
@[semwalk]
theorem hideByval_appends (fn ρ h) :
    LogS Shp.nil (hideByval (H := GMem pk) fn ρ h) := by log_def hideByval
@[semwalk]
theorem markNoModRef_appends (h) :
    LogS Shp.nil (markNoModRef (H := GMem pk) h) := by log_def markNoModRef
@[semwalk]
theorem hideFrame_appends (fn ρ h) :
    LogS Shp.nil (hideFrame (H := GMem pk) fn ρ h) := by log_def hideFrame

theorem callArgsOk_intrinsic {m : Module} {c : Call} {i : Intrinsic} (hc : callArgsOk m c = true)
    (hi : c.callee = .intrinsic i) : resReads [{}, c.retAttrs] = false := by
  unfold callArgsOk at hc
  rw [hi] at hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact hc.1.2

/-- An intrinsic call of a module with the shape has no call-site `writable` or `byval` argument
(`callArgsOk`). -/
theorem callArgsOk_intrinsicWrite {m : Module} {c : Call} {i : Intrinsic}
    (hc : callArgsOk m c = true) (hi : c.callee = .intrinsic i) :
    c.intrinsicWriteRefusal? = none := by
  unfold callArgsOk at hc
  rw [hi] at hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  exact hc.1.1

/-- `byvalSiteAligns` changes no argument's shape: it changes `align`s only. -/
theorem argsShp_byvalSiteAligns (site ps : List ParamAttrs) : ∀ (i : Nat) (args : List Arg),
    argsShp (byvalSiteAligns site ps) i args = argsShp ps i args
  | _, [] => rfl
  | i, a :: as => by
    obtain ⟨al, h⟩ := byvalSiteAligns_getD site ps i
    show (argCls [a.attrs, (byvalSiteAligns site ps).getD i {}]).seq
        (argsShp (byvalSiteAligns site ps) (i + 1) as) =
      (argCls [a.attrs, ps.getD i {}]).seq (argsShp ps (i + 1) as)
    rw [h, argsShp_byvalSiteAligns site ps (i + 1) as]
    rfl

theorem callArgsOk_other {m : Module} {c : Call} (hc : callArgsOk m c = true)
    (hi : ∀ i, c.callee ≠ .intrinsic i) : ∀ ps ∈ m.paramCands,
      argsShp ps 0 c.args ≤ Shp.sh ∧
        ∀ n ∈ m.varargCounts, argsShp (varargSources n ps c.args) 0 c.args ≤ Shp.sh := by
  unfold callArgsOk at hc
  split at hc
  · rename_i i' hi'; exact absurd hi' (hi i')
  · simp only [Bool.and_eq_true] at hc
    intro ps hps
    have h := List.all_eq_true.mp hc.1 ps hps
    simp only [Bool.and_eq_true] at h
    exact ⟨Shp.le_of_ble h.1, fun n hn => Shp.le_of_ble (List.all_eq_true.mp h.2 n hn)⟩

/-- A `tail` `va_start`'s tag check (`vaTailTag`): reads between a hide and a reveal. -/
@[semwalk]
theorem vaTailTag_appends (fn ρ tl i args) :
    LogS Shp.rd (vaTailTag (H := GMem pk) fn ρ tl i args) := by log_def vaTailTag

/-- A call's note of a variadic definition's extra arguments (`vaNoteCall`): no phase. -/
@[semwalk]
theorem vaNoteCall_appends (fty code args) :
    LogS Shp.nil (vaNoteCall (H := GMem pk) fty code args) := by log_def vaNoteCall

/-- **Beginning a call appends a step's shape**: an intrinsic's arguments reads (`callArgsOk`: no
`byval` or `writable` one), its own operations a step's shape and its result writes (`callArgsOk`:
no `dereferenceable` bytes asked); any other call's arguments a step's shape
(`evalCallArgs_appends`). -/
@[semwalk]
theorem beginCall_appends (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (hc : callArgsOk m c = true) : LogS Shp.sh (beginCall (H := GMem pk) cfg m fn ρ c) := by
  intro s
  unfold beginCall
  cases hcal : c.callee with
  | intrinsic i =>
    have hRR := callArgsOk_intrinsic hc hcal
    have hC : ∀ args v, LogS Shp.wr (callResult (H := GMem pk) c {} args v) :=
      fun args v => callResult_appends_noread c {} args v hRR
    (try dsimp only)
    have hg := Call.intrinsicWriteRefusal?_none (callArgsOk_intrinsicWrite hc hcal)
    have hplain : ∀ a ∈ c.args, a.attrs.byval = none ∧ a.attrs.writable = false := fun a ha => by
      have h := List.any_eq_false.mp hg a ha
      cases hb : a.attrs.byval <;> cases hw : a.attrs.writable <;> simp_all
    have hE : ∀ pend, LogS Shp.rd (evalCallArgs (H := GMem pk) cfg 0 ρ [] 0 c.args pend) :=
      fun _ => evalCallArgs_appends_plain cfg 0 ρ [] (fun _ => ⟨rfl, rfl⟩) 0 c.args hplain
    log_shape
  | _ =>
    have hB := callArgsOk_other hc (fun i h => by rw [hcal] at h; cases h)
    have hT := codeTy_rets (pk := pk) m
    have hP := Code.paramAttrs_rets (pk := pk) m
    have hE : ∀ (fty : FnTy) (ps : List ParamAttrs), ps ∈ m.paramCands →
        (fty.varargs = true → fty.params.length ∈ m.varargCounts) → ∀ (b : Bool) n pend,
        LogS Shp.sh (evalCallArgs (H := GMem pk) cfg n ρ
          (if b = true then byvalSiteAligns (c.args.map (·.attrs))
              (if fty.varargs then varargSources fty.params.length ps c.args else ps)
            else if fty.varargs then varargSources fty.params.length ps c.args else ps)
          0 c.args pend) :=
      fun fty ps hps hv b n _ => evalCallArgs_appends cfg n ρ _ 0 c.args (by
        have h0 : argsShp (if fty.varargs then varargSources fty.params.length ps c.args else ps) 0
            c.args ≤ Shp.sh := by
          cases hva : fty.varargs
          · exact (hB ps hps).1
          · exact (hB ps hps).2 _ (hv hva)
        split
        · rw [argsShp_byvalSiteAligns]; exact h0
        · exact h0)
    log_shape

@[semwalk]
theorem vaExit_appends (fn) : LogS Shp.nil (vaExit (H := GMem pk) fn) := by log_def vaExit
@[semwalk]
theorem allocaStep_appends (cfg ρ static startsDead t cw count align) :
    LogS Shp.nil (allocaStep (H := GMem pk) cfg ρ static startsDead t cw count align) := by
      log_def allocaStep
@[semwalk]
theorem syncCheck_appends (a) :
    LogS Shp.nil (syncCheck (H := GMem pk) a) := by log_def syncCheck
@[semwalk]
theorem nosyncLate_appends (m i) :
    LogS Shp.nil (nosyncLate (H := GMem pk) m i) := by log_def nosyncLate
@[semwalk]
theorem checkInstEffect_appends (ρ x) :
    LogS Shp.nil (checkInstEffect (H := GMem pk) ρ x) := by log_def checkInstEffect
@[semwalk]
theorem checkCasWrite_appends (ρ x v) :
    LogS Shp.nil (checkCasWrite (H := GMem pk) ρ x v) := by log_def checkCasWrite
@[semwalk]
theorem leave_appends (fn ρ r) :
    LogS Shp.wr (leave (H := GMem pk) fn ρ r) := by log_def leave

/-- **A step of a defined function appends a step's shape** in a module whose calls have the
shape (`ModOk`): one instruction's request, or a call's arguments. -/
@[semwalk]
theorem fnStep_appends (cfg : SemCfg) (m : Module) (fr : FnFrame) (hm : ModOk m) :
    LogS Shp.sh (fnStep (H := GMem pk) cfg m fr) := by
  intro s
  unfold fnStep
  refine LogAt.bind_rets (a := Shp.nil) (b := Shp.sh) (Module.func?_appends m fr.fn)
    (Module.func?_rets m fr.fn) (fun _ _ fn s₁ _ hfn => ?_) (by decide) (by decide)
  refine LogAt.bind_rets (a := Shp.nil) (b := Shp.sh) (Func.block?_appends fn fr.blk)
    (Func.block?_rets fn fr.blk) (fun _ _ b s₂ _ hb => ?_) (by decide) (by decide)
  have hcall := hm.call fn hfn b hb
  have hinv := hm.invoke fn hfn b hb
  dsimp only
  split
  · rename_i c hci
    have := hcall c (List.mem_of_getElem? hci)
    log_shape
  · log_shape
  · log_shape
  · split <;> (try have := hinv _ _ _ ‹_›) <;> log_shape

@[semwalk]
theorem padFor_appends (m fn k e) :
    LogS Shp.sh (padFor (H := GMem pk) m fn k e) := by log_def padFor

/-- **A suspended frame whose return reads before it writes** (`callResult`): its
pending call frees no `byval` copy, or its result asks no `dereferenceable` bytes of the callee's
or the site's return attributes. Every frame a call of a module `ModOk` admits suspends is one
(`callArgsOk`, `callResOk`; `fnStep_susp`). -/
def FrameOk (fr : FnFrame) : Prop :=
  exitWrites fr.site.args = false ∨ resReads [fr.calleeRet, fr.site.retAttrs] = false

/-- Every suspended function frame of a stack is one `FrameOk` admits. -/
def StOk (st : List CallFrame) : Prop := ∀ fr, CallFrame.fn fr ∈ st → FrameOk fr

/-- The machine states whose suspended frames `FrameOk` admits. -/
def MsOk : MState CallTarget CallFrame Ret → Prop
  | .call _ st => StOk st
  | .exec _ st => StOk st
  | .ret _ st => StOk st

theorem StOk.tail {f : CallFrame} {st : List CallFrame} (h : StOk (f :: st)) : StOk st :=
  fun fr hfr => h fr (List.mem_cons_of_mem _ hfr)

theorem StOk.nil : StOk [] := fun _ h => nomatch h

theorem StOk.rootStack : StOk rootStack := by
  intro fr h
  try unfold rootStack at h
  cases h with
  | tail _ h => cases h

/-- **A suspended frame's resumption appends a step's shape**, for a frame `FrameOk` admits: its
call's result check, or the landing pad's entry. -/
theorem fnResume_appends (m : Module) (fr : FnFrame) (r : Ret) (hf : FrameOk fr) :
    LogS Shp.sh (fnResume (H := GMem pk) m fr r) := by
  intro s
  rcases hf with hw | hr
  · have hC : ∀ v, LogS Shp.rd (callResult (H := GMem pk) fr.site fr.calleeRet fr.callArgs v
        fr.calleeLate) :=
      fun v => callResult_appends_nowrite _ _ _ v hw fr.calleeLate
    rcases argCls_cases [fr.calleeRet, fr.site.retAttrs] with hc | hc | hc <;>
      (unfold fnResume; log_shape)
  · have hC : ∀ v, LogS Shp.wr (callResult (H := GMem pk) fr.site fr.calleeRet fr.callArgs v
        fr.calleeLate) :=
      fun v => callResult_appends_noread _ _ _ v hr fr.calleeLate
    rcases argCls_cases [fr.calleeRet, fr.site.retAttrs] with hc | hc | hc <;>
      (unfold fnResume; log_shape)

/-! ### `IR/Sem/Libc.lean` -/

@[semwalk]
theorem Libc.natArg_appends (w v) :
    LogS Shp.nil (Libc.natArg (H := GMem pk) w v) := by log_def Libc.natArg
@[semwalk]
theorem Libc.allocSucceeds_appends :
    LogS Shp.nil (Libc.allocSucceeds (H := GMem pk) ) := by log_def Libc.allocSucceeds
@[semwalk]
theorem Libc.heapFits_appends (cfg size freed) :
    LogS Shp.nil (Libc.heapFits (H := GMem pk) cfg size freed) := by log_def Libc.heapFits
@[semwalk]
theorem Libc.bulkGuard_appends (cfg what n) :
    LogS Shp.nil (Libc.bulkGuard (H := GMem pk) cfg what n) := by log_def Libc.bulkGuard
@[semwalk]
theorem Libc.allocOk_appends (cfg size freed) :
    LogS Shp.nil (Libc.allocOk (H := GMem pk) cfg size freed) := by log_def Libc.allocOk
@[semwalk]
theorem Libc.heapAlloc_appends (cfg fam size) :
    LogS Shp.rd (Libc.heapAlloc (H := GMem pk) cfg fam size) := by log_def Libc.heapAlloc
@[semwalk]
theorem Libc.newAlloc_appends (cfg fam size) :
    LogS Shp.rd (Libc.newAlloc (H := GMem pk) cfg fam size) := by log_def Libc.newAlloc
@[semwalk]
theorem Libc.cArea_appends (p n acc) :
    LogS Shp.rd (Libc.cArea (H := GMem pk) p n acc) := by log_def Libc.cArea
@[semwalk]
theorem Libc.cStr_appends (p max defer) :
    LogS Shp.nil (Libc.cStr (H := GMem pk) p max defer) := by log_def Libc.cStr
/-! #### S36: the POSIX entry, output through descriptors 1 and 2 -/

/-- Where output on a descriptor goes (`Libc.outTarget`): the OS state, on the main thread. -/
@[semwalk]
theorem Libc.outTarget_appends (fd) :
    LogS Shp.nil (Libc.outTarget (H := GMem pk) fd) := by log_def Libc.outTarget
/-- Output to its target (`Libc.emitTo`): an event at most. -/
@[semwalk]
theorem Libc.emitTo_appends (to out) :
    LogS Shp.nil (Libc.emitTo (H := GMem pk) to out) := by log_def Libc.emitTo

/-! #### End of S36's output block -/

@[semwalk]
theorem Libc.write_appends (out to) :
    LogS Shp.nil (Libc.write (H := GMem pk) out to) := by log_def Libc.write
@[semwalk]
theorem Libc.writeOrFail_appends (out fd) :
    LogS Shp.nil (Libc.writeOrFail (H := GMem pk) out fd) := by log_def Libc.writeOrFail
@[semwalk]
theorem Libc.outEnd?_appends (e) :
    LogS Shp.nil (Libc.outEnd? (H := GMem pk) e) := by log_def Libc.outEnd?
@[semwalk]
theorem checkArgs_appends (what f params args) :
    LogS Shp.rd (checkArgs (H := GMem pk) what f params args) := by log_def checkArgs
@[semwalk]
theorem Libc.prelude_appends (f e dc) :
    LogS Shp.rd (Libc.prelude (H := GMem pk) f e dc) := by log_def Libc.prelude
@[semwalk]
theorem Libc.freeGuard_appends (dc pa p fam size frees noreturn) :
    LogS Shp.rd (Libc.freeGuard (H := GMem pk) dc pa p fam size frees noreturn) := by log_def Libc.freeGuard
@[semwalk]
theorem Libc.freeChecked_appends (dc fam p noreturn) :
    LogS Shp.sh (Libc.freeChecked (H := GMem pk) dc fam p noreturn) := by log_def Libc.freeChecked
@[semwalk]
theorem Libc.deleteChecked_appends (dc fam p size noreturn) :
    LogS Shp.sh (Libc.deleteChecked (H := GMem pk) dc fam p size noreturn) := by log_def Libc.deleteChecked
@[semwalk]
theorem Libc.errnoStore_appends (code) :
    LogS Shp.wr (Libc.errnoStore (H := GMem pk) code) := by log_def Libc.errnoStore
@[semwalk]
theorem Libc.errnoSet_appends (e dc failed code) :
    LogS Shp.wr (Libc.errnoSet (H := GMem pk) e dc failed code) := by log_def Libc.errnoSet
@[semwalk]
theorem Libc.execErrno_appends (args) :
    LogS Shp.nil (Libc.execErrno (H := GMem pk) args) := by log_def Libc.execErrno
@[semwalk]
theorem Libc.execAlloc_appends (cfg f e dc args) :
    LogS Shp.sh (Libc.execAlloc (H := GMem pk) cfg f e dc args) := by log_def Libc.execAlloc
@[semwalk]
theorem Libc.execEnd_appends (f args) :
    LogS Shp.sh (Libc.execEnd (H := GMem pk) f args) := by log_def Libc.execEnd
@[semwalk]
theorem Libc.execStdio_appends (cfg f e dc args) :
    LogS Shp.sh (Libc.execStdio (H := GMem pk) cfg f e dc args) := by
  intro s; unfold Libc.execStdio; simp only [wholeMem_gmem]; log_shape
@[semwalk]
theorem Libc.barCheck_appends (p n) :
    LogS Shp.rd (Libc.barCheck (H := GMem pk) p n) := by log_def Libc.barCheck
@[semwalk]
theorem Libc.scan_appends (stop q q₂ fuel i) :
    LogS Shp.rd (Libc.scan (H := GMem pk) stop q q₂ fuel i) := by
  induction fuel generalizing i with
  | zero => log_def Libc.scan
  | succ n ih => log_def Libc.scan
@[semwalk]
theorem Libc.areaBytes_appends (q n ur pz) :
    LogS Shp.rd (Libc.areaBytes (H := GMem pk) q n ur pz) := by log_def Libc.areaBytes
@[semwalk]
theorem Libc.readArea_appends (cfg what p n) :
    LogS Shp.rd (Libc.readArea (H := GMem pk) cfg what p n) := by log_def Libc.readArea
@[semwalk]
theorem Libc.derefFirst_appends (a b na nb) :
    LogS Shp.rd (Libc.derefFirst (H := GMem pk) a b na nb) := by log_def Libc.derefFirst
@[semwalk]
theorem Libc.readPair_appends (cfg what a b n) :
    LogS Shp.rd (Libc.readPair (H := GMem pk) cfg what a b n) := by log_def Libc.readPair
@[semwalk]
theorem Libc.readStr_appends (p) :
    LogS Shp.rd (Libc.readStr (H := GMem pk) p) := by log_def Libc.readStr
@[semwalk]
theorem Libc.readStrPair_appends (a b) :
    LogS Shp.rd (Libc.readStrPair (H := GMem pk) a b) := by log_def Libc.readStrPair
@[semwalk]
theorem Libc.execStrRead_appends (cfg op args) :
    LogS Shp.sh (Libc.execStrRead (H := GMem pk) cfg op args) := by log_def Libc.execStrRead
@[semwalk]
theorem Libc.loadPtr_appends (q) :
    LogS Shp.rd (Libc.loadPtr (H := GMem pk) q) := by log_def Libc.loadPtr
@[semwalk]
theorem Libc.envFind_appends (name a fuel i) :
    LogS Shp.rd (Libc.envFind (H := GMem pk) name a fuel i) := by
  induction fuel generalizing i with
  | zero => log_def Libc.envFind
  | succ n ih => log_def Libc.envFind
@[semwalk]
theorem Libc.execEnv_appends (m op args) :
    LogS Shp.sh (Libc.execEnv (H := GMem pk) m op args) := by log_def Libc.execEnv
@[semwalk]
theorem Libc.overlapUB_appends (what d nd s ns) :
    LogS Shp.nil (Libc.overlapUB (H := GMem pk) what d nd s ns) := by log_def Libc.overlapUB
@[semwalk]
theorem Libc.readStrN_appends (p n) :
    LogS Shp.rd (Libc.readStrN (H := GMem pk) p n) := by log_def Libc.readStrN
@[semwalk]
theorem Libc.copyArea_appends (cfg what dst src n) :
    LogS Shp.sh (Libc.copyArea (H := GMem pk) cfg what dst src n) := by log_def Libc.copyArea
@[semwalk]
theorem Libc.copyNew_appends (cfg what dst src n) :
    LogS Shp.sh (Libc.copyNew (H := GMem pk) cfg what dst src n) := by log_def Libc.copyNew
@[semwalk]
theorem Libc.storeBytes_appends (d bs) :
    LogS Shp.sh (Libc.storeBytes (H := GMem pk) d bs) := by log_def Libc.storeBytes
@[semwalk]
theorem Libc.putStr_appends (cfg what dst src bs m rd) :
    LogS Shp.sh (Libc.putStr (H := GMem pk) cfg what dst src bs m rd) := by log_def Libc.putStr
@[semwalk]
theorem Libc.dupOut_appends (cfg e dc what src sq bs m rd) :
    LogS Shp.sh (Libc.dupOut (H := GMem pk) cfg e dc what src sq bs m rd) := by log_def Libc.dupOut
@[semwalk]
theorem Libc.execStrWrite_appends (cfg op e dc args) :
    LogS Shp.sh (Libc.execStrWrite (H := GMem pk) cfg op e dc args) := by log_def Libc.execStrWrite
@[semwalk]
theorem Libc.execString_appends (cfg f args) :
    LogS Shp.sh (Libc.execString (H := GMem pk) cfg f args) := by log_def Libc.execString
@[semwalk]
theorem Libc.execMath_appends (cfg op t args) :
    LogS Shp.sh (Libc.execMath (H := GMem pk) cfg op t args) := by log_def Libc.execMath

/-! ### `IR/Sem/Sys/Ops.lean`: the OS library's instance, one section

A section reads the caller's bytes before it stores any (`Shp.sh`); a call runs one section per
step (`Sys.runSection`), so its entry (`Sys.exec`) and each resumption (`Sys.resume`) have that
shape. -/

/-- The caller's bytes read (`Sys.copyIn`): a library read. -/
@[semwalk]
theorem Sys.copyIn_appends (cfg : SemCfg) (p : Val) (n : Nat) :
    LogS Shp.rd (Sys.copyIn (H := GMem pk) cfg p n) := by log_def Sys.copyIn
/-- The bytes stored for the caller (`Sys.copyOut`): the area's checks, then one store. -/
@[semwalk]
theorem Sys.copyOut_appends (cfg : SemCfg) (p : Val) (bs : List UInt8) :
    LogS Shp.sh (Sys.copyOut (H := GMem pk) cfg p bs) := by log_def Sys.copyOut
/-- **A kernel critical section run through the instance** (`OSOps.run` over `Sys.osOps`): its
copy-in reads before its copy-out stores, the rest OS requests, answers and events. -/
@[semwalk]
theorem Sys.osRun_appends (cfg : SemCfg) {A R : Type} (sp : OS.Spec PosixExt A Val R) (a : A) :
    LogS Shp.sh ((Sys.osOps (H := GMem pk) cfg).run sp a) := by
  intro s
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll Sys.osOps
  dsimp only
  log_shape
/-- One section of a call (`Sys.runSection`): one section's shape. -/
@[semwalk]
theorem Sys.runSection_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.runSection (H := GMem pk) cfg c) := by log_def Sys.runSection
/-- **A system call through the kernel's table** (`Sys.exec`): the start, then one section. -/
@[semwalk]
theorem Sys.exec_appends (cfg : SemCfg) (pointer : Nat → Val) (n : Nat) (args : List Nat) :
    LogS Shp.sh (Sys.exec (H := GMem pk) cfg pointer n args) := by log_def Sys.exec
/-- **A call that goes on in a later step** (`Sys.resume`): the gate, then one section. -/
@[semwalk]
theorem Sys.resume_appends (cfg : SemCfg) (c : OS.Linux.Call Val) :
    LogS Shp.sh (Sys.resume (H := GMem pk) cfg c) := by log_def Sys.resume

/-! #### S36: the POSIX entry (`IR/Sem/Sys/Posix.lean`) -/

/-- An argument as a number (`Sys.posixNat`). -/
@[semwalk]
theorem Sys.posixNat_appends (args w i) :
    LogS Shp.nil (Sys.posixNat (H := GMem pk) args w i) := by log_def Sys.posixNat
/-- The argument words of a POSIX entry (`Sys.posixWords`). -/
@[semwalk]
theorem Sys.posixWords_appends (op args) :
    LogS Shp.nil (Sys.posixWords (H := GMem pk) op args) := by log_def Sys.posixWords
/-- R2, a buffer valid for its declared length (`Sys.checkBuffer`): checks only. -/
@[semwalk]
theorem Sys.checkBuffer_appends (op dc args) :
    LogS Shp.rd (Sys.checkBuffer (H := GMem pk) op dc args) := by log_def Sys.checkBuffer
/-- What a POSIX entry does after a section (`Sys.posixFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.posixFinish_appends (op e dc r) :
    LogS Shp.wr (Sys.posixFinish (H := GMem pk) op e dc r) := by log_def Sys.posixFinish
/-- **A POSIX entry** (`Sys.execPosix`): R2, one section, then `errno`. -/
@[semwalk]
theorem Sys.execPosix_appends (cfg op e dc args) :
    LogS Shp.sh (Sys.execPosix (H := GMem pk) cfg op e dc args) := by log_def Sys.execPosix

/-! #### End of S36's POSIX block -/

/-! #### `syscall()` (`IR/Sem/Sys/Posix.lean`) -/

/-- `syscall()`'s first step (`Sys.syscallStart`): its checks, then the raw entry's section. -/
@[semwalk]
theorem Sys.syscallStart_appends (cfg tys args) :
    LogS Shp.sh (Sys.syscallStart (H := GMem pk) cfg tys args) := by log_def Sys.syscallStart
/-- What `syscall()` does after a section (`Sys.syscallFinish`): `errno` at most. -/
@[semwalk]
theorem Sys.syscallFinish_appends (e dc r) :
    LogS Shp.wr (Sys.syscallFinish (H := GMem pk) e dc r) := by log_def Sys.syscallFinish
/-- **`syscall()`** (`Sys.execSyscall`): one section, then `errno`. -/
@[semwalk]
theorem Sys.execSyscall_appends (cfg e dc args) :
    LogS Shp.sh (Sys.execSyscall (H := GMem pk) cfg e dc args) := by log_def Sys.execSyscall

/-! ### `IR/Sem/Libc/Start.lean`, then the dispatch (after `chooseEnvs`, which a start vector reads)
-/

@[semwalk]
theorem Libc.startVec_appends (n ro) :
    LogS Shp.sh (Libc.startVec (H := GMem pk) n ro) := by log_def Libc.startVec
@[semwalk]
theorem Libc.execStart_appends (op args) :
    LogS Shp.sh (Libc.execStart (H := GMem pk) op args) := by log_def Libc.execStart
@[semwalk]
theorem Libc.execCtype_appends (cfg m op args) :
    LogS Shp.sh (Libc.execCtype (H := GMem pk) cfg m op args) := by log_def Libc.execCtype
@[semwalk]
theorem Libc.convEnd_appends (e dc q len k ep code) :
    LogS Shp.sh (Libc.convEnd (H := GMem pk) e dc q len k ep code) := by log_def Libc.convEnd
@[semwalk]
theorem Libc.execConv_appends (e dc op args) :
    LogS Shp.sh (Libc.execConv (H := GMem pk) e dc op args) := by log_def Libc.execConv
@[semwalk]
theorem Libc.chkReach_appends (op args) :
    LogS Shp.rd (Libc.chkReach (H := GMem pk) op args) := by log_def Libc.chkReach
@[semwalk]
theorem Libc.chkBound_appends (op args) :
    LogS Shp.nil (Libc.chkBound (H := GMem pk) op args) := by log_def Libc.chkBound
@[semwalk]
theorem Libc.execChkBase_appends (cfg op e dc args) :
    LogS Shp.sh (Libc.execChkBase (H := GMem pk) cfg op e dc args) := by log_def Libc.execChkBase
@[semwalk]
theorem Libc.execChk_appends (cfg op e dc args) :
    LogS Shp.sh (Libc.execChk (H := GMem pk) cfg op e dc args) := by log_def Libc.execChk
@[semwalk]
theorem Libc.loadSaved_appends (sp) :
    LogS Shp.rd (Libc.loadSaved (H := GMem pk) sp) := by log_def Libc.loadSaved
@[semwalk]
theorem Libc.tokStep_appends (s d cell sp) :
    LogS Shp.sh (Libc.tokStep (H := GMem pk) s d cell sp) := by
  intro st; unfold Libc.tokStep; simp only [wholeMem_gmem]; log_shape
@[semwalk]
theorem Libc.execLibState_appends (cfg m op args) :
    LogS Shp.sh (Libc.execLibState (H := GMem pk) cfg m op args) := by log_def Libc.execLibState
@[semwalk]
theorem Libc.exec_appends (cfg m f e dc args) :
    LogS Shp.sh (Libc.exec (H := GMem pk) cfg m f e dc args) := by log_def Libc.exec

/-! ### `IR/Sem/Havoc.lean`, continued -/

@[semwalk]
theorem envGuard_appends (lim n) :
    LogS Shp.nil (envGuard (H := GMem pk) lim n) := by log_def envGuard
@[semwalk]
theorem envEffects_appends (a args held frags roots scan frames lim) :
    LogS Shp.nil (envEffects (H := GMem pk) a args held frags roots scan frames lim) := by
  log_def envEffects

/-! ### `IR/Sem/Callback.lean` -/

@[semwalk]
theorem freshEnvBlock_appends (kind size c align esc z fill) :
    LogS Shp.nil (freshEnvBlock (H := GMem pk) kind size c align esc z fill) := by
  log_def freshEnvBlock
@[semwalk]
theorem envPtr_appends :
    LogS Shp.nil (envPtr (H := GMem pk) ) := by log_def envPtr
@[semwalk]
theorem envHold_appends (first inits ps args) :
    LogS Shp.nil (envHold (H := GMem pk) first inits ps args) := by log_def envHold
@[semwalk]
theorem envRelease_appends (ps args mem) :
    LogS Shp.sh (envRelease (H := GMem pk) ps args mem) := by log_def envRelease
@[semwalk]
theorem envTargets_appends :
    LogS Shp.nil (envTargets (H := GMem pk)) := by log_def envTargets
@[semwalk]
theorem envVal_appends (ptrOk a x) :
    LogS Shp.nil (envVal (H := GMem pk) ptrOk a x) := by log_def envVal
@[semwalk]
theorem checkEnvRead_appends (s₁ b size cands full) :
    LogS Shp.nil (checkEnvRead (H := GMem pk) s₁ b size cands full) := by log_def checkEnvRead
@[semwalk]
theorem checkEnvReads_appends (s eff params args loads after) :
    LogS Shp.nil (checkEnvReads (H := GMem pk) s eff params args loads after) := by
  log_def checkEnvReads
@[semwalk]
theorem checkEnvStep_appends (a params args before after) :
    LogS Shp.nil (checkEnvStep (H := GMem pk) a params args before after) := by log_def checkEnvStep
@[semwalk]
theorem envExcEffects_appends (a args frags lim) :
    LogS Shp.nil (envExcEffects (H := GMem pk) a args frags lim) := by log_def envExcEffects
@[semwalk]
theorem envErrnoEffect_appends (a) :
    LogS Shp.nil (envErrnoEffect (H := GMem pk) a) := by log_def envErrnoEffect
@[semwalk]
theorem beginExit_appends (e how) :
    LogS Shp.nil (beginExit (H := GMem pk) e how) := by log_def beginExit
@[semwalk]
theorem exitStep_appends (m e how) :
    LogS Shp.nil (exitStep (H := GMem pk) m e how) := by log_def exitStep
@[semwalk]
theorem EnvFrame.firstChecks_appends (dc e) :
    LogS Shp.rd (EnvFrame.firstChecks (H := GMem pk) dc e) := by log_def EnvFrame.firstChecks
@[semwalk]
theorem EnvFrame.step_appends (cfg m dc e) :
    LogS Shp.rd (EnvFrame.step (H := GMem pk) cfg m dc e) := by
  intro s; unfold EnvFrame.step; simp only [wholeMem_gmem]; log_shape
@[semwalk]
theorem EnvFrame.resume_appends (e x) :
    LogS Shp.nil (EnvFrame.resume (H := GMem pk) e x) := by
  intro s; unfold EnvFrame.resume; simp only [wholeMem_gmem]; log_shape

/-! ### `IR/Sem/Env.lean` -/

@[semwalk]
theorem builtinResult_appends (e dc args v) :
    LogS Shp.nil (builtinResult (H := GMem pk) e dc args v) := by log_def builtinResult

@[semwalk]
theorem exitLimits_appends (b : Bool) :
    LogS Shp.nil (exitLimits (H := GMem pk) b) := by log_def exitLimits
@[semwalk]
theorem withLimits_appends {α : Type} (e : EnvFrame) {x : MG (GMem pk) α} {stays : α → Bool}
    (hx : LogS Shp.sh x) : LogS Shp.sh (withLimits e x stays) := by log_def withLimits
@[semwalk]
theorem envStep_appends (cfg m e) :
    LogS Shp.sh (envStep (H := GMem pk) cfg m e) := by log_def envStep

/-! ### `IR/Sem/Run.lean` -/

@[semwalk]
theorem allocCode_appends (n unnamed) :
    LogS Shp.nil (allocCode (H := GMem pk) n unnamed) := by log_def allocCode
@[semwalk]
theorem initModule_appends (m) :
    LogS Shp.wr (initModule (H := GMem pk) m) := by log_def initModule

/-! ### `IR/Concurrency/ThreadLib.lean` -/

@[semwalk]
theorem threadId?_appends (t) :
    LogS Shp.nil (threadId? (H := GMem pk) t) := by log_def threadId?
@[semwalk]
theorem threadPrelude_appends (f e dc) :
    LogS Shp.rd (threadPrelude (H := GMem pk) f e dc) := by log_def threadPrelude
@[semwalk]
theorem storeArg_appends (p t v align) :
    LogS Shp.sh (storeArg (H := GMem pk) p t v align) := by log_def storeArg
@[semwalk]
theorem startCode_appends (m start) :
    LogS Shp.nil (startCode (H := GMem pk) m start) := by log_def startCode
@[semwalk]
theorem startPending_appends (m code) :
    LogS Shp.nil (startPending (H := GMem pk) m code) := by log_def startPending
@[semwalk]
theorem freeThreadStack_appends :
    LogS Shp.wr (freeThreadStack (H := GMem pk) ) := by log_def freeThreadStack
@[semwalk]
theorem errnoNew_appends : LogS Shp.rd (errnoNew (H := GMem pk)) := by log_def errnoNew
@[semwalk]
theorem errnoInit_appends (p) : LogS Shp.wr (errnoInit (H := GMem pk) p) := by log_def errnoInit
@[semwalk]
theorem errnoEnd_appends : LogS Shp.wr (errnoEnd (H := GMem pk)) := by log_def errnoEnd
@[semwalk]
theorem mutexTag_appends (q) :
    LogS Shp.nil (mutexTag (H := GMem pk) q) := by log_def mutexTag
@[semwalk]
theorem syncAcc_appends (e ρ i) :
    LogS Shp.sh (syncAcc (H := GMem pk) e ρ i) := by log_def syncAcc
@[semwalk]
theorem syncInt_appends (w v) :
    LogS Shp.nil (syncInt (H := GMem pk) w v) := by log_def syncInt
@[semwalk]
theorem syncCasRes_appends (w x) :
    LogS Shp.nil (syncCasRes (H := GMem pk) w x) := by log_def syncCasRes
@[semwalk]
theorem syncRet_appends (m e st v) :
    LogS Shp.nil (syncRet (H := GMem pk) m e st v) := by log_def syncRet

/-! The blocking primitives' protocols are the library's (`FVM.SyncObjects`), at LLVM's accesses
(`syncOps`): a step or a call is walked with the library's protocols unfolded (FVM's unfold set
`sync_unfold`; `syncStep_appends`, `sync_log_def`), and each operation of LLVM's instance (its
accesses, its notes and mutex kinds, its wait queues, the oracle's order of the waiters) has its
shape here, registered (`@[semwalk]`) so that `log_shape` finds it. -/

/-- An access of the synchronisation objects is one instruction (`syncAcc`). -/
@[semwalk]
theorem syncOps_acc_appends (e a) :
    LogS Shp.sh ((syncOps (H := GMem pk) e).acc a) := by
  show LogS Shp.sh (syncAcc (H := GMem pk) e _ _); exact syncAcc_appends _ _ _
/-- Decoding an access's value as an integer appends nothing (`syncInt`). -/
@[semwalk]
theorem syncOps_int_appends (e w v) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).int w v) := syncInt_appends w v
/-- Decoding a compare-exchange's result appends nothing (`syncCasRes`). -/
@[semwalk]
theorem syncOps_casRes_appends (e w v) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).casRes w v) := syncCasRes_appends w v
/-- An object's name appends nothing (`mutexTag`). -/
@[semwalk]
theorem syncOps_tag_appends (e q) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).tag q) := mutexTag_appends q
@[semwalk]
theorem syncKindWord_appends (q) :
    LogS Shp.nil (syncKindWord (H := GMem pk) q) := by log_def syncKindWord
@[semwalk]
theorem syncMutexKind_appends (q) :
    LogS Shp.nil (syncMutexKind (H := GMem pk) q) := by log_def syncMutexKind
/-- A mutex's kind is read off its kind word, appending nothing (`syncMutexKind`). -/
@[semwalk]
theorem syncOps_mutexKind_appends (e q) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).mutexKind q) := syncMutexKind_appends q
@[semwalk]
theorem syncChecksNoOwner_appends (q) :
    LogS Shp.nil (syncChecksNoOwner (H := GMem pk) q) := by log_def syncChecksNoOwner
/-- Whether a mutex checks no owner is read off its kind word, appending nothing
(`syncChecksNoOwner`). -/
@[semwalk]
theorem syncOps_checksNoOwner_appends (e q) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).checksNoOwner q) := syncChecksNoOwner_appends q
/-- The wait queues are read through the state, appending nothing (`syncQueues`). -/
@[semwalk]
theorem syncQueues_get_appends (e ks) :
    LogS Shp.nil (syncQueues (H := GMem pk) e ks).get := by
  intro s; dsimp only [syncQueues]; log_shape
/-- The wait queues are replaced through the state, appending nothing (`syncQueues`). -/
@[semwalk]
theorem syncQueues_set_appends (e ks qs) :
    LogS Shp.nil ((syncQueues (H := GMem pk) e ks).set qs) := by
  intro s; dsimp only [syncQueues]; log_shape
/-- The condition variables' queues run no ghost update (`syncQueues`). -/
@[semwalk]
theorem syncQueues_ghost_appends (e ks k) :
    LogS Shp.nil ((syncQueues (H := GMem pk) e ks).ghost k) := by
  intro s; dsimp only [syncQueues]; log_shape
/-- **Appending nothing is closed under the monad's structure** (`SemM.Closed`): `LogS Shp.nil`
holds of `pure` and is kept by `bind`, the empty shape followed by itself being empty. -/
instance LogS.nil_closed :
    SemM.Closed (ε := Outcome) (σ := StG (GMem pk)) (E := Event) (fun _ x => LogS Shp.nil x) where
  pure a := LogS.pure a
  bind hx hf := LogS.bind hx hf (Shp.seq_nil_le Shp.nil) (Shp.le_refl _)
/-- A notify's order of the waiters reads the oracle only (`FVM.SyncObjects.WaitQueue.pick`): the
library's rule for any closed property (`FVM.SyncObjects.WaitQueue.pick_closed`) at `LogS Shp.nil`,
an internal choice appending nothing (`chooseInt_appends`). -/
@[semwalk]
theorem WaitQueue.pick_appends : ∀ (c : Nat) (l : List Tid),
    LogS Shp.nil (FVM.SyncObjects.WaitQueue.pick c l : MG (GMem pk) (List Tid)) :=
  FVM.SyncObjects.WaitQueue.pick_closed (Φ := fun _ x => LogS (pick := pk) Shp.nil x)
    chooseInt_appends

/-- Prove `LogS S (c ..)` by unfolding `c`, then the synchronisation objects' protocols (FVM's
unfold set, `sync_unfold`): a call's walk (`syncCall_appends`). -/
macro "sync_log_def " c:ident : tactic => `(tactic| (
  intro s
  unfold $c:ident
  sync_unfold
  log_shape))

/-- **A blocking primitive's step has a step's shape.** The protocols are unfolded once, with the
step `x` still a variable: `sync_unfold` rewrites inside every arm of the library's `match` on the
step (`FVM.SyncObjects.SyncStep.run`), then `split` gives one goal per arm. Unfolding after a case
split instead elaborates the unfold set once per constructor, which cost more than half of the walk
at FVM 0.6.0. The step's wait-queue keys (`syncStepKeys x`) stay folded: no condition that reads
the queues is rewritten apart from its `Decidable` instance (`Cond.blocked`, `Cond.clashCounter`),
and the queues' shapes hold at any keys (`syncQueues_get_appends`). -/
@[semwalk]
theorem syncStep_appends (m i e st x) :
    LogS Shp.sh (syncStep (H := GMem pk) m i e st x) := by
  intro s
  unfold syncStep FVM.SyncObjects.SyncStep.run
  sync_unfold
  split <;> log_shape
@[semwalk]
theorem syncPending_appends (m f e args) :
    LogS Shp.nil (syncPending (H := GMem pk) m f e args) := by log_def syncPending
@[semwalk]
theorem syncNoAttr_appends (what attr) :
    LogS Shp.nil (syncNoAttr (H := GMem pk) what attr) := by log_def syncNoAttr
@[semwalk]
theorem syncObj_appends (what v) :
    LogS Shp.nil (syncObj (H := GMem pk) what v) := by log_def syncObj
@[semwalk]
theorem syncZero_appends (k q) :
    LogS Shp.nil (syncZero (H := GMem pk) k q) := by log_def syncZero
@[semwalk]
theorem syncKindWhy_appends (name n k q) :
    LogS Shp.nil (syncKindWhy (H := GMem pk) name n k q) := by log_def syncKindWhy
@[semwalk]
theorem syncKindLate_appends (k n kind seen) :
    LogS Shp.nil (syncKindLate (H := GMem pk) k n kind seen) := by log_def syncKindLate
/-- **A note at the guessing heap** reads the object's words and answers `unknown`, the heap
unchanged (`instHeapRegGThread`). -/
@[semwalk]
theorem syncNote_appends (name n k q) :
    LogS Shp.nil (syncNote (H := GMem pk) name n k q) := by
  obtain ⟨why, hw⟩ : ∃ why, ∀ (g : GMem pk) z,
      HeapReg.syncNote g name n k q z = some (.ok (.unknown why, none)) := ⟨_, fun _ _ => rfl⟩
  intro s; unfold syncNote; simp only [hw]; log_shape
/-- A call's note goes to the guessing heap's registry, appending nothing (`syncNote`). -/
@[semwalk]
theorem syncOps_note_appends (e name n k q) :
    LogS Shp.nil ((syncOps (H := GMem pk) e).note name n k q) := syncNote_appends name n k q
@[semwalk]
theorem syncLate_appends {α : Type} (m f e args attr) {x : MG (GMem pk) α} (hx : LogS Shp.sh x) :
    LogS Shp.sh (syncLate m f e args attr x) := by log_def syncLate
@[semwalk]
theorem syncNoted_appends {α : Type} (e f n k q) {x : MG (GMem pk) α} (hx : LogS Shp.sh x) :
    LogS Shp.sh (syncNoted e f n k q x) := by
  intro s; unfold syncNoted FVM.SyncObjects.noted; log_shape
@[semwalk]
theorem syncCall_appends (m t f args e st) :
    LogS Shp.sh (syncCall (H := GMem pk) m t f args e st) := by sync_log_def syncCall
@[semwalk]
theorem createFailChecks_appends (e dc args attrNull) :
    LogS Shp.nil (createFailChecks (H := GMem pk) e dc args attrNull) := by log_def createFailChecks
@[semwalk]
theorem createChecks_appends (m e dc args attrNull start) :
    LogS Shp.nil (createChecks (H := GMem pk) m e dc args attrNull start) := by log_def createChecks
@[semwalk]
theorem joinNote_appends (t u) : LogS Shp.nil (joinNote (H := GMem pk) t u) := by log_def joinNote
@[semwalk]
theorem joinDone_appends (t) : LogS Shp.nil (joinDone (H := GMem pk) t) := by log_def joinDone
@[semwalk]
theorem joinChecks_appends (t u e args) :
    LogS Shp.nil (joinChecks (H := GMem pk) t u e args) := by log_def joinChecks
@[semwalk]
theorem failedStore_appends (e dc p) :
    LogS Shp.sh (failedStore (H := GMem pk) e dc p) := by log_def failedStore
@[semwalk]
theorem joinedChecks_appends (e dc p) :
    LogS Shp.nil (joinedChecks (H := GMem pk) e dc p) := by log_def joinedChecks
@[semwalk]
theorem singleFirst?_appends (m) : LogS Shp.rd (singleFirst? (H := GMem pk) m) := by
  log_def singleFirst?
@[semwalk]
theorem singleClear_appends (e dc p) :
    LogS Shp.sh (singleClear (H := GMem pk) e dc p) := by log_def singleClear
@[semwalk]
theorem threadCall_appends (m t f dc e st) :
    LogS Shp.sh (threadCall (H := GMem pk) m t f dc e st) := by log_def threadCall
@[semwalk]
theorem answerStep_appends (m a e st) :
    LogS Shp.sh (answerStep (H := GMem pk) m a e st) := by log_def answerStep

/-! ### `IR/Concurrency/Thread.lean` -/

@[semwalk]
theorem entrySetup_appends (m f args) :
    LogS Shp.wr (entrySetup (H := GMem pk) m f args) := by log_def entrySetup

/-! ### The thread step -/

@[semwalk]
theorem mainStatus_appends (v : Val) : LogS Shp.nil (mainStatus (H := GMem pk) v) := by
  log_def mainStatus
@[semwalk]
theorem threadEnd_appends (t : Tid) (r : Ret) : LogS Shp.wr (threadEnd (H := GMem pk) t r) := by
  log_def threadEnd
@[semwalk]
theorem oneThreadNext_appends (nx : Next (StG (GMem pk)) (LShared.Sh (GMem pk)) (TCtlG (GMem pk)) Ret) :
    LogS Shp.nil (oneThreadNext nx) := by log_def oneThreadNext
@[semwalk]
theorem threadActNext_appends (i n₀ n₁ : Nat) :
    LogS Shp.nil (threadActNext (H := GMem pk) i n₀ n₁) := by log_def threadActNext
@[semwalk]
theorem initStep_appends {setup : MG (GMem pk) CallTarget} (h : LogS Shp.sh setup) :
    LogS Shp.sh (initStep setup) := by log_def initStep

theorem threadActNext_run_state {i n₀ n₁ : Nat} {o : Orc} {s s₁ : StG (GMem pk)}
    {l : List Event} {n : Nat}
    (h : (threadActNext (H := GMem pk) i n₀ n₁).run o s = .ret l (.ok n, s₁)) : s₁ = s := by
  unfold threadActNext at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- **A machine step appends a step's shape**: a callee's entry, a frame's step, or a
resumption, from a machine state whose suspended frames `FrameOk` admits. -/
theorem mstep_appends (cfg : SemCfg) (m : Module) (hm : ModOk m)
    (ms : MState CallTarget CallFrame Ret) (hms : MsOk ms) :
    LogS Shp.sh (mstep (sem (H := GMem pk) cfg m) ms) := by
  intro s
  cases ms with
  | call c st => exact (LogAt.mono_s (init_appends cfg m c) (by decide)).map
  | exec fr st =>
    cases fr with
    | fn fr => exact (fnStep_appends cfg m fr hm s).map
    | env e => exact (envStep_appends cfg m e s).map
  | ret r st =>
    cases st with
    | nil => exact LogAt.pure _ (by decide)
    | cons susp st =>
      cases susp with
      | fn fr => exact (fnResume_appends m fr r (hms fr (List.mem_cons_self ..)) s).map
      | env e => exact (LogAt.mono_s (EnvFrame.resume_appends e r) (by decide)).map

/-- **A thread's machine step appends a step's shape**: the machine's step, then the activation
ids moved (`threadActNext`, which keeps the state). -/
theorem machStep_appends (cfg : SemCfg) (m : Module) (hm : ModOk m) (t : Tid)
    (ms : MState CallTarget CallFrame Ret) (hms : MsOk ms) :
    LogS Shp.sh (machStep (H := GMem pk) cfg m t ms) := by
  intro s₀
  unfold machStep
  refine LogAt.get_bind (by decide) ?_
  refine LogAt.bind (a := Shp.sh) (b := Shp.nil) (mstep_appends cfg m hm ms hms s₀)
    (fun o l x s₁ _ => ?_) (by decide) (by decide)
  refine LogAt.get_bind (by decide) ?_
  have hk : LogAt Shp.nil (threadActNext (H := GMem pk) t.enc s₀.nextAct s₁.nextAct >>= fun n =>
      (set { s₁ with nextAct := n,
                     deferWhy := tailDeclNote m (LHeap.wholeMem (GMem pk)).isNone t s₁.spawned s₁.stack x s₁.deferWhy } :
        MG (GMem pk) PUnit) >>= fun _ => pure x) s₁ := by
    refine LogAt.bind (a := Shp.nil) (b := Shp.nil)
      (LogAt.mono_s (threadActNext_appends _ _ _) (by decide)) (fun o l n s₂ h => ?_)
      (by decide) (by decide)
    rw [threadActNext_run_state h]
    exact LogAt.bind (a := Shp.nil) (b := Shp.nil) (LogAt.set (by decide) rfl)
      (fun _ _ _ _ _ => LogAt.pure _ (by decide)) (by decide) (by decide)
  split
  · split
    · simpa using hk
    · exact LogAt.bind (a := Shp.nil) (b := Shp.nil) (LogAt.throw _ (by decide))
        (fun _ _ _ _ h => by cases h) (by decide) (by decide)
  · simpa using hk

/-- **The controls whose step has the shape**: every control but a setup that does not append
a step's shape (`TCtlG.init`, which carries any computation), a machine state or a thread-library
call whose suspended frames `FrameOk` does not admit (a return that frees `byval`
copies, then reads the result's liveness bytes), and a wait whose resumed control is not such. -/
def CtlLog : TCtlG (GMem pk) → Prop
  | .init setup => LogS Shp.sh setup
  | .mach ms => MsOk ms
  | .answer _ _ st => StOk st
  | .sync _ _ st => StOk st
  | .wait _ k => CtlLog k

@[semwalk]
theorem tstepT_appends (cfg : SemCfg) (m : Module) (hm : ModOk m) (t : Tid)
    {c : TCtlG (GMem pk)} (hc : CtlLog c) : LogS Shp.sh (tstepT (H := GMem pk) cfg m t c) := by
  intro s
  unfold tstepT
  refine LogAt.bind (a := Shp.nil) (b := Shp.sh) (LogAt.modify (by decide) rfl)
    (fun o l _ s₁ _ => ?_) (by decide) (by decide)
  cases c with
  | init setup => exact (initStep_appends hc s₁).map
  | mach ms =>
    dsimp only
    split
    · exact threadCall_appends _ _ _ _ _ _ s₁
    · refine LogAt.bind (a := Shp.sh) (b := Shp.wr) (machStep_appends cfg m hm t ms hc s₁)
        (fun _ _ x _ _ => ?_) (by decide) (by decide)
      cases x with
      | inl s' => exact LogAt.pure _ (by decide)
      | inr r => exact LogAt.mono_s (threadEnd_appends t r) (by decide)
  | answer a e st => exact answerStep_appends _ _ _ _ s₁
  | sync ss e st => exact syncStep_appends _ _ _ _ _ s₁
  | wait p k => exact LogAt.pure _ (by decide)

@[semwalk]
theorem sstep_appends (cfg : SemCfg) (m : Module) (hm : ModOk m) {c : TCtlG (GMem pk)}
    (hc : CtlLog c) : LogS Shp.sh (sstep (H := GMem pk) cfg m c) := by
  intro s
  cases c with
  | init setup => exact (initStep_appends hc s).map
  | mach ms =>
    simp only [sstep]
    split
    · exact (threadCall_appends _ _ _ _ _ _ s).bind (b := Shp.nil)
        (fun _ _ nx _ _ => LogAt.mono_s (oneThreadNext_appends nx) (by decide)) (by decide)
        (by decide)
    · exact (mstep_appends cfg m hm ms hc s).map
  | answer a e st =>
    exact (answerStep_appends _ _ _ _ s).bind (b := Shp.nil)
      (fun _ _ nx _ _ => LogAt.mono_s (oneThreadNext_appends nx) (by decide)) (by decide)
      (by decide)
  | sync ss e st =>
    exact (syncStep_appends _ _ _ _ _ s).bind (b := Shp.nil)
      (fun _ _ nx _ _ => LogAt.mono_s (oneThreadNext_appends nx) (by decide)) (by decide)
      (by decide)
  | wait p k => exact LogAt.get_bind (by decide) (LogAt.pure _ (by decide))

/-- **The thread step appends a step's shape** from every control `CtlLog` admits, in a module
`ModOk` admits, from every state (`LogS`). -/
@[semwalk]
theorem tstep_appends (cfg : SemCfg) (m : Module) (hm : ModOk m) (t : Tid)
    {c : TCtlG (GMem pk)} (hc : CtlLog c) : LogS Shp.sh (tstep (H := GMem pk) cfg m t c) := by
  intro s
  unfold tstep
  split
  · exact (tstepT_appends cfg m hm t hc s).bind (b := Shp.nil)
      (fun _ _ nx _ _ => LogAt.mono_s (raiseDeferred_appends nx) (by decide)) (by decide)
      (by decide)
  · exact (sstep_appends cfg m hm hc s).map

end Sem


section Ctl
variable {pk : Pick} {cfg : SemCfg} {m : Module}

/-! ### The suspended frames `FrameOk` admits -/

/-- A frame step's end whose suspended function frame, if any, `FrameOk` admits. -/
def SuspOk : StepRes → Prop
  | .inr (.inr (_, .fn fr)) => FrameOk fr
  | _ => True

/-- A callee's return attributes are among the module's (`Module.retCands`). -/
theorem CallTarget.retAttrs_rets (m : Module) (t : CallTarget) :
    Rets (· ∈ m.retCands) (CallTarget.retAttrs (H := GMem pk) m t) := by
  unfold CallTarget.retAttrs
  cases h : t.code with
  | fn f =>
    unfold Code.retAttrs
    exact Rets.bind_of (Module.func?_rets m f) fun fn hfn => Rets.pure
      (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨fn, Array.mem_toList_iff.mpr hfn, rfl⟩)))
  | decl d =>
    unfold Code.retAttrs
    exact Rets.bind_of (Module.decl?_rets m d) fun dc hdc => Rets.pure
      (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨dc, Array.mem_toList_iff.mpr hdc, rfl⟩)))
  | block f l =>
    unfold Code.retAttrs
    exact Rets.pure (List.mem_cons_self ..)

/-- **A frame suspended for a call of the module is one `FrameOk` admits** (`callResOk`). -/
theorem frameOk_of_call {c : Call} {cr : ParamAttrs} (hc : callArgsOk m c = true)
    (hcr : cr ∈ m.retCands) : exitWrites c.args = false ∨ resReads [cr, c.retAttrs] = false := by
  have h := callArgsOk_res hc
  simp only [callResOk, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr (by simpa using h cr hcr)

/-- Close a `Rets SuspOk` goal made of binds, branches, throws and returns of ends that suspend no
function frame. -/
syntax "rets_susp" : tactic
macro_rules
  | `(tactic| rets_susp) => `(tactic| repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.map fun _ => trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only)))

theorem leave_susp (fn : Func) (ρ : Env) (r : Ret) : Rets SuspOk (leave (H := GMem pk) fn ρ r) := by
  -- Binds and branches before the closing `exact`s: a failed `exact` on a `have`-bound `do` block
  -- unfolds the whole block (`rets_susp`'s order costs about 40 times as many heartbeats here).
  unfold leave
  repeat (first
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only)
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.map fun _ => trivial)

theorem beginExit_susp (e : EnvFrame) (how : EnvExit) :
    Rets SuspOk (beginExit (H := GMem pk) e how) := by
  unfold beginExit; rets_susp

theorem exitStep_susp (m : Module) (e : EnvFrame) (how : EnvExit) :
    Rets SuspOk (exitStep (H := GMem pk) m e how) := by
  unfold exitStep; rets_susp

/-- Over the guessing heap the environment's step is `unsupported` (it is not whole), after the
first step's checks. -/
theorem EnvFrame.step_susp (cfg : SemCfg) (m : Module) (dc : Decl) (e : EnvFrame) :
    Rets SuspOk (EnvFrame.step (H := GMem pk) cfg m dc e) := by
  unfold EnvFrame.step; simp only [wholeMem_gmem]
  repeat (first | exact Rets.throw _ | (refine Rets.bind fun _ => ?_) | split)

/-- **Either branch of an `if`**, taken whole: a `split` of it rewrites the whole goal
(`fnStep_susp`). -/
theorem Rets.ite_of {ε σ E α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : SemM ε σ E α}
    (ha : Rets P a) (hb : Rets P b) : Rets P (if c then a else b) := by
  split <;> assumption

-- The case split over `envStep`'s built-ins exceeds the default budget.
set_option maxHeartbeats 1000000 in
/-- **An environment frame's step suspends no function frame**: a callback suspends the
environment frame itself. -/
theorem envStep_susp (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    Rets SuspOk (envStep (H := GMem pk) cfg m e) := by
  unfold envStep
  repeat (first
    | exact exitStep_susp _ _ _
    | exact beginExit_susp _ _
    | exact EnvFrame.step_susp _ _ _ _
    | exact Rets.bind_of (exitStep_susp _ _ _) fun _ h => Rets.pure h
    | exact Rets.bind_of (beginExit_susp _ _) fun _ h => Rets.pure h
    | exact Rets.throw _
    | exact Rets.pure trivial
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- **A function frame's step suspends only frames `FrameOk` admits**, in a module `ModOk` admits:
a call's or an `invoke`'s caller, with its call site and the callee's return attributes
(`callArgsOk`, `callResOk`). -/
theorem fnStep_susp (hm : ModOk m) (fr : FnFrame) :
    Rets SuspOk (fnStep (H := GMem pk) cfg m fr) := by
  unfold fnStep
  refine Rets.bind_of (Module.func?_rets m fr.fn) fun fn hfn => ?_
  refine Rets.bind_of (Func.block?_rets fn fr.blk) fun b hb => ?_
  have hcall := hm.call fn hfn b hb
  have hinv := hm.invoke fn hfn b hb
  dsimp only
  split
  · rename_i c hci
    have hc := hcall c (List.mem_of_getElem? hci)
    refine Rets.bind fun x => ?_
    split
    · exact Rets.pure trivial
    · rename_i tgt
      first
        | exact Rets.bind_of (CallTarget.retAttrs_rets m tgt) fun cr hcr =>
            Rets.pure (frameOk_of_call hc hcr)
        | (split <;> first
            | exact Rets.bind_of (CallTarget.retAttrs_rets m tgt) fun cr hcr =>
                Rets.pure (frameOk_of_call hc hcr)
            | (refine Rets.bind fun _ => ?_
               exact Rets.bind_of (CallTarget.retAttrs_rets m tgt) fun cr hcr =>
                 Rets.pure (frameOk_of_call hc hcr)))
  -- `leave` at reducible transparency: a failed `exact` of it unfolds both sides.
  all_goals
    repeat (first
      | with_reducible exact leave_susp _ _ _
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.map fun _ => trivial
      | (rename_i c n u hterm
         refine Rets.bind fun x => ?_
         split
         · exact Rets.bind fun _ => Rets.pure trivial
         · rename_i tgt
           exact Rets.bind_of (CallTarget.retAttrs_rets m tgt) fun cr hcr =>
             Rets.pure (frameOk_of_call (hinv c n u hterm) hcr))
      | (refine Rets.bind fun _ => ?_)
      | (with_reducible refine Rets.ite_of ?_ ?_)
      | split
      | (dsimp only))

/-- **A machine step keeps the suspended frames `FrameOk` admits**: a call's caller is admitted
(`fnStep_susp`), an environment frame suspends no function frame (`envStep_susp`), a return pops. -/
theorem mstep_msOk (hm : ModOk m) {ms : MState CallTarget CallFrame Ret} (hms : MsOk ms) :
    Rets (fun x => ∀ ms', x = .inl ms' → MsOk ms') (mstep (sem (H := GMem pk) cfg m) ms) := by
  cases ms with
  | call c st => exact Rets.map fun _ _ h => by cases h; exact hms
  | exec f st =>
    refine Rets.bind_of (Q := SuspOk) ?_ fun x hx => Rets.pure ?_
    · cases f with
      | fn fr => exact fnStep_susp hm fr
      | env e => exact envStep_susp cfg m e
    · intro ms' h
      rcases x with f' | r | ⟨c, susp⟩
      · cases h; exact hms
      · cases h; exact hms
      · cases h
        intro fr hfr
        rcases List.mem_cons.mp hfr with h' | h'
        · cases h'; exact hx
        · exact hms fr h'
  | ret r st =>
    cases st with
    | nil => exact Rets.pure fun _ h => by cases h
    | cons susp st =>
      refine Rets.map fun x ms' h => ?_
      cases x <;> (cases h; exact StOk.tail hms)

/-- **A thread's machine step keeps the suspended frames `FrameOk` admits** (`mstep_msOk`). -/
theorem machStep_msOk (hm : ModOk m) (t : Tid) {ms : MState CallTarget CallFrame Ret}
    (hms : MsOk ms) :
    Rets (fun x => ∀ ms', x = .inl ms' → MsOk ms') (machStep (H := GMem pk) cfg m t ms) := by
  unfold machStep
  refine Rets.bind fun _ => ?_
  refine Rets.bind_of (mstep_msOk hm hms) fun x hx => ?_
  repeat (first
    | exact Rets.pure hx
    | exact Rets.throw _
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

/-- The suspended frames of a thread-library call's machine state. -/
theorem threadCallAt?_stOk {ms : MState CallTarget CallFrame Ret} {f : ThreadFn} {dc : Decl}
    {e : EnvFrame} {st : List CallFrame} (hms : MsOk ms)
    (h : threadCallAt? m ms = some (f, dc, e, st)) : StOk st := by
  cases ms with
  | exec fr st' =>
    cases fr with
    | env e' =>
      simp only [threadCallAt?] at h
      split at h
      · split at h
        · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨_, _, -, -, -, rfl⟩ := h
          exact hms
        · cases h
      · cases h
    | fn _ => simp [threadCallAt?] at h
  | call _ _ => simp [threadCallAt?] at h
  | ret _ _ => simp [threadCallAt?] at h

/-! ### No step starts a setup -/

/-- Close a `Rets (Next.CtlOk CtlLog)` goal made of binds, branches, throws and returns of
controls other than a setup, over the suspended frames `st` of the context (`StOk st`). -/
syntax "rets_ctl_log" : tactic
macro_rules
  | `(tactic| rets_ctl_log) => `(tactic| repeat (first
      | exact Rets.throw _
      | exact Rets.pure trivial
      | exact Rets.pure ‹StOk _›
      | exact Rets.pure ⟨StOk.nil, fun _ => ‹StOk _›⟩
      | exact Rets.pure ⟨StOk.rootStack, fun _ => ‹StOk _›⟩
      | exact Rets.pure ⟨fun _ => LogAt.pure _ (Shp.le_of_ble rfl), fun _ => ‹StOk _›⟩
      | exact Rets.pure fun _ => ‹StOk _›
      | exact syncRet_ctlLog _ _ _ _ ‹StOk _›
      | exact Rets.pure ⟨trivial, fun _ => trivial⟩
      | exact Rets.pure fun _ => trivial
      | (refine Rets.bind fun _ => ?_)
      | split
      | (dsimp only)))

theorem syncRet_ctlLog (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (syncRet (H := GMem pk) m e st v) := by
  unfold syncRet; rets_ctl_log

/-- **A blocking primitive's step starts no setup.** -/
theorem syncStep_ctlLog (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (s : SyncStep) (hst : StOk st) : Rets (Next.CtlOk CtlLog) (syncStep (H := GMem pk) m t e st s) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ => hst) (fun _ _ _ => hst) (fun _ _ _ => hst)
    (fun _ => syncRet_ctlLog _ _ _ _ hst) s

theorem syncCall_ctlLog (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (syncCall (H := GMem pk) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_ctlLog _ _ _ _ hst
        | exact Rets.pure hst
        | exact hst
        | exact Rets.pure trivial
        | trivial)
    | exact syncRet_ctlLog _ _ _ _ hst

/-- A thread-library call of one of the functions `threadCall` runs itself (`pthread_create`,
`_join`, `_exit`, `_self`): its arguments' shapes split, each case walked. The `split` keeps every
function's arms, each under a false equation of two functions (`.self = .create`): closed at once
by `contradiction`, so that no declaration walks `pthread_create`'s arm but its own.
`syncCall_ctlLog` at reducible transparency: a failed `exact` of it unfolds both sides. -/
macro "thread_call_ctl" : tactic => `(tactic| (
  unfold threadCall
  refine Rets.bind fun _ => ?_
  split
  all_goals first
    | contradiction
    | with_reducible exact syncCall_ctlLog _ _ _ _ _ _ ‹StOk _›
    | rets_ctl_log))

theorem threadCall_create_ctlLog (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (threadCall (H := GMem pk) m t .create dc e st) := by
  thread_call_ctl

theorem threadCall_join_ctlLog (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (threadCall (H := GMem pk) m t .join dc e st) := by
  thread_call_ctl

theorem threadCall_exit_ctlLog (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (_hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (threadCall (H := GMem pk) m t .exit dc e st) := by
  thread_call_ctl

theorem threadCall_self_ctlLog (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (threadCall (H := GMem pk) m t .self dc e st) := by
  thread_call_ctl

/-- **A thread-library call starts no setup but a child's**: a spawned child starts at the machine,
or at a setup that only gives its start routine's call (`pure`, its first step allocating its
`errno` object, `initStep`), the parent resumes at an answer. One declaration per function
`threadCall` runs itself; the others are `syncCall`'s. -/
theorem threadCall_ctlLog (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) (hst : StOk st) :
    Rets (Next.CtlOk CtlLog) (threadCall (H := GMem pk) m t f dc e st) := by
  cases f
  case create => exact threadCall_create_ctlLog m t dc e st hst
  case join => exact threadCall_join_ctlLog m t dc e st hst
  case exit => exact threadCall_exit_ctlLog m t dc e st hst
  case self => exact threadCall_self_ctlLog m t dc e st hst
  all_goals
    unfold threadCall
    refine Rets.bind fun _ => ?_
    dsimp only
    exact syncCall_ctlLog _ _ _ _ _ _ hst

/-- **The end of an answered call starts no setup.** -/
theorem answerStep_ctlLog (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame)
    (hst : StOk st) : Rets (Next.CtlOk CtlLog) (answerStep (H := GMem pk) m a e st) := by
  unfold answerStep; rets_ctl_log

theorem initStep_ctlLog (setup : MG (GMem pk) CallTarget) : Rets CtlLog (initStep setup) := by
  unfold initStep; split
  · exact Rets.bind fun _ => Rets.pure StOk.rootStack
  · exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.pure StOk.nil

theorem threadEnd_ctlLog (t : Tid) (r : Ret) :
    Rets (Next.CtlOk CtlLog) (threadEnd (H := GMem pk) t r) := by
  unfold threadEnd
  cases r with
  | unwind _ => exact Rets.throw _
  | ret v =>
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.throw _
    · exact Rets.bind fun _ => Rets.pure trivial

/-- A sequential step's end whose control `CtlLog` admits. -/
def SumCtlLog : TCtlG (GMem pk) ⊕ Ret → Prop
  | .inl c => CtlLog c
  | .inr _ => True

theorem oneThreadNext_ctlLog {nx : Next (StG (GMem pk)) (LShared.Sh (GMem pk)) (TCtlG (GMem pk)) Ret}
    (h : nx.CtlOk CtlLog) : Rets SumCtlLog (oneThreadNext nx) := by
  cases nx with
  | cont c => exact Rets.pure h
  | done r => exact Rets.pure trivial
  | spawn => exact Rets.throw _
  | block w =>
    cases w with
    | join => exact Rets.throw _
    | cond p k => exact Rets.pure h
    | bar => exact Rets.throw _
    | detach => exact Rets.throw _

theorem tstepT_ctlLog (hm : ModOk m) (t : Tid) {c : TCtlG (GMem pk)} (hc : CtlLog c) :
    Rets (Next.CtlOk CtlLog) (tstepT (H := GMem pk) cfg m t c) := by
  unfold tstepT
  refine Rets.bind fun _ => ?_
  cases c with
  | init setup =>
    dsimp only
    rw [map_eq_pure_bind]; exact Rets.bind_of (initStep_ctlLog setup) fun _ h => Rets.pure h
  | mach ms =>
    dsimp only
    split
    · rename_i heq
      exact threadCall_ctlLog _ _ _ _ _ _ (threadCallAt?_stOk hc heq)
    · refine Rets.bind_of (machStep_msOk hm t hc) fun x hx => ?_
      cases x with
      | inl ms' => exact Rets.pure (hx ms' rfl)
      | inr r => exact threadEnd_ctlLog t r
  | answer a e st => exact answerStep_ctlLog _ _ _ _ hc
  | sync ss e st => exact syncStep_ctlLog _ _ _ _ _ hc
  | wait p k => exact Rets.pure hc

theorem sstep_ctlLog (hm : ModOk m) {c : TCtlG (GMem pk)} (hc : CtlLog c) :
    Rets SumCtlLog (sstep (H := GMem pk) cfg m c) := by
  cases c with
  | init setup =>
    simp only [sstep]
    rw [map_eq_pure_bind]; exact Rets.bind_of (initStep_ctlLog setup) fun _ h => Rets.pure h
  | mach ms =>
    simp only [sstep]
    split
    · rename_i heq
      exact Rets.bind_of (threadCall_ctlLog _ _ _ _ _ _ (threadCallAt?_stOk hc heq)) fun _ h =>
        oneThreadNext_ctlLog h
    · rw [map_eq_pure_bind]
      exact Rets.bind_of (mstep_msOk hm hc) fun x hx => Rets.pure (by
        cases x with
        | inl ms' => exact hx ms' rfl
        | inr _ => trivial)
  | answer a e st =>
    exact Rets.bind_of (answerStep_ctlLog _ _ _ _ hc) fun _ h => oneThreadNext_ctlLog h
  | sync ss e st =>
    exact Rets.bind_of (syncStep_ctlLog _ _ _ _ _ hc) fun _ h => oneThreadNext_ctlLog h
  | wait p k =>
    simp only [sstep]
    exact Rets.bind fun _ => Rets.pure (by split <;> exact hc)

/-- **No thread step starts a setup**: from a control `CtlLog` admits, a step ends at such
controls. -/
theorem tstep_ctlLog (hm : ModOk m) (t : Tid) {c : TCtlG (GMem pk)} (hc : CtlLog c) :
    Rets (Next.CtlOk CtlLog) (tstep (H := GMem pk) cfg m t c) := by
  unfold tstep
  split
  · exact Rets.bind_of (tstepT_ctlLog hm t hc) fun _ h => raiseDeferred_rets h
  · rw [map_eq_pure_bind]
    exact Rets.bind_of (sstep_ctlLog hm hc) fun x hx =>
      Rets.pure (by cases x <;> first | exact hx | trivial)

end Ctl

/-! ## A spawning step appends only reads -/

section Spawn
variable {pk : Pick} {cfg : SemCfg} {m : Module}

/-- **A step's end that is no spawn** (one binder, as `rets_tail` closes it). -/
abbrev NoSpawnNx {σ μ C R : Type} (nx : Next σ μ C R) : Prop :=
  ∀ p : C × σ × (Tid → C), nx ≠ .spawn p.1 p.2.1 p.2.2

theorem syncRet_noSpawn (m : Module) (e : EnvFrame) (st : List CallFrame) (v : Val) :
    Rets NoSpawnNx (syncRet (H := GMem pk) m e st v) := by
  unfold syncRet; rets_tail

theorem syncStep_noSpawn (m : Module) (t : Tid) (e : EnvFrame) (st : List CallFrame)
    (s : SyncStep) : Rets NoSpawnNx (syncStep (H := GMem pk) m t e st s) :=
  FVM.SyncObjects.SyncStep.run_rets (fun _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ => syncRet_noSpawn _ _ _ _) s

theorem syncCall_noSpawn (m : Module) (t : Tid) (f : ThreadFn) (args : List Val) (e : EnvFrame)
    (st : List CallFrame) : Rets NoSpawnNx (syncCall (H := GMem pk) m t f args e st) := by
  unfold syncCall; rets_tail
  all_goals first
    | sync_rets (first
        | exact syncRet_noSpawn _ _ _ _
        | exact Rets.pure (by intro _ h; cases h)
        | (intro _ h; cases h))
    | exact syncRet_noSpawn _ _ _ _

theorem answerStep_noSpawn (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Rets NoSpawnNx (answerStep (H := GMem pk) m a e st) := by
  unfold answerStep; rets_tail

theorem threadEnd_noSpawn (t : Tid) (r : Ret) : Rets NoSpawnNx (threadEnd (H := GMem pk) t r) := by
  unfold threadEnd; rets_tail

/-- **The runs of `x` that spawn append only reads.** -/
def SpawnOk {C R : Type} (x : MG (GMem pk) (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) C R)) :
    Prop :=
  ∀ o s l c₀ s₀ k s₁, x.run o s = .ret l (.ok (.spawn c₀ s₀ k), s₁) →
    ∃ ops, s₁.mem.log = s.mem.log ++ ops ∧ Shp.rd.Has ops

namespace SpawnOk
variable {C R : Type}

theorem of_rets {x : MG (GMem pk) (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) C R)}
    (h : Rets NoSpawnNx x) : SpawnOk x :=
  fun o s l c₀ s₀ k s₁ hr => absurd rfl (h o s l _ s₁ hr (c₀, s₀, k))

theorem of_logS {x : MG (GMem pk) (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) C R)}
    (hx : LogS Shp.rd x) : SpawnOk x :=
  fun o s l _ _ _ s₁ hr => hx s o l _ s₁ hr

/-- The step's deferred refusal (`raiseDeferred`) after a step keeps it `SpawnOk`: it logs nothing,
and a spawn it lets through is the step's. -/
theorem raise {x : MG (GMem pk) (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) C R)}
    (h : SpawnOk x) : SpawnOk (x >>= raiseDeferred) := by
  intro o s l c₀ s₀ k s₁ hr
  rw [SemM.run_bind] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₂⟩ := p
    rw [hxr] at hr
    cases r₁ with
    | error e => simp only [T.ret_bind] at hr; cases hr
    | ok n =>
      simp only [T.ret_bind] at hr
      rw [raiseDeferred_run] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      cases hd : s₂.deferWhy with
      | some w => rw [hd] at h₂; cases h₂
      | none =>
        rw [hd] at h₂
        cases h₂
        exact h o s l₁ c₀ s₀ k _ hxr

theorem bind {α : Type} {y : MG (GMem pk) α}
    {f : α → MG (GMem pk) (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) C R)}
    (hy : LogS Shp.rd y) (hf : ∀ v, SpawnOk (f v)) : SpawnOk (y >>= f) := by
  intro o s l c₀ s₀ k s₁ hr
  obtain ⟨l₁, a, s₂, l₂, h₁, h₂⟩ := run_bind_ok_inv hr
  obtain ⟨ops₁, hl₁, hs₁⟩ := hy s o l₁ _ s₂ h₁
  obtain ⟨ops₂, hl₂, hs₂⟩ := hf a o s₂ l₂ c₀ s₀ k s₁ h₂
  exact ⟨ops₁ ++ ops₂, by rw [hl₂, hl₁, List.append_assoc], (hs₁.seq hs₂).mono (by decide)⟩

end SpawnOk

/-- **`pthread_create`'s step appends only reads**: its checks and its choice read nothing; the
step that clears `__libc_single_threaded` (`singleClear`) spawns nothing. -/
theorem threadCall_spawnOk (m : Module) (t : Tid) (f : ThreadFn) (dc : Decl) (e : EnvFrame)
    (st : List CallFrame) : SpawnOk (threadCall (H := GMem pk) m t f dc e st) := by
  unfold threadCall
  refine SpawnOk.bind ((threadPrelude_appends f e dc).mono (by decide)) fun args => ?_
  dsimp only
  split
  all_goals first
    | (refine SpawnOk.bind (singleFirst?_appends m) fun o => ?_
       split
       · exact SpawnOk.of_rets (Rets.bind fun _ => Rets.pure (by intro _ h; cases h))
       · refine SpawnOk.of_logS ?_
         intro s; log_shape)
    | exact SpawnOk.of_rets (syncCall_noSpawn _ _ _ _ _ _)
    | (refine SpawnOk.of_logS ?_
       intro s; log_shape)
    | (refine SpawnOk.of_rets ?_; rets_tail; done)

/-- **A thread step that spawns appends only reads** (`threadCall_spawnOk`): every other step's end
is no spawn. -/
theorem tstep_spawnOk (t : Tid) (c : TCtlG (GMem pk)) :
    SpawnOk (tstep (H := GMem pk) cfg m t c) := by
  unfold tstep
  split
  · refine SpawnOk.raise ?_
    unfold tstepT
    refine SpawnOk.bind (fun s => LogAt.modify (by decide) rfl) fun _ => ?_
    cases c with
    | init setup =>
      exact SpawnOk.of_rets (Rets.map (by intro _ _ h; cases h))
    | mach ms =>
      dsimp only
      split
      · exact threadCall_spawnOk _ _ _ _ _ _
      · refine SpawnOk.of_rets (Rets.bind fun x => ?_)
        cases x with
        | inl s' => exact Rets.pure (by intro _ h; cases h)
        | inr r => exact threadEnd_noSpawn t r
    | answer a e st => exact SpawnOk.of_rets (answerStep_noSpawn _ _ _ _)
    | sync ss e st => exact SpawnOk.of_rets (syncStep_noSpawn _ _ _ _ _)
    | wait p k => exact SpawnOk.of_rets (Rets.pure (by intro _ h; cases h))
  · exact SpawnOk.of_rets (Rets.map fun x => by cases x <;> (intro _ h; cases h))

end Spawn

/-! ## The steps' shape on the log, on the controls and states the runs reach -/

/-- The operations appended past a log prefix. -/
theorem gNewOps_eq {x x' : GSh} {ops : List BOp}
    (h : x'.log = x.log ++ ops) : gNewOps x x' = ops := by
  unfold gNewOps Logged.delta
  rw [h, List.drop_left]

section Shape
variable {pk : Pick} {cfg : SemCfg} {m : Module}

/-- **One thread step from an admitted control**: operations of the shape (`OpsShape`) appended
to the log, and, when it spawns, only operations that may not leave it. -/
theorem tstep_shape (hm : ModOk m) {i : Tid} {c : TCtlG (GMem pk)} {o : Orc} {s : StG (GMem pk)}
    {l : List Event} {r : Except Outcome (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) (TCtlG (GMem pk)) Ret)}
    {s₁ : StG (GMem pk)} (hc : CtlLog c)
    (h : (tstep (H := GMem pk) cfg m i c).run o s = .ret l (r, s₁)) :
    OpsShape (gNewOps (shLens.get s) (shLens.get s₁)) ∧
      ∀ c₀ s₀ k, r = .ok (.spawn c₀ s₀ k) →
        ∀ op ∈ gNewOps (shLens.get s) (shLens.get s₁), op.noLeave = true := by
  obtain ⟨ops, hl, hs⟩ := tstep_appends cfg m hm i hc s o l r s₁ h
  have hg : gNewOps (shLens.get s) (shLens.get s₁) = ops := gNewOps_eq hl
  refine ⟨hg ▸ hs.opsShape, fun c₀ s₀ k hr => ?_⟩
  subst hr
  obtain ⟨ops', hl', hs'⟩ := tstep_spawnOk (cfg := cfg) (m := m) i c o s l c₀ s₀ k s₁ h
  have : ops' = ops := List.append_cancel_left (hl'.symm.trans hl)
  subst this
  exact hg ▸ hs'.noLeave

/-- **`LlvmLogShape` on the controls `CtlLog` admits**, for every module `ModOk` admits:
`LlvmLogShape` itself quantifies over every control, a setup (`TCtlG.init`) that appends anything
included; it is false of every module. -/
def LlvmLogShapeOn (pick : Pick) (cfg : SemCfg) (m : Module) : Prop :=
  ∀ i c o s l r s₁, CtlLog c →
    (tstep (H := GMem pick) cfg m i c).run o s = .ret l (r, s₁) →
    OpsShape (gNewOps (shLens.get s) (shLens.get s₁)) ∧
      ∀ c₀ s₀ k, r = .ok (.spawn c₀ s₀ k) →
        ∀ o ∈ gNewOps (shLens.get s) (shLens.get s₁), o.noLeave = true

/-- **LLVM's thread steps have the bridge's step shape on the log**, for every module whose calls'
arguments and returns have a step's shape (`ModOk`, decided by `Module.logOk`), on the controls the
runs reach (`CtlLog`). -/
theorem llvmLogShapeOn (hm : ModOk m) : LlvmLogShapeOn pk cfg m :=
  fun _ _ _ _ _ _ _ hc h => tstep_shape hm hc h

end Shape

/-! ## The moves of the runs, and the bridge -/

section Bridge
variable {pk : Pick} {cfg : SemCfg} {m : Module}

/-- The pool's configurations over the guessing heap. -/
abbrev GCfg (pk : Pick) := Cfg (StG (GMem pk)) (LShared.Sh (GMem pk)) Event (TCtlG (GMem pk)) Ret

/-- **The configurations a run reaches admit their controls**, from a start that does. -/
theorem ReachMoves.good (hm : ModOk m) {po : POrc} {k₀ k : GCfg pk}
    {ms : List (Tid × List (Ev Event BAcc))}
    (h : ReachMoves (tprogG (H := GMem pk) cfg m) po k₀ ms k) (hc₀ : k₀.CtlOk CtlLog) :
    k.CtlOk CtlLog := by
  induction h with
  | refl => exact hc₀
  | tail _ hs ih =>
    exact hs.cases.ctlOk_of (fun i _ o s l nx s₁ hc hr => tstep_ctlLog hm i hc o s l nx s₁ hr) ih

section
variable {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : Event → Option O}

/-- **A step from an admitted control reads before it writes but for the updates of one
access**, as the pool answers it: the step's own events neither
enter nor leave it, its operations' accesses have the shape (`filterMap_lab_tagAccs`,
`shape_around`), and a spawn's event comes after operations that may not leave. -/
theorem step_shape_answer (hm : ModOk m) {k : GCfg pk} {i : Tid}
    {th : Thr (StG (GMem pk)) (LShared.Sh (GMem pk)) Event (TCtlG (GMem pk)) Ret}
    {c : TCtlG (GMem pk)} {o : Orc} {l : List Event}
    {r : Except Outcome (Next (StG (GMem pk)) (LShared.Sh (GMem pk)) (TCtlG (GMem pk)) Ret)}
    {s₁ : StG (GMem pk)} {l' : List (Ev Event BAcc)} {res : Except (Fault Outcome) Unit}
    {k' : GCfg pk} (hc : CtlLog c)
    (hrun : (tstep (H := GMem pk) cfg m i c).run o (k.stateOf (tprogG (H := GMem pk) cfg m) th) =
      .ret l (r, s₁))
    (ha : k.answer (tprogG (H := GMem pk) cfg m) i th l (r, s₁) = .ret l' (res, k')) :
    Lab.GrpReadsFirst (l'.filterMap (llvmBinding sm race obs).lab) ∧
      UpdOne (l'.filterMap (llvmBinding sm race obs).lab) := by
  obtain ⟨hsh, hsp⟩ := tstep_shape hm hc hrun
  have hget : shLens.get (k.stateOf (tprogG (H := GMem pk) cfg m) th) = k.mem :=
    shLens.get_set _ _
  rw [hget] at hsh hsp
  have hO : ∀ x ∈ (tagEv (M := BAcc) i l).filterMap (llvmBinding sm race obs).lab,
      x.leaving = false ∧ x.entering = false ∧ Lab.isUpd x = false := by
    intro x hx
    simp only [tagEv, List.mem_filterMap, List.mem_map] at hx
    obtain ⟨_, ⟨e, -, rfl⟩, hx⟩ := hx
    simp only [Binding.lab, Binding.plab, PoolEv.labVia, Option.map_eq_some_iff] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact ⟨rfl, rfl, rfl⟩
  have hM : (tagMem (tprogG (H := GMem pk) cfg m) i k.mem
      ((tprogG (H := GMem pk) cfg m).L.get s₁)).filterMap
      (llvmBinding sm race obs).lab =
        ((gNewOps k.mem (shLens.get s₁)).flatMap BOp.accs).map (llvmBinding sm race obs).alab :=
    filterMap_lab_tagAccs i _
  have hA := hsh.labels (sm := sm) (race := race) (obs := obs)
  cases r with
  | error e =>
    simp only [Cfg.answer, T.ret.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, -, -⟩ := ha
    rw [List.filterMap_append, hM]
    have := shape_around hO hA (S := []) (Or.inl rfl)
    rwa [List.append_nil] at this
  | ok nx =>
    simp only [Cfg.answer] at ha
    split at ha
    · rename_i f _
      simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      have hF : (f.evs (E := Event) (M := BAcc) i).filterMap (llvmBinding sm race obs).lab = [] := by
        cases f <;> rfl
      rw [List.filterMap_append, List.filterMap_append, hM, hF]
      exact shape_around hO hA (Or.inl rfl)
    · simp only [T.ret.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      rw [List.filterMap_append, List.filterMap_append, hM]
      cases nx with
      | spawn c₀ s₀ kk kd =>
        cases kd with
        | unsync => exact (tstep_syncSpawns cfg m i c o _ _ _ _ hrun c₀ s₀ kk rfl).elim
        | sync =>
          refine shape_around hO hA (Or.inr ⟨_, rfl, rfl, fun a ha => ?_⟩)
          simp only [List.mem_map, List.mem_flatMap] at ha
          obtain ⟨b, ⟨op, hop, hb⟩, rfl⟩ := ha
          exact BOp.leaving_of_noLeave (hsp c₀ s₀ kk rfl op hop) b hb
      | _ => exact shape_around hO hA (Or.inl rfl)

/-- **A move from a configuration that admits its controls has the step shape**
(`Prog.EmitsOk.move`'s argument). -/
theorem move_shape_of_good (hm : ModOk m) {po : POrc} {k k' : GCfg pk} {i : Tid}
    {l : List (Ev Event BAcc)} {res : Except (Fault Outcome) Unit} (hc : k.CtlOk CtlLog)
    (hmv : FVM.Concurrency.move (tprogG (H := GMem pk) cfg m) po k i =
      some (.ret l (res, k'))) :
    Lab.GrpReadsFirst (l.filterMap (llvmBinding sm race obs).lab) ∧
      UpdOne (l.filterMap (llvmBinding sm race obs).lab) := by
  have h1 : ∀ l : List (Ev Event BAcc), l.length ≤ 1 →
      Lab.GrpReadsFirst (l.filterMap (llvmBinding sm race obs).lab) ∧
        UpdOne (l.filterMap (llvmBinding sm race obs).lab) := fun _ h1 =>
    ⟨Binding.grpReadsFirst_of_length h1,
      updOne_of_length (Nat.le_trans (List.length_filterMap_le _ _) h1)⟩
  unfold FVM.Concurrency.move at hmv
  cases hth : k.get i with
  | none => rw [hth] at hmv; cases hmv
  | some th =>
    rw [hth] at hmv
    dsimp only at hmv
    cases hst : th.status with
    | done r => rw [hst] at hmv; cases hmv
    | run c =>
      rw [hst] at hmv
      simp only [Option.some.injEq] at hmv
      cases hr : ((tprogG (H := GMem pk) cfg m).step i c).run (po.thr i)
          (k.stateOf (tprogG (H := GMem pk) cfg m) th) with
      | div s => rw [hr] at hmv; cases hmv
      | ret l₀ x =>
        rw [hr] at hmv
        obtain ⟨r, s₁⟩ := x
        exact step_shape_answer hm ((hc.ctlOkAt i).run hth hst) hr hmv
    | blocked w =>
      rw [hst] at hmv
      dsimp only at hmv
      refine h1 l ?_
      cases w with
      | join u g => obtain ⟨pe, hl, -⟩ := Cfg.resume_join_evs hmv; rw [hl]; simp
      | detach u c => obtain ⟨pe, hl, -⟩ := Cfg.resume_detach_evs hmv; rw [hl]; simp
      | cond q c =>
        simp only [Cfg.resume] at hmv
        split at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hmv
          obtain ⟨rfl, -, -⟩ := hmv; simp
        · cases hmv
      | bar q =>
        have h' : k.barMove i th q = some (.ret l (res, k')) := hmv
        cases res with
        | error f => obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err h'; simp
        | ok u => cases u; obtain ⟨pe, st, rfl, -⟩ := Cfg.barMove_ok h'; simp

/-- **The start of a run admits its control**, its setup appending a step's shape. -/
theorem gThreadsInit_good {setup : MG (GMem pk) CallTarget} (hset : LogS Shp.sh setup) :
    (gThreadsInit pk setup).CtlOk CtlLog :=
  Cfg.init_ctlOk _ _ hset

/-- **Every move of a run that ends at its first fault has the step shape**, from a start whose
setup appends a step's shape, in a module `ModOk` admits: the steps' shape, asked of the steps
the runs make. -/
theorem stopMoves_shape (hm : ModOk m) {po : POrc} {setup : MG (GMem pk) CallTarget}
    (hset : LogS Shp.sh setup) {ms : List (Tid × List (Ev Event BAcc))}
    (hms : StopMoves (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup) ms) :
    ∀ mv ∈ ms, Lab.GrpReadsFirst (mv.2.filterMap (llvmBinding sm race obs).lab) ∧
      UpdOne (mv.2.filterMap (llvmBinding sm race obs).lab) := by
  have hc₀ := gThreadsInit_good (pk := pk) hset
  obtain ⟨ms₀, k, k', i, l, f, hm', -, he, rfl⟩ := hms
  have h₀ : ∀ {k₀' k : GCfg pk} {ms : List (Tid × List (Ev Event BAcc))},
      ReachMoves (tprogG (H := GMem pk) cfg m) po k₀' ms k → k₀'.CtlOk CtlLog →
      ∀ mv ∈ ms, Lab.GrpReadsFirst (mv.2.filterMap (llvmBinding sm race obs).lab) ∧
        UpdOne (mv.2.filterMap (llvmBinding sm race obs).lab) := by
    intro k₀' k ms hr hc
    induction hr with
    | refl => intro _ h; cases h
    | tail hr' hs ih =>
      intro mv hmv
      rcases List.mem_append.mp hmv with hmv | hmv
      · exact ih mv hmv
      · rw [List.mem_singleton.mp hmv]
        exact move_shape_of_good hm (ReachMoves.good hm hr' hc) hs
  have hcg := ReachMoves.good hm hm' hc₀
  intro mv hmv
  rcases List.mem_append.mp hmv with hmv | hmv
  · exact h₀ hm' hc₀ mv hmv
  · rw [List.mem_singleton.mp hmv]
    exact move_shape_of_good hm hcg he

/-- **Under truncation the whole-run judgement reports the undefined behaviour the in-order one
does, re-ordering whole steps, with the steps' shape proved** (`stopMoves_shape`,
`Binding.reports_stop_whole_iff_blocks_of`, the moves acyclic along `po ∪ rf` by
`blockAcyclic_sameAcc`): for a module `ModOk` admits (decided by
`Module.logOk`), a setup appending a step's shape (`entrySetup` writes only), a truncation-exact
model that reads only events, the closure under facet re-orderings of whole moves and graphs acyclic up to
their writing accesses. -/
theorem llvm_reports_stop_whole_iff_logShape (hm : ModOk m) {po : POrc}
    {setup : MG (GMem pk) CallTarget} (hset : LogS Shp.sh setup) (hte : sm.TruncExact)
    (hext : ReadsEvents sm.cons)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
      (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
    (hga : LlvmGrpAcyclic sm race obs pk cfg m po setup) :
    PostUB.Reports (ε := Outcome) .stop (llvmBinding sm race obs).wholeModel
        (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmBinding sm race obs).runModel
        (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup) :=
  Binding.reports_stop_whole_iff_blocks_of (tprogG_noBarReq cfg m) hcl (fun _ h => h.tagged)
    (fun _ h => Binding.failsAlone_of_stopMoves h) hte hext llvm_thr_injective
    fun ms hms hw => by
      have hR' := stopMoves_shape (sm := sm) (race := race) (obs := obs) hm hset hms
      obtain ⟨hG, hmv⟩ := stopMoves_greaches (sm := sm) (race := race) (obs := obs) pk cfg m hms
      -- The moves' graph has no causal edge: the thread program requests no barrier, no detach
      -- and orders its spawns, so along `porfcStep` is along `porfStep`.
      obtain ⟨_, _, -, hf⟩ := hms.faultRun
      have hnc : ∀ a c, ¬ ((llvmBinding sm race obs).graph (logOf ms)).cau a c := by
        intro a c hc
        rw [Graph.cau_eq_empty_of (Binding.not_has_isCausal
          (hf.stop_syncSpawns (tprogG_syncSpawns cfg m))
          (hf.stop_noDetach (tprogG_noDetachReq cfg m) (Cfg.init_noDetach _ _ _))
          (hf.stop_noBar (tprogG_noBarReq cfg m) (Cfg.init_noBarWait _ _ _)))] at hc
        exact hc
      exact Binding.blockStepVia_acyclic_mono (fun a c h => h.elim id fun hc => absurd hc (hnc a c))
        (blockAcyclic_sameAcc hms.tagged (fun mv h => (hR' mv h).1) (fun mv h => (hR' mv h).2)
          hG hmv hw.1 (hga ms hms hw))

end

/-- **Under SC, with the steps' shape proved** (`llvm_reports_stop_whole_iff_logShape`,
`llvmSC_grpAcyclic_updRaceFree`): the closure and no read-modify-write racing with what it reads at
a later byte are left. -/
theorem llvmSC_reports_stop_whole_iff_logShape {O : Type} {obs : Event → Option O}
    {rs : RE ByteMode ByteLoc Byte O} (hrs : rs.Back) (hm : ModOk m) {po : POrc}
    {setup : MG (GMem pk) CallTarget} (hset : LogS Shp.sh setup)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
      (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
    (hfree : LlvmStopGraphs llvmSCModel RaceRule.none obs pk cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G)) :
    PostUB.Reports (ε := Outcome) .stop (llvmSC obs).wholeModel (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmSC obs).runModel (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk setup) :=
  llvm_reports_stop_whole_iff_logShape hm hset llvmSC_truncExact (Cat.readsEvents_init _ _ _) hcl
    (llvmSC_grpAcyclic_updRaceFree pk cfg m hrs hfree)

/-- **Under RC11 over `rs`, with the steps' shape proved** (`llvmRC11_grpAcyclic_raceFree`). -/
theorem llvmRC11_reports_stop_whole_iff_logShape {O : Type} (rs : RE ByteMode ByteLoc Byte O)
    (hrs : rs.Back) {obs : Event → Option O} (hm : ModOk m) {po : POrc}
    {setup : MG (GMem pk) CallTarget} (hset : LogS Shp.sh setup)
    (hcl : StopBlockClosedBy (ε := Outcome) SameFacetBlocks
      (StopMoves (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
      (tprogG (H := GMem pk) cfg m) po (gThreadsInit pk setup))
    (hfree : LlvmStopGraphs (llvmRC11Model rs) RaceRule.none obs pk cfg m po setup
      fun G => UpdRaceFree G ((RC11.hb rs).den G) ∧ JointFirstRaceFree G ((RC11.hb rs).den G)) :
    PostUB.Reports (ε := Outcome) .stop (llvmRC11 rs obs).wholeModel (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk setup) ↔
      PostUB.Reports (ε := Outcome) .arb (llvmRC11 rs obs).runModel (tprogG (H := GMem pk) cfg m) po
        (gThreadsInit pk setup) :=
  llvm_reports_stop_whole_iff_logShape hm hset (llvmRC11_truncExact rs) (Cat.readsEvents_init _ _ _)
    hcl (llvmRC11_grpAcyclic_raceFree pk cfg m rs hrs hfree)

end Bridge

end LLVM2Lean.IR

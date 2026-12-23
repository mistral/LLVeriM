import FVM.Core.Trace.Map
import FVM.Libraries.Concurrency.Pool.Events.Run

/-!
# The run of a computation of the trace base

A pool's run is one computation of the trace base `T` (`Pool.Run`): it halts with a finite
trace (`ret l a`), or carries the stream it has emitted so far (`div s`). A model of runs judges a
`Run`: a finite log or an infinite stream known everywhere (docs: pool, "Models of runs").
This module is the bridge between the two (docs: graph of a pool run, "The run of a stream").

* **The known part of a stream** (`known s`): the stream up to its first gap. It is the trace base's
  filter with every event passing (`Str.filterMap some`), so it has no gaps whatever `s` is, it is
  monotone and continuous, and it is `s` itself on a stream without gaps (`known_of_gapFree`). A
  stream of the trace base may have gaps (a `div` value written by hand); the trace of a fixpoint of
  steps without gaps has none (`T.iter_gapFree`), so the bridge loses nothing on the pool's runs.
* **The run of a stream** (`Run.ofStr s`), defined classically: the known part of `s`, as a
  finite log when it has a last index, as an infinite stream otherwise. **The run of a
  computation** (`Run.ofT x`) is the run of its events: a halting run is its finite trace
  (`Run.ofT_ret`), a silent divergence after the trace `l` is the finite log `l`
  (`Run.ofT_div_ofList`), a divergence known everywhere is that infinite stream
  (`Run.ofT_div_total`). Conversely a run is the run of its stream (`Run.toStr`,
  `Run.ofStr_toStr`).
* **Prefixes.** The finite prefixes of `Run.ofStr s` are exactly the known prefixes of `s`
  (`Run.ofStr_isPrefix`). So a safety model (`IsSafety`, equivalently a past-determined one)
  accepts the run of a computation iff it accepts every known prefix of its trace
  (`IsSafety.ofStr_iff`): a run that diverges is judged by its finite approximants, which is what
  the pool's bounded runs produce (`runN`).

A model that is not a safety property (load buffering) needs the whole infinite stream, which
`Run.ofStr` gives it; such a model is not decided by any finite approximant.
-/

namespace FVM.Concurrency

open FVM Lean.Order

variable {E : Type}

/-! ## The known part of a stream -/

/-- The known part of a stream: its indices up to the first gap, nothing after. -/
noncomputable def _root_.FVM.Str.known (s : Str E) : Str E := Str.filterMap some s

theorem known_gapFree (s : Str E) : (Str.known s).GapFree := Str.filterMap_gapFree _ s

/-- Index `k` of the known part is index `k` of the stream, when every index up to it is
known. -/
theorem known_apply {s : Str E} {k : Nat} {x : E} :
    Str.known s k = some x ↔ (∃ l, Str.take? s (k + 1) = some l) ∧ s k = some x := by
  unfold Str.known
  rw [Str.filterMap_apply]
  constructor
  · rintro ⟨n, l, hl, hx⟩
    rw [List.filterMap_some] at hx
    have hlen := Str.take?_length hl
    have hk : k < n := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
    refine ⟨?_, by rw [← Str.take?_get hl k hk]; exact hx⟩
    exact Str.take?_of_known fun i hi => ⟨_, (Str.take?_get hl i (by omega)).symm.trans
      (List.getElem?_eq_getElem (by omega))⟩
  · rintro ⟨⟨l, hl⟩, hx⟩
    refine ⟨k + 1, l, hl, ?_⟩
    rw [List.filterMap_some, Str.take?_get hl k (Nat.lt_succ_self k), hx]

/-- The known prefixes of the known part are those of the stream. -/
theorem take?_known (s : Str E) : ∀ n, Str.take? (Str.known s) n = Str.take? s n
  | 0 => rfl
  | n + 1 => by
    apply Option.ext
    intro L
    rw [Str.take?_succ, Str.take?_succ, take?_known s n]
    constructor
    · rintro ⟨L₀, e, h₀, he, rfl⟩
      exact ⟨L₀, e, h₀, (known_apply.mp he).2, rfl⟩
    · rintro ⟨L₀, e, h₀, he, rfl⟩
      refine ⟨L₀, e, h₀, known_apply.mpr ⟨⟨L₀ ++ [e], ?_⟩, he⟩, rfl⟩
      exact Str.take?_succ.mpr ⟨L₀, e, h₀, he, rfl⟩

/-- On a stream without gaps, the known part is the stream. -/
theorem known_of_gapFree {s : Str E} (hs : s.GapFree) : Str.known s = s := by
  have := Str.filterMap_of_total (f := some) (g := id) hs fun _ _ _ => rfl
  rw [Str.known, this]
  funext n
  show (s n).map id = s n
  cases s n <;> rfl

theorem ofList_injective {l l' : List E} (h : Str.ofList l = Str.ofList l') : l = l' :=
  List.ext_getElem? fun n => by rw [← Str.ofList_apply, ← Str.ofList_apply, h]

/-! ## The run of a stream and of a computation -/

open Classical in
/-- **The run of a stream**: its known part, as a finite log when that has a last index, as an
infinite stream otherwise. -/
noncomputable def Run.ofStr (s : Str E) : Run E :=
  if h : ∀ n, (Str.known s n).isSome then .inf fun n => (Str.known s n).get (h n)
  else .fin (if h' : ∃ l, Str.known s = Str.ofList l then Classical.choose h' else [])

/-- **The run of a computation of the trace base**: the run of its events. -/
noncomputable def Run.ofT {α : Type} (x : T E α) : Run E := Run.ofStr x.events

/-- The run of a stream known everywhere is that stream. -/
theorem Run.ofStr_total {s : Str E} (h : ∀ n, (s n).isSome) :
    Run.ofStr s = .inf fun n => (s n).get (h n) := by
  have hs : s.GapFree := fun n hn => by have := h n; rw [hn] at this; cases this
  have hk : ∀ n, (Str.known s n).isSome := by rw [known_of_gapFree hs]; exact h
  unfold Run.ofStr
  split
  · congr 1
    funext n
    simp only [known_of_gapFree hs]
  · contradiction

/-- The run of a stream whose known part is a finite trace is that trace. -/
theorem Run.ofStr_of_known {s : Str E} {l : List E} (hl : Str.known s = Str.ofList l) :
    Run.ofStr s = .fin l := by
  have hnt : ¬ ∀ n, (Str.known s n).isSome := fun h =>
    DivPost.not_eventful_ofList l fun n hn => by have := h n; rw [hl, hn] at this; cases this
  unfold Run.ofStr
  split
  · contradiction
  · split
    · rename_i he
      congr 1
      exact ofList_injective ((Classical.choose_spec he).symm.trans hl)
    · rename_i he
      exact absurd ⟨l, hl⟩ he

/-- The run of a finite trace is that trace. -/
theorem Run.ofStr_ofList (l : List E) : Run.ofStr (Str.ofList l) = .fin l :=
  Run.ofStr_of_known (known_of_gapFree (Str.gapFree_ofList l))

@[simp] theorem Run.ofT_ret {α : Type} (l : List E) (a : α) : Run.ofT (T.ret l a) = .fin l :=
  Run.ofStr_ofList l

/-- A silent divergence after the trace `l` is the finite log `l`. -/
theorem Run.ofT_div_ofList {α : Type} (l : List E) :
    Run.ofT (T.div (Str.ofList l) : T E α) = .fin l :=
  Run.ofStr_ofList l

/-- A divergence known everywhere is that infinite stream. -/
theorem Run.ofT_div_total {α : Type} {s : Str E} (h : ∀ n, (s n).isSome) :
    Run.ofT (T.div s : T E α) = .inf fun n => (s n).get (h n) :=
  Run.ofStr_total h

/-- The stream of a run: a finite log, then nothing; an infinite stream, known
everywhere. -/
def Run.toStr : Run E → Str E
  | .fin L => Str.ofList L
  | .inf s => fun n => some (s n)

/-- **A run is the run of its stream.** -/
theorem Run.ofStr_toStr (ρ : Run E) : Run.ofStr ρ.toStr = ρ := by
  cases ρ with
  | fin L => exact Run.ofStr_ofList L
  | inf s =>
    rw [Run.toStr, Run.ofStr_total (fun _ => rfl)]
    rfl

/-! ## Prefixes -/

/-- `L` is a finite prefix of the run. -/
def Run.IsPrefix : Run E → List E → Prop
  | .fin L', L => L <+: L'
  | .inf s, L => L = Run.pre s L.length

theorem take?_ofList_iff {l L : List E} {n : Nat} :
    Str.take? (Str.ofList l) n = some L ↔ L <+: l ∧ L.length = n := by
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := Str.take?_ofList_prefix h
    exact ⟨List.prefix_append _ _, Str.take?_length h⟩
  · rintro ⟨⟨r, rfl⟩, rfl⟩
    obtain ⟨L', hL'⟩ := Str.take?_of_known (s := Str.ofList (L ++ r)) (n := L.length) fun i hi =>
      ⟨(L ++ r)[i]'(by simp; omega), by rw [Str.ofList_apply]; exact List.getElem?_eq_getElem _⟩
    rw [hL']
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L.length
    · rw [Str.take?_get hL' i hi, Str.ofList_apply, List.getElem?_append_left hi]
    · rw [List.getElem?_eq_none (by rw [Str.take?_length hL']; omega),
        List.getElem?_eq_none (by omega)]

theorem take?_total {s : Str E} (h : ∀ n, (s n).isSome) (n : Nat) :
    Str.take? s n = some (Run.pre (fun n => (s n).get (h n)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Str.take?_succ.mpr ⟨_, (s n).get (h n), ih, Option.some_get (h n) |>.symm, rfl⟩]
    rfl

/-- **The finite prefixes of the run of a stream are its known prefixes.** -/
theorem Run.ofStr_isPrefix (s : Str E) (L : List E) :
    (Run.ofStr s).IsPrefix L ↔ Str.take? s L.length = some L := by
  rw [← take?_known s]
  rcases (known_gapFree s).cases with ⟨l, hl⟩ | ht
  · rw [Run.ofStr_of_known hl, hl, take?_ofList_iff]
    simp [Run.IsPrefix]
  · have ht' : ∀ n, (Str.known s n).isSome := fun n => Option.isSome_iff_ne_none.mpr (ht n)
    have hr : Run.ofStr s = .inf fun n => (Str.known s n).get (ht' n) := by
      unfold Run.ofStr
      split
      · rfl
      · contradiction
    rw [hr, take?_total ht' L.length]
    simp only [Run.IsPrefix, Option.some.injEq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **A safety model judges a run by its finite prefixes.** -/
theorem IsSafety.iff_prefixes {M : RunModel E} (hM : IsSafety M) (ρ : Run E) :
    M ρ ↔ ∀ L, ρ.IsPrefix L → M (.fin L) := by
  obtain ⟨_, hpc, hinf⟩ := hM
  cases ρ with
  | fin L' =>
    refine ⟨fun h L ⟨r, hr⟩ => hpc L r (hr ▸ h), fun h => h L' (List.prefix_refl L')⟩
  | inf s =>
    rw [hinf]
    refine ⟨fun h L hL => ?_, fun h n => h _ (by simp [Run.IsPrefix])⟩
    rw [hL]; exact h _

/-- **A safety model accepts the run of a stream iff it accepts every known prefix of it.** For
a pool run, these are the traces of its finite approximants. -/
theorem IsSafety.ofStr_iff {M : RunModel E} (hM : IsSafety M) (s : Str E) :
    M (Run.ofStr s) ↔ ∀ n L, Str.take? s n = some L → M (.fin L) := by
  rw [hM.iff_prefixes]
  refine ⟨fun h n L hL => h L ((Run.ofStr_isPrefix s L).mpr (Str.take?_length hL ▸ hL)),
    fun h L hL => h _ L ((Run.ofStr_isPrefix s L).mp hL)⟩

end FVM.Concurrency

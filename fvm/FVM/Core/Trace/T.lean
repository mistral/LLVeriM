import FVM.Core.Order

/-!
# The trace base `T`

`T E α` is a base that records the events of a run (docs: bases, "The trace base T"): a run
either halts with a finite trace of events of type `E` and a value (`ret l a`), or has no value,
yet or ever, and carries the trace emitted so far as a partial stream (`div s`). The order is
trace extension:

* `div s ⊑ div s'` iff `s ⊑ s'` index by index (indices only get filled);
* `div s ⊑ ret l a` iff every event `s` knows is the event of `l` at that index
  (`s ⊑ Str.ofList l`);
* `ret l a` is maximal.

A least fixpoint therefore keeps the trace of a diverging run, including an infinite one, without a
coinductive type: the infinite trace is a function `Nat → Option E`. The log base
(`LogBase E := StateT (List E) Option`) keeps the events of a halted run in its state, but a
diverging run is `none` there and loses them; a writer of lists over `Option` is the same case.
Two other bases fail too: a list of events beside an `Option` result, ordered by extension, has no
supremum for the chain of a run that emits forever, and a stream beside an `Option` result is not a
lawful monad (docs: bases, "Why a divergence keeps its partial trace").

The monad and order instances are proved here: `Monad`, `LawfulMonad`, `PartialOrder`, `CCPO`
(with `csup_cases`: a chain's supremum is one of its elements or the `div` of the index-wise
supremum, and `events_csup`: its trace is the supremum of the traces), `MonoBind`, `MonadTail` and
`BindAdm` (docs: bases, "The type classes of T").
`Stuck`, `WPMonad`, `PartialWP` and the result view are in `FVM.Core.Trace.Fuel`,
`FVM.Core.Trace.WP`, `FVM.Core.Trace.Partial` and `FVM.Core.Trace.View`. The event type is a
parameter, which a language chooses.

No command of `T` (`pure`, bind, `emit`) gives a `div`: it comes from fixpoints, from `stuck`
(`FVM.Core.Trace.Fuel`), or from a step written as one. `T` has no `failure`, and outcomes are
exceptions of an outer `ExceptT`.

**Credits.** A denotation that carries the events of a run follows Vellvm, whose interpreted
interaction trees re-emit external events, and the order of `T` on traces without gaps is that of
terminated lazy lists (Lochbihler and Hölzl) (docs: credits, "The trace layer"). The representation
of `T`, an inductive sum with a partial stream that may have gaps, ordered index by index, as a base
with every type class of the layers, is FVM's own (docs: credits, "Original to FVM").
-/

open Lean.Order

namespace FVM

/-- A partial stream of events: the event at index `n` is known (`some e`) or not produced
(`none`). Ordered index by index by the flat order of `Option`, so a stream grows by filling
indices. The trace of a diverging run is such a stream, finite or infinite. -/
abbrev Str (E : Type) := Nat → Option E

namespace Str

variable {E : Type}

/-- The stream with no known index: the trace of a run that has emitted nothing. It is the
bottom of the order. -/
def empty : Str E := fun _ => none

/-- `prepend l s`: the finite trace `l`, then `s`. -/
def prepend : List E → Str E → Str E
  | [], s => s
  | e :: l, s => fun
    | 0 => some e
    | n + 1 => prepend l s n

/-- The stream of a finite trace: `l`, then nothing. -/
def ofList (l : List E) : Str E := prepend l empty

@[simp] theorem empty_apply (n : Nat) : (empty : Str E) n = none := rfl
@[simp] theorem prepend_nil (s : Str E) : prepend [] s = s := rfl
@[simp] theorem prepend_cons_zero (e : E) (l : List E) (s : Str E) :
    prepend (e :: l) s 0 = some e := rfl
@[simp] theorem prepend_cons_succ (e : E) (l : List E) (s : Str E) (n : Nat) :
    prepend (e :: l) s (n + 1) = prepend l s n := rfl

@[simp] theorem prepend_append (l l' : List E) (s : Str E) :
    prepend l (prepend l' s) = prepend (l ++ l') s := by
  induction l with
  | nil => rfl
  | cons e l ih => funext n; cases n <;> simp [ih]

/-- Index-wise reading of `prepend`. -/
theorem prepend_apply (l : List E) (s : Str E) (n : Nat) :
    prepend l s n = if n < l.length then l[n]? else s (n - l.length) := by
  induction l generalizing n with
  | nil => simp
  | cons e l ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih, Nat.add_sub_add_right]

theorem prepend_apply_of_lt {l : List E} {n : Nat} (h : n < l.length) (s : Str E) :
    prepend l s n = l[n]? := by
  rw [prepend_apply]; simp [h]

theorem prepend_apply_of_le {l : List E} {n : Nat} (h : l.length ≤ n) (s : Str E) :
    prepend l s n = s (n - l.length) := by
  rw [prepend_apply]; simp [Nat.not_lt.mpr h]

theorem ofList_apply (l : List E) (n : Nat) : ofList l n = l[n]? := by
  rw [ofList, prepend_apply]
  split
  · rfl
  · next h => simp [List.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- The order on streams, index by index: every known index keeps its event. -/
theorem le_iff {s t : Str E} : s ⊑ t ↔ ∀ n e, s n = some e → t n = some e := by
  constructor
  · intro h n e hs
    have h' := h n
    change FlatOrder.rel (b := (none : Option E)) (s n) (t n) at h'
    rw [hs] at h'
    generalize t n = y at h'
    cases h'; rfl
  · intro h n
    change FlatOrder.rel (b := (none : Option E)) (s n) (t n)
    cases hs : s n with
    | none => exact FlatOrder.rel.bot
    | some e => rw [h n e hs]; exact FlatOrder.rel.refl

theorem empty_le (t : Str E) : (empty : Str E) ⊑ t :=
  le_iff.mpr fun _ _ h => by cases h

theorem prepend_mono (l : List E) {s s' : Str E} (h : s ⊑ s') : prepend l s ⊑ prepend l s' := by
  induction l with
  | nil => exact h
  | cons e l ih =>
    intro n; cases n
    · exact PartialOrder.rel_refl
    · exact ih _

/-- A finite trace is below every stream that starts with it. -/
theorem ofList_le_prepend (l : List E) (s : Str E) : ofList l ⊑ prepend l s :=
  prepend_mono l (empty_le s)

/-- The supremum of a chain of streams is known at `n` only if some element of the chain is. -/
theorem csup_eq_some {c : Str E → Prop} (hc : chain c) {n : Nat} {e : E}
    (h : CCPO.csup hc n = some e) : ∃ s, c s ∧ s n = some e :=
  admissible_apply (β := fun _ : Nat => Option E)
    (fun _ y => y = some e → ∃ s, c s ∧ s n = some e) n
    (Option.admissible_eq_some _ e) c hc (fun s hs hsn => ⟨s, hs, hsn⟩) h

end Str

/-- The trace base: a run that halted, with its finite trace and value, or a run with no value
(yet, or ever) and the partial stream it has emitted. -/
inductive T (E : Type) (α : Type) where
  /-- A run that halted: the finite trace `l` and the value `a`. -/
  | ret (l : List E) (a : α)
  /-- No value: the trace so far. The least fixpoint of a diverging loop is `div` of its whole
  (possibly infinite) trace. -/
  | div (s : Str E)

namespace T

variable {E α β γ : Type}

instance instInhabited : Inhabited (T E α) := ⟨.div Str.empty⟩

/-- Prepend a finite trace to a run. -/
def prepend (l : List E) : T E α → T E α
  | ret l' a => ret (l ++ l') a
  | div s => div (Str.prepend l s)

/-- Bind runs the continuation on a value and prepends the trace that produced it; a run with
no value has no continuation. -/
protected def bind (x : T E α) (f : α → T E β) : T E β :=
  match x with
  | ret l a => prepend l (f a)
  | div s => div s

instance instMonad : Monad (T E) where
  pure a := ret [] a
  bind := T.bind

/-- The one command of the base: emit the event `e`. -/
def emit (e : E) : T E Unit := ret [e] ()

/-- The trace of a run as a stream: finite for `ret`, the partial stream for `div`. -/
def events : T E α → Str E
  | ret l _ => Str.ofList l
  | div s => s

/-- The run that halted, if it is one. Executable: a fixpoint that halts computes, a diverging
one does not return (as with `Option`). -/
def toOption : T E α → Option (List E × α)
  | ret l a => some (l, a)
  | div _ => none

@[simp] theorem pure_eq (a : α) : (pure a : T E α) = ret [] a := rfl
@[simp] theorem ret_bind (l : List E) (a : α) (f : α → T E β) :
    (ret l a >>= f) = prepend l (f a) := rfl
@[simp] theorem div_bind (s : Str E) (f : α → T E β) : (div s >>= f) = div s := rfl
@[simp] theorem prepend_ret (l l' : List E) (a : α) : prepend l (ret l' a) = ret (l ++ l') a := rfl
@[simp] theorem prepend_div (l : List E) (s : Str E) :
    prepend l (div s : T E α) = div (Str.prepend l s) := rfl
@[simp] theorem emit_bind (e : E) (f : Unit → T E β) : (emit e >>= f) = prepend [e] (f ()) := rfl

@[simp] theorem prepend_nil (x : T E α) : prepend [] x = x := by
  cases x <;> simp

@[simp] theorem prepend_prepend (l l' : List E) (x : T E α) :
    prepend l (prepend l' x) = prepend (l ++ l') x := by
  cases x <;> simp

theorem prepend_bind (l : List E) (y : T E α) (g : α → T E β) :
    (prepend l y >>= g) = prepend l (y >>= g) := by
  cases y <;> simp

instance instLawfulMonad : LawfulMonad (T E) := LawfulMonad.mk' (T E)
  (id_map := fun x => by cases x <;> simp [Functor.map, T.bind])
  (pure_bind := fun a f => by simp)
  (bind_assoc := fun x f g => by
    cases x with
    | ret l a => exact prepend_bind l (f a) g
    | div s => rfl)

/-- Mapping a run that halted maps its value and keeps its trace. -/
theorem map_ret (f : α → β) (l : List E) (a : α) : f <$> (ret l a : T E α) = ret l (f a) := by
  rw [map_eq_pure_bind, ret_bind]; simp

/-- If `prepend l y` halted with `p`, then `y` halted with `p`, and its trace is what follows `l`.
Inverts a bind of a halted run (`ret_bind`). -/
theorem prepend_eq_ret {l l' : List E} {y : T E α} {p : α} (h : prepend l y = .ret l' p) :
    ∃ l₂, y = .ret l₂ p ∧ l' = l ++ l₂ := by
  cases y with
  | ret l₂ q => cases h; exact ⟨l₂, rfl, rfl⟩
  | div d => cases h

/-- If `prepend l y` is a `div`, then `y` is a `div`, and the stream is `l` followed by `y`'s. -/
theorem prepend_eq_div {l : List E} {y : T E α} {d : Str E}
    (h : prepend l y = .div d) : ∃ d', y = .div d' ∧ d = Str.prepend l d' := by
  cases y with
  | ret l₂ q => cases h
  | div d' => cases h; exact ⟨d', rfl, rfl⟩

@[simp] theorem events_ret (l : List E) (a : α) : (ret l a).events = Str.ofList l := rfl
@[simp] theorem events_div (s : Str E) : (div s : T E α).events = s := rfl

theorem events_prepend (l : List E) (x : T E α) :
    (prepend l x).events = Str.prepend l x.events := by
  cases x <;> simp [Str.ofList]

/-! ## Order -/

/-- Trace extension: a run is below another that knows more of the same trace. -/
inductive Le : T E α → T E α → Prop
  /-- A run that halted is below itself. -/
  | ret (l : List E) (a : α) : Le (ret l a) (ret l a)
  /-- A divergence is below a run that halted with a trace that extends its own. -/
  | divRet (s : Str E) (l : List E) (a : α) : s ⊑ Str.ofList l → Le (div s) (ret l a)
  /-- Divergences are ordered by their traces. -/
  | div (s s' : Str E) : s ⊑ s' → Le (div s) (div s')

instance instPartialOrder : PartialOrder (T E α) where
  rel := Le
  rel_refl {x} := by cases x <;> constructor; exact PartialOrder.rel_refl
  rel_trans {x y z} h₁ h₂ := by
    cases h₁ with
    | ret => exact h₂
    | divRet s l a h => cases h₂; exact .divRet s l a h
    | div s s' h => cases h₂ with
      | divRet _ l a h' => exact .divRet s l a (PartialOrder.rel_trans h h')
      | div _ s'' h' => exact .div s s'' (PartialOrder.rel_trans h h')
  rel_antisymm {x y} h₁ h₂ := by
    cases h₁ with
    | ret => rfl
    | divRet => cases h₂
    | div s s' h => cases h₂ with
      | div _ _ h' => rw [PartialOrder.rel_antisymm h h']

/-- A run that halted is maximal. -/
theorem eq_of_ret_le {l : List E} {a : α} {y : T E α} (h : ret l a ⊑ y) : y = ret l a := by
  cases h; rfl

theorem div_le_div {s s' : Str E} : (div s : T E α) ⊑ div s' ↔ s ⊑ s' :=
  ⟨fun h => by cases h; assumption, fun h => .div s s' h⟩

theorem div_le_ret {s : Str E} {l : List E} {a : α} :
    (div s : T E α) ⊑ ret l a ↔ s ⊑ Str.ofList l :=
  ⟨fun h => by cases h; assumption, fun h => .divRet s l a h⟩

/-- A run with no value is below `y` iff every event its trace knows is in `y`'s trace at the same
index. -/
theorem div_le_iff {s : Str E} {y : T E α} : (div s : T E α) ⊑ y ↔ s ⊑ y.events := by
  cases y
  · exact div_le_ret
  · exact div_le_div

/-- `div Str.empty` is the bottom: no value and no event. The least fixpoint of a loop that never
leaves and never emits. -/
theorem bot_le (y : T E α) : (div Str.empty : T E α) ⊑ y :=
  div_le_iff.mpr (Str.empty_le _)

/-- A run that grows has a trace that grows. -/
theorem events_mono {x y : T E α} (h : x ⊑ y) : x.events ⊑ y.events := by
  cases h with
  | ret => exact PartialOrder.rel_refl
  | divRet _ _ _ hs => exact hs
  | div _ _ hs => exact hs

/-! ## Chain-completeness -/

/-- The streams of the `div` elements of a set of runs. -/
def divs (c : T E α → Prop) : Str E → Prop := fun s => c (div s)

theorem chain_divs {c : T E α → Prop} (hc : chain c) : chain (divs c) := by
  intro s s' hs hs'
  rcases hc _ _ hs hs' with h | h
  · exact .inl (div_le_div.mp h)
  · exact .inr (div_le_div.mp h)

open Classical in
/-- The supremum of a chain: an element that halted, if the chain has one (it is then the
chain's maximum), otherwise `div` of the index-wise supremum of the streams. -/
noncomputable def tsup (c : T E α → Prop) (hc : chain c) : T E α :=
  if h : ∃ x, c x ∧ ∃ l a, x = ret l a then Classical.choose h
  else div (CCPO.csup (chain_divs hc))

/-- A chain with no element that halted is all `div`. -/
theorem all_div_of_no_ret {c : T E α → Prop} (h : ¬ ∃ x, c x ∧ ∃ l a, x = ret l a) :
    ∀ z, c z → ∃ s, z = div s := by
  intro z hz
  cases z with
  | ret l a => exact absurd ⟨_, hz, l, a, rfl⟩ h
  | div s => exact ⟨s, rfl⟩

theorem tsup_is_sup (c : T E α → Prop) (hc : chain c) : is_sup c (tsup c hc) := by
  unfold tsup
  split
  next h =>
    obtain ⟨hx, l, a, hxe⟩ := Classical.choose_spec h
    generalize Classical.choose h = x at hx hxe
    subst hxe
    intro y
    constructor
    · intro hy z hz
      rcases hc _ _ hz hx with h' | h'
      · exact PartialOrder.rel_trans h' hy
      · rw [eq_of_ret_le h']; exact hy
    · intro hall; exact hall _ hx
  next h =>
    intro y
    constructor
    · intro hy z hz
      obtain ⟨s, rfl⟩ := all_div_of_no_ret h z hz
      exact PartialOrder.rel_trans (div_le_div.mpr (le_csup (chain_divs hc) hz)) hy
    · intro hall
      exact div_le_iff.mpr (csup_le (chain_divs hc) fun s hs => div_le_iff.mp (hall _ hs))

instance instCCPO : CCPO (T E α) where
  has_csup hc := ⟨tsup _ hc, tsup_is_sup _ hc⟩

theorem csup_eq {c : T E α → Prop} (hc : chain c) : CCPO.csup hc = tsup c hc :=
  is_sup_unique (CCPO.csup_spec hc) (tsup_is_sup c hc)

/-- The order's bottom (`Lean.Order.bot`) is `div Str.empty`. -/
theorem bot_eq : (Lean.Order.bot : T E α) = div Str.empty :=
  PartialOrder.rel_antisymm (Lean.Order.bot_le _) (bot_le _)

/-- **The supremum characterisation**, on which the admissibility criteria `adm_of_div` and
`adm_of_adm_div` rest: the supremum of a chain is one of its elements, or the chain is all `div`
and the supremum is `div` of the index-wise supremum of their streams. -/
theorem csup_cases {c : T E α → Prop} (hc : chain c) :
    c (CCPO.csup hc) ∨
      ((∀ z, c z → ∃ s, z = div s) ∧ CCPO.csup hc = div (CCPO.csup (chain_divs hc))) := by
  rw [csup_eq]
  unfold tsup
  split
  next h => exact .inl (Classical.choose_spec h).1
  next h => exact .inr ⟨all_div_of_no_ret h, rfl⟩

theorem chain_events {c : T E α → Prop} (hc : chain c) :
    chain (fun s => ∃ x, c x ∧ s = x.events) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rcases hc x y hx hy with h | h
  · exact .inl (events_mono h)
  · exact .inr (events_mono h)

/-- **The trace of a chain's supremum is the supremum of the traces**: `events` is continuous, so
whatever is read off a run's trace continuously is read off a least fixpoint as the supremum of
what is read off the chain. -/
theorem events_csup {c : T E α → Prop} (hc : chain c) :
    (CCPO.csup hc).events = CCPO.csup (chain_events hc) := by
  apply PartialOrder.rel_antisymm
  · rcases csup_cases hc with hin | ⟨_, heq⟩
    · exact le_csup (chain_events hc) ⟨_, hin, rfl⟩
    · rw [heq, events_div]
      apply csup_le
      intro s hs
      exact le_csup (chain_events hc) ⟨div s, hs, rfl⟩
  · apply csup_le
    rintro _ ⟨x, hx, rfl⟩
    exact events_mono (le_csup hc hx)

/-- **Admissibility criterion:** a predicate that holds on every `div` is admissible, since a
chain's supremum is one of its elements or a `div`. -/
theorem adm_of_div (Q : T E α → Prop) (hdiv : ∀ s, Q (div s)) : admissible Q := by
  intro c hc hall
  rcases csup_cases hc with hin | ⟨_, heq⟩
  · exact hall _ hin
  · rw [heq]; exact hdiv _

/-- A predicate is admissible on `T` if it is admissible on the streams of `div`: a chain's
supremum is one of its elements, or the `div` of the supremum of the chain's streams. -/
theorem adm_of_adm_div (Q : T E α → Prop) (hQ : admissible (fun s => Q (div s))) :
    admissible Q := by
  intro c hc hall
  rcases csup_cases hc with hin | ⟨_, heq⟩
  · exact hall _ hin
  · rw [heq]; exact hQ _ (chain_divs hc) fun s hs => hall _ hs

/-! ## Monotone bind, `MonadTail`, `BindAdm` -/

theorem div_le_prepend {s : Str E} {l : List E} (hs : s ⊑ Str.ofList l) (y : T E α) :
    (div s : T E α) ⊑ prepend l y := by
  rw [div_le_iff, events_prepend]
  exact PartialOrder.rel_trans hs (Str.ofList_le_prepend l _)

/-- Prepending a trace is monotone. -/
theorem prepend_mono (l : List E) {y y' : T E α} (h : y ⊑ y') : prepend l y ⊑ prepend l y' := by
  cases h with
  | ret => exact PartialOrder.rel_refl
  | divRet s l' b hs =>
    refine div_le_ret.mpr ?_
    rw [Str.ofList, ← Str.prepend_append]
    exact Str.prepend_mono l hs
  | div s s' hs => exact div_le_div.mpr (Str.prepend_mono l hs)

instance instMonoBind : MonoBind (T E) where
  bind_mono_left {α β a₁ a₂ f} h := by
    cases h with
    | ret => exact PartialOrder.rel_refl
    | divRet s l a hs => exact div_le_prepend hs _
    | div s s' hs => exact div_le_div.mpr hs
  bind_mono_right {α β a f₁ f₂} h := by
    cases a with
    | ret l x => exact prepend_mono l (h x)
    | div s => exact PartialOrder.rel_refl

instance instMonadTail : MonadTail (T E) where
  instCCPO _ := inferInstance
  bind_mono_right h := MonoBind.bind_mono_right h

/-- Bind is admissible in its first argument: a chain's supremum is one of its elements, or the
chain is all `div` and its supremum is the `div` of the supremum of their streams, in general a new
element; bind leaves a `div` unchanged. -/
theorem bind_adm (k : α → T E β) (c : T E β) :
    admissible (fun x : T E α => x >>= k ⊑ c) := by
  refine adm_of_adm_div _ ?_
  intro C hC hall
  show (div (CCPO.csup hC) : T E β) ⊑ c
  exact div_le_iff.mpr (csup_le _ fun s hs => div_le_iff.mp (hall _ hs))

instance instBindAdm : BindAdm (T E) := ⟨bind_adm⟩

/-- Lets `partial_fixpoint` see through an explicit `prepend` around a recursive call. -/
@[partial_fixpoint_monotone]
theorem monotone_prepend {δ : Sort _} [PartialOrder δ] (l : List E) (f : δ → T E α)
    (hf : monotone f) : monotone (fun x => prepend l (f x)) :=
  fun _ _ h => prepend_mono l (hf _ _ h)

end T

end FVM

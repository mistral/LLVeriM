import FVM.Core.Effects.Oracle

/-!
# Decoders: each choice into its allowed set

Every command of FVM other than `choose k` (`FVM/Core/Effects/Oracle.lean`) that reads an oracle
equals `choose k` followed by a decoder or by a branch on the answer. A **decoded choice** maps the
answer by a **decoder** `dec : Nat → α` into the choice's allowed set `Allowed : α → Prop`
(`decode`, equal to `dec <$> choose k` over a lawful base, `decode_eq_map`; docs: choice layer,
"Decoded choices"). Two properties make the decoder faithful (docs: choice layer, "Soundness and
completeness of a decoder"):

* **it lands in the set** (`∀ n, Allowed (dec n)`), which makes the specification over the allowed
  values sound (`decode_spec`): what holds of every allowed value holds of the decoded answer, at
  every oracle;
* **it is onto the set** (`∀ v, Allowed v → ∃ n, dec n = v`), which protects the model: every
  allowed value is taken under some oracle, and the decoder does not silently shrink the set. A
  property of every decoded answer then holds of every allowed value (`decode_complete`); since
  some oracle gives each answer at the counter, for a postcondition that does not read the oracles
  the precondition over the allowed values asks no more than correctness at every oracle
  (`decode_complete_wp`, in `DecoderSpecs`).

The decoders here cover two shapes of allowed set:

* a **finite set** (the payload of a NaN result, for instance): `decFin`, `decBool`, `decBV`, any
  value of a width, and `decList`, onto a non-empty list of candidates whose head is the default;
* a **bounded range**: `decLe`, `decGe`.

A third shape, one of several computations, has two commands of its own, which branch on the
answer instead of returning a decoded value: `either`, between two computations, and `chooseDef`,
among several definitions that the language treats as interchangeable. A program that must be
correct whichever way such a choice goes is specified by `either_spec` (the conjunction of the
branches' preconditions) or `chooseDef_spec` (every definition meets the specification).

An empty allowed set would make the specification over the allowed values vacuous: its
precondition would hold for every postcondition, `False` included (`empty_allowed_vacuous`). A
decoder cannot land in an empty set (`allowed_nonempty`), so the specification over the allowed
values, which asks for such a decoder, never ranges over one. A set computed during the run that
may be empty needs an outcome for the empty case, not a decoder.

The decoders' commands, and `either` and `chooseDef`, are generic, like `choose`, in the kind `k`
(a choice among definitions is internal, an external call's result is an environment answer), the
outcome type, the state and the base monad. The specifications over the allowed values are stated
on `SemM`, with `Prop`-valued assertions (`DecoderSpecs`).

**Credits.** Decoders into the allowed sets, with specifications over the allowed values, are FVM's
own (docs: credits, "Original to FVM").
-/

open Std.WP Lean.Order

namespace FVM

/-! ## Decoders into allowed sets -/

/-- One of `n` options (`n > 0`). -/
def decFin (n : Nat) (hn : 0 < n) (a : Nat) : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩

theorem decFin_surj (n : Nat) (hn : 0 < n) (v : Fin n) : ∃ a, decFin n hn a = v :=
  ⟨v.val, Fin.ext (Nat.mod_eq_of_lt v.isLt)⟩

/-- A boolean, for the "either" choices. -/
def decBool (n : Nat) : Bool := n % 2 == 1

theorem decBool_surj (b : Bool) : ∃ n, decBool n = b := by
  cases b
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Any value of width `w`. -/
def decBV (w : Nat) (n : Nat) : BitVec w := BitVec.ofNat w n

theorem decBV_surj (w : Nat) (v : BitVec w) : ∃ n, decBV w n = v :=
  ⟨v.toNat, BitVec.ofNat_toNat w v |>.trans (BitVec.setWidth_eq v)⟩

/-- Any value in `[0, hi]`. -/
def decLe (hi n : Nat) : Nat := n % (hi + 1)

theorem decLe_le (hi n : Nat) : decLe hi n ≤ hi :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem decLe_surj (hi m : Nat) (h : m ≤ hi) : ∃ n, decLe hi n = m :=
  ⟨m, Nat.mod_eq_of_lt (by omega)⟩

/-- Any value in `[lo, hi]` when `lo ≤ hi`, where it lands in the range (`decGe_range`); otherwise
always `lo`. -/
def decGe (lo hi n : Nat) : Nat := lo + n % (hi - lo + 1)

theorem decGe_range (lo hi n : Nat) (h : lo ≤ hi) :
    lo ≤ decGe lo hi n ∧ decGe lo hi n ≤ hi := by
  unfold decGe; have := Nat.mod_lt n (show 0 < hi - lo + 1 by omega); omega

theorem decGe_surj (lo hi m : Nat) (h1 : lo ≤ m) (h2 : m ≤ hi) :
    ∃ n, decGe lo hi n = m :=
  ⟨m - lo, by unfold decGe; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩

/-- One element of the non-empty list `d :: ds`, cyclically: a set of candidate values whose first
element is the default. Index 0 gives the head `d` (`decList_zero`). -/
def decList {α : Type} (d : α) (ds : List α) (n : Nat) : α :=
  (d :: ds)[n % (ds.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))

theorem decList_mem {α : Type} (d : α) (ds : List α) (n : Nat) : decList d ds n ∈ d :: ds :=
  List.getElem_mem _

theorem decList_surj {α : Type} {d : α} {ds : List α} {v : α} (h : v ∈ d :: ds) :
    ∃ n, decList d ds n = v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, by simp only [decList]; congr 1; exact Nat.mod_eq_of_lt (by simpa using hi)⟩

/-- Index 0 is the default, the head of the list. -/
@[simp] theorem decList_zero {α : Type} (d : α) (ds : List α) : decList d ds 0 = d := by
  simp [decList]

/-! ## Completeness: a decoder onto the set turns "∀ decoded answer" into "∀ allowed value" -/

/-- **Completeness** of a decoder: with a decoder onto `Allowed`, a property of every decoded
answer holds of every allowed value. Since some oracle gives each answer at the counter, a
postcondition that does not read the oracles and holds at every oracle holds of every decoded
answer; this lemma carries it to every allowed value, so the precondition over the allowed values
asks no more than correctness at every oracle (as triples: `decode_complete_wp`). -/
theorem decode_complete {α : Type} (dec : Nat → α) (Allowed : α → Prop)
    (hsurj : ∀ v, Allowed v → ∃ n, dec n = v) (P : α → Prop)
    (h : ∀ n, P (dec n)) : ∀ v, Allowed v → P v := by
  intro v hv; obtain ⟨n, rfl⟩ := hsurj v hv; exact h n

/-- A decoder that lands in `Allowed` shows that it is not empty, so the specification over the
allowed values (`decode_spec`, which asks for such a decoder) never ranges over an empty set. -/
theorem allowed_nonempty {α : Type} (dec : Nat → α) (Allowed : α → Prop)
    (hin : ∀ n, Allowed (dec n)) : ∃ v, Allowed v := ⟨dec 0, hin 0⟩

section Decode

open HasTicks

variable {ε σ α : Type} {m : Type → Type} [Monad m] [HasTicks σ]

/-- A decoded choice: read oracle `k` at its counter, advance the counter, decode. Written as the
function it is, like `choose`, so that its run is `pure` of the decoded answer by definition. -/
def decode (k : ChoiceKind) (dec : Nat → α) : ReaderT Orc (ExceptT ε (StateT σ m)) α :=
  fun o => ExceptT.mk fun s => pure (.ok (dec (o.get k (tick s k))), bump s k)

/-- Decoding with the identity decoder is the undecoded choice `choose k`. -/
theorem decode_id (k : ChoiceKind) :
    (decode k id : ReaderT Orc (ExceptT ε (StateT σ m)) Nat) = choose k := rfl

/-- A decoded choice is the decoder mapped over `choose`. -/
theorem decode_eq_map [LawfulMonad m] (k : ChoiceKind) (dec : Nat → α) :
    (decode k dec : ReaderT Orc (ExceptT ε (StateT σ m)) α) = dec <$> choose k := by
  funext o; apply ExceptT.ext; funext s
  simp only [decode, choose, ExceptT.run, ExceptT.mk, Functor.map, ExceptT.map]
  show _ = StateT.run (_ >>= _) s
  rw [StateT.run_bind]
  simp [StateT.run]
  rfl

theorem decode_run (k : ChoiceKind) (dec : Nat → α) (o : Orc) (s : σ) :
    ((decode k dec : ReaderT Orc (ExceptT ε (StateT σ m)) α) o).run s =
      pure (.ok (dec (o.get k (tick s k))), bump s k) := rfl

/-- One boolean from oracle `k`. -/
abbrev chooseBool (k : ChoiceKind) : ReaderT Orc (ExceptT ε (StateT σ m)) Bool := decode k decBool

/-- One of `n` options from oracle `k`. -/
abbrev chooseFin (k : ChoiceKind) (n : Nat) (hn : 0 < n) :
    ReaderT Orc (ExceptT ε (StateT σ m)) (Fin n) := decode k (decFin n hn)

/-- Any `w`-bit value from oracle `k`. -/
abbrev chooseBV (k : ChoiceKind) (w : Nat) : ReaderT Orc (ExceptT ε (StateT σ m)) (BitVec w) :=
  decode k (decBV w)

/-- Any value in `[0, hi]` from oracle `k`. -/
abbrev chooseLe (k : ChoiceKind) (hi : Nat) : ReaderT Orc (ExceptT ε (StateT σ m)) Nat :=
  decode k (decLe hi)

/-- Any value in `[lo, hi]` from oracle `k`, when `lo ≤ hi`. -/
abbrev chooseGe (k : ChoiceKind) (lo hi : Nat) : ReaderT Orc (ExceptT ε (StateT σ m)) Nat :=
  decode k (decGe lo hi)

/-- A choice between two computations: one oracle answer, decoded to a boolean (`decBool`), then a
branch: `x` on `true`, `y` on `false`. -/
def either (k : ChoiceKind) (x y : ReaderT Orc (ExceptT ε (StateT σ m)) α) :
    ReaderT Orc (ExceptT ε (StateT σ m)) α :=
  chooseBool k >>= fun b => if b then x else y

/-- A choice among the definitions `defs`, a non-empty list that the language treats as
interchangeable: one oracle answer picks the definition that runs. -/
def chooseDef (k : ChoiceKind) (defs : List (ReaderT Orc (ExceptT ε (StateT σ m)) α))
    (hne : defs ≠ []) : ReaderT Orc (ExceptT ε (StateT σ m)) α :=
  choose k >>= fun n => defs[n % defs.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))

variable {Pred EPred : Type} [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

/-- The exact specification of a decoded choice, over any base with a weakest precondition: the
result is the decoded answer at the counter, and the counter advances. -/
theorem decode_spec_exact (k : ChoiceKind) (dec : Nat → α) (post : α → Orc → σ → Pred)
    (epost : (ε → σ → Pred) × EPred) :
    Triple (decode k dec : ReaderT Orc (ExceptT ε (StateT σ m)) α)
      (fun o s => post (dec (o.get k (tick s k))) o (bump s k)) post epost :=
  ⟨fun o s => WPMonad.pure_le_wp_pure (m := m)
    ((.ok (dec (o.get k (tick s k))), bump s k) : Except ε α × σ)
    (fun p => pushExcept (fun a => post a o) epost.1 p.1 p.2) epost.2⟩

end Decode

end FVM

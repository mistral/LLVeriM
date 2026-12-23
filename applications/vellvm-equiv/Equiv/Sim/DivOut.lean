import Equiv.Obs

/-!
# Divergence with output: comparing the two chains

Divergences without output are silent (`VInstr.ObsV_div_of_TauTo`, `L.ObsL_div`): both chains are
constantly `{}`. Programs may print while they diverge. Vellvm's chain is `V.pathOut ws` (`ObsV.div`),
LLVM2Lean's is `L.streamOut s` (`ObsL` of `.div s`). `Agree` compares them by their limits
(`Out.SameLimit`). This file gives the generic comparison:

* `Out.SameLimit_of_below`: two chains have the same limit when each element of one is a prefix of
  some element of the other (no monotonicity is needed, since `Out.Reached` is closed under
  prefixes).
* `L.streamOut_mono`: a stream's output only grows while it stays in scope.
* `Out.SameLimit_pathOut_streamOut`: **lockstep**. If, at an unbounded sequence of stream indices
  `g k`, LLVM2Lean's output is exactly Vellvm's output after `k` nodes, the two chains have the
  same limit (`Agree_div_lockstep` adds that the stream never goes out of scope).
-/

namespace Equiv

set_option autoImplicit false

/-! ## `Out` -/

@[simp] theorem Out.nil_append (o : Out) : ({} : Out) ++ o = o := by
  cases o; rfl

@[simp] theorem Out.append_nil (o : Out) : o ++ ({} : Out) = o := by
  cases o; show Out.mk _ _ = _; simp only [List.append_nil]

theorem Out.append_assoc (a b c : Out) : a ++ b ++ c = a ++ (b ++ c) := by
  cases a; cases b; cases c
  show Out.mk _ _ = Out.mk _ _; simp only [Out.append_out, Out.append_err, List.append_assoc]

theorem Out.Prefix.refl (o : Out) : o.Prefix o := ⟨List.prefix_refl _, List.prefix_refl _⟩

theorem Out.Prefix.trans {a b c : Out} (h1 : a.Prefix b) (h2 : b.Prefix c) : a.Prefix c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Out.prefix_append (a b : Out) : a.Prefix (a ++ b) :=
  ⟨List.prefix_append _ _, List.prefix_append _ _⟩

/-! ## Same limit -/

/-- Every element of `c₁` in scope is below some element of `c₂` in scope. -/
def Out.Below (c₁ c₂ : Nat → Except Scope Out) : Prop :=
  ∀ k o, c₁ k = .ok o → ∃ k' o', c₂ k' = .ok o' ∧ o.Prefix o'

theorem Out.Reached_of_below {c₁ c₂ : Nat → Except Scope Out} (h : Out.Below c₁ c₂) {b : Out}
    (hb : Out.Reached c₁ b) : Out.Reached c₂ b := by
  obtain ⟨k, o, hk, hbo⟩ := hb
  obtain ⟨k', o', hk', ho⟩ := h k o hk
  exact ⟨k', o', hk', hbo.trans ho⟩

/-- **Same limit by mutual cofinality.** -/
theorem Out.SameLimit_of_below {c₁ c₂ : Nat → Except Scope Out} (h₁ : Out.Below c₁ c₂)
    (h₂ : Out.Below c₂ c₁) : Out.SameLimit c₁ c₂ :=
  fun _ => ⟨Out.Reached_of_below h₁, Out.Reached_of_below h₂⟩

theorem Out.SameLimit.symm {c₁ c₂ : Nat → Except Scope Out} (h : Out.SameLimit c₁ c₂) :
    Out.SameLimit c₂ c₁ := fun b => (h b).symm

theorem Out.SameLimit.trans {c₁ c₂ c₃ : Nat → Except Scope Out} (h : Out.SameLimit c₁ c₂)
    (h' : Out.SameLimit c₂ c₃) : Out.SameLimit c₁ c₃ := fun b => (h b).trans (h' b)

/-! ## Vellvm's chain -/

theorem V.pathOut_mono (ws : Nat → Out) {j k : Nat} (h : j ≤ k) :
    (V.pathOut ws j).Prefix (V.pathOut ws k) := by
  induction h with
  | refl => exact Out.Prefix.refl _
  | step _ ih => exact ih.trans (Out.prefix_append _ _)

/-! ## LLVM2Lean's chain -/

namespace L
open LLVM2Lean.IR FVM

/-- `events` of a concatenation: the first part's output, then (if it stayed in scope) the
second's. -/
theorem events_append (l₁ l₂ : List Event) :
    events (l₁ ++ l₂) =
      match events l₁ with
      | (o₁, some s) => (o₁, some s)
      | (o₁, none) => (o₁ ++ (events l₂).1, (events l₂).2) := by
  induction l₁ with
  | nil => simp [events]
  | cons e l ih =>
    simp only [List.cons_append, events]
    cases event e with
    | error s => rfl
    | ok w =>
      simp only [ih]
      cases events l with
      | mk o s => cases s <;> simp [Out.append_assoc]

theorem streamPrefix_mono (s : Str Event) {j k : Nat} (h : j ≤ k) :
    ∃ l, streamPrefix s k = streamPrefix s j ++ l := by
  induction h with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | @step n _ ih =>
    obtain ⟨l, hl⟩ := ih
    rw [streamPrefix, hl, List.append_assoc]
    exact ⟨_, rfl⟩

/-- **A stream's output only grows**, while it is in scope. -/
theorem streamOut_mono (s : Str Event) {j k : Nat} (h : j ≤ k) {oj ok : Out}
    (hj : streamOut s j = .ok oj) (hk : streamOut s k = .ok ok) : oj.Prefix ok := by
  obtain ⟨l, hl⟩ := streamPrefix_mono s h
  unfold streamOut at hj hk
  rw [hl, events_append] at hk
  cases he : events (streamPrefix s j) with
  | mk o sc =>
    rw [he] at hj hk
    cases sc with
    | some _ => cases hj
    | none =>
      cases hj
      simp only at hk
      cases he2 : (events l).2 with
      | some _ => rw [he2] at hk; cases hk
      | none => rw [he2] at hk; cases hk; exact Out.prefix_append _ _

end L

/-! ## Lockstep -/

/-- **Divergence with output, lockstep** (G3's comparison): LLVM2Lean's stream `s` stays in scope,
at stream index `g k` its output is Vellvm's output after `k` nodes, for an unbounded `g`. Then
the two chains have the same limit. -/
theorem Out.SameLimit_pathOut_streamOut {ws : Nat → Out} {s : FVM.Str LLVM2Lean.IR.Event}
    (g : Nat → Nat)
    (hg : ∀ k, L.streamOut s (g k) = .ok (V.pathOut ws k)) (hu : ∀ n, ∃ k, n ≤ g k) :
    Out.SameLimit (fun k => .ok (V.pathOut ws k)) (L.streamOut s) := by
  refine Out.SameLimit_of_below ?_ ?_
  · intro k o hk
    cases hk
    exact ⟨g k, _, hg k, Out.Prefix.refl _⟩
  · intro n o hn
    obtain ⟨k, hk⟩ := hu n
    exact ⟨k, _, rfl, L.streamOut_mono s hk hn (hg k)⟩

/-- `Agree`'s divergence clause in the lockstep case. -/
theorem Agree_div_lockstep {Vv W : Type} (VR : Vv → W → Prop) {ws : Nat → Out}
    {s : FVM.Str LLVM2Lean.IR.Event} (g : Nat → Nat) (hs : ∀ n, ∃ o, L.streamOut s n = .ok o)
    (hg : ∀ k, L.streamOut s (g k) = .ok (V.pathOut ws k)) (hu : ∀ n, ∃ k, n ≤ g k) :
    Agree VR (.div fun k => .ok (V.pathOut ws k)) (.div (L.streamOut s)) :=
  ⟨fun _ => ⟨_, rfl⟩, hs, Out.SameLimit_pathOut_streamOut g hg hu⟩

/-! ## Instance and mutation (rule 6) -/

section examples

/-- Vellvm's path: one byte to stdout at the first node, then nothing. -/
def wsOne : Nat → Out := fun i => if i = 0 then { out := [1] } else {}

theorem pathOut_wsOne (k : Nat) : V.pathOut wsOne (k + 1) = { out := [1] } := by
  induction k with
  | zero => rfl
  | succ k ih => rw [V.pathOut, ih]; rfl

theorem streamPrefix_oneByte (k : Nat) :
    L.streamPrefix L.oneByte (k + 1) = [.out 1 [1]] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L.streamPrefix, ih]; simp [L.oneByte]

theorem streamOut_oneByte_eq (k : Nat) : L.streamOut L.oneByte k = .ok (V.pathOut wsOne k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [pathOut_wsOne, L.streamOut, streamPrefix_oneByte]; rfl

/-- Instance: a divergence that prints one byte agrees with a stream that prints it in lockstep
(`g = id`). -/
theorem agree_oneByte :
    Agree (fun (_ : Unit) (_ : Unit) => False)
      (.div fun k => .ok (V.pathOut wsOne k)) (.div (L.streamOut L.oneByte)) :=
  Agree_div_lockstep _ id (fun n => ⟨_, streamOut_oneByte_eq n⟩) streamOut_oneByte_eq
    (fun n => ⟨n, Nat.le_refl n⟩)

/-- Mutation: Vellvm's path prints `2` instead; the limits differ, so `Agree` fails (and so the
lockstep premise `hg` cannot hold). -/
theorem not_agree_oneByte_two :
    ¬ Agree (fun (_ : Unit) (_ : Unit) => False)
      (.div fun k => .ok (V.pathOut (fun i => if i = 0 then ({ out := [2] } : Out) else {}) k))
      (.div (L.streamOut L.oneByte)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨k, o, hk, hp⟩ := (h { out := [1] }).2
    ⟨1, _, streamOut_oneByte_eq 1, Out.Prefix.refl _⟩
  cases hk
  cases k with
  | zero => exact absurd hp.1 (by decide)
  | succ k =>
    have : V.pathOut (fun i => if i = 0 then ({ out := [2] } : Out) else {}) (k + 1) =
        { out := [2] } := by
      clear hp
      induction k with
      | zero => rfl
      | succ k ih => rw [V.pathOut, ih]; rfl
    rw [this] at hp
    exact absurd hp.1 (by decide)

end examples

end Equiv

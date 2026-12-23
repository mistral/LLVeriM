import Equiv.Whole.StartLinkObsDiv

/-!
# `SameRun` under a common prefix

**Status: proved, no `sorry`.**

The events emitted before the exit are the same on both sides. Prepending them (`T.prepend l`,
T.lean:162) to two `SameRun` runs gives two `SameRun` runs. Uses `streamPrefix_prepend_lt` /
`_ge` (StartLinkObsDiv.lean).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkObsDiv

set_option autoImplicit false

/-- One direction of `SameEvents` survives a common prefix. -/
theorem sameEvents_prepend_half (l : List Event) {s s' : Str Event}
    (h : ∀ k, ∃ k', L.streamPrefix s' k' = L.streamPrefix s k) (k : Nat) :
    ∃ k', L.streamPrefix (Str.prepend l s') k' = L.streamPrefix (Str.prepend l s) k := by
  by_cases hk : k ≤ l.length
  · exact ⟨k, by rw [streamPrefix_prepend_lt l s' k hk, streamPrefix_prepend_lt l s k hk]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + l.length := ⟨k - l.length, by omega⟩
    obtain ⟨j', hj'⟩ := h j
    exact ⟨j' + l.length, by rw [streamPrefix_prepend_ge, streamPrefix_prepend_ge, hj']⟩

theorem sameEvents_prepend (l : List Event) {s s' : Str Event} (h : SameEvents s s') :
    SameEvents (Str.prepend l s) (Str.prepend l s') :=
  ⟨sameEvents_prepend_half l h.1,
    sameEvents_prepend_half l h.2⟩

theorem sameRun_prepend (l : List Event) {t t' : T Event (Except Outcome Ret × St)}
    (h : SameRun t t') : SameRun (T.prepend l t) (T.prepend l t') := by
  rcases h with ⟨l', a, a', rfl, rfl, ha⟩ | ⟨s, s', rfl, rfl, hs⟩
  · exact Or.inl ⟨l ++ l', a, a', T.prepend_ret l l' a, T.prepend_ret l l' a', ha⟩
  · exact Or.inr ⟨_, _, T.prepend_div l s, T.prepend_div l s', sameEvents_prepend l hs⟩

end Equiv.Whole.StartLinkObsDiv

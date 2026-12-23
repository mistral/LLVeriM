import Equiv.Obs

/-!\n# Divergence with output\n\nF4's programs write (`puts`, `putchar`), so a diverging run is no longer silent: Vellvm's\nobservation is `ObsV`'s `.div (V.pathOut ws)` and LLVM2Lean's is `.div (L.streamOut s)`. The glue\n(`GlueF4.e1ok_main0_F4_key`/`e1ok_main_argc_F4_key`) needs their limits to agree (`Agree`'s\n`Out.SameLimit`) from a lockstep in which each side's output is a prefix of the other's, up to the\nsegment in flight.\n\n`sameLimit_of_cofinal` is that agreement, stated generically on the two chains: each Vellvm prefix\nis reached by the stream and each stream prefix is below a Vellvm prefix. Proved here; the\nlockstep facts `hVL`/`hLV` come from `NoEndF4` (each `LibStep` adds the same bytes on both\nsides, every other step adds none).\n-/

namespace Equiv.Sim.OutDiv

open Equiv LLVM2Lean.IR FVM

/-- **Same limit from cofinal chains** (G3's combinator). -/
theorem sameLimit_of_cofinal (ws : Nat → Out) (s : Str Event)
    (hVL : ∀ k, ∃ k' o, L.streamOut s k' = .ok o ∧ (V.pathOut ws k).Prefix o)
    (hLV : ∀ k' o, L.streamOut s k' = .ok o → ∃ k, o.Prefix (V.pathOut ws k)) :
    Out.SameLimit (fun k => .ok (V.pathOut ws k)) (L.streamOut s) := by
  have hpt : ∀ {a b c : Out}, a.Prefix b → b.Prefix c → a.Prefix c :=
    fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  intro b
  constructor
  · rintro ⟨k, o, ho, hb⟩
    cases ho
    obtain ⟨k', o', h', hp⟩ := hVL k
    exact ⟨k', o', h', hpt hb hp⟩
  · rintro ⟨k', o, ho, hb⟩
    obtain ⟨k, hk⟩ := hLV k' o ho
    exact ⟨k, _, rfl, hpt hb hk⟩

/-! ### Rule-6 examples -/

/-- Positive control: silent divergence on both sides (`Obs.lean`'s hand proof) through the
combinator; both chains are constantly `{}`. -/
example : Out.SameLimit (fun k => .ok (V.pathOut (fun _ => ({} : Out)) k))
    (L.streamOut FVM.Str.empty) :=
  sameLimit_of_cofinal _ _
    (fun k => ⟨k, {}, L.streamOut_empty k, by
      rw [V.pathOut_empty]; exact ⟨List.prefix_refl _, List.prefix_refl _⟩⟩)
    (fun k' o h => ⟨0, by
      rw [L.streamOut_empty] at h; cases h; exact ⟨List.prefix_refl _, List.prefix_refl _⟩⟩)

/-- Mutation: against a stream that writes one byte (`L.oneByte`), the second cofinality premise
`hLV` fails, since no prefix of the silent Vellvm chain extends `[1]`. -/
example : ¬ ∀ k' o, L.streamOut L.oneByte k' = .ok o →
    ∃ k, o.Prefix (V.pathOut (fun _ => ({} : Out)) k) := by
  intro h
  obtain ⟨k, hp⟩ := h 1 { out := [1] } (by decide)
  rw [V.pathOut_empty] at hp
  exact absurd hp.1 (by simp)

end Equiv.Sim.OutDiv

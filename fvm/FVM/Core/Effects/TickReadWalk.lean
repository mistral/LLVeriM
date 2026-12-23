import FVM.Core.Effects.Walk

/-!
# Reading at the counters in the walker's kit (docs: effects layer, "FVM.Core.Effects.TickReadWalk")

The rules of `TickReadAt` (`FVM.Core.Effects.TickRead`) registered for `semwalk`: the walk of a
`TickReadAt x s` goal is per state, since a `get` hands its state to the rest (`get_bind`) and a
bind's rest starts from the state the first part ended in. `TickRead x` is reducible to
`∀ s, TickReadAt x s`, so a language's lemma `X_tickRead : TickRead (X ..)` is registered under
`TickReadAt (X ..) _` and closes the walk's goal at any state; the list loops are closed by their
`TickRead` rules, which follow from `TickRead` being closed (`TickRead.closed`). A `set` or
`modify` leaves the side goal that no counter moves back (docs: effects layer, "Reading the oracles
only at the counters").

The module sits beside `FVM.Core.Effects.TickRead` rather than in it, since it imports the walker,
which a computation that only reads at its counters does not need.
-/

namespace FVM

section
variable {ε σ E α : Type} [HasTicks σ]

theorem TickReadAt.throwThe (e : ε) (s : σ) : TickReadAt (throwThe ε e : SemM ε σ E α) s :=
  TickReadAt.throw e s

theorem TickReadAt.getThe (s : σ) : TickReadAt (getThe σ : SemM ε σ E σ) s := TickReadAt.get s

theorem TickReadAt.getOf (s : σ) : TickReadAt (MonadStateOf.get : SemM ε σ E σ) s :=
  TickReadAt.get s

/-- `set` as `do` blocks write it (`MonadStateOf.set`). -/
theorem TickReadAt.setOf {s s' : σ}
    (h : ∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks s').get kd) :
    TickReadAt (MonadStateOf.set s' : SemM ε σ E PUnit) s := TickReadAt.set h

theorem TickReadAt.modifyThe {f : σ → σ} {s : σ}
    (h : ∀ kd, (HasTicks.ticks s).get kd ≤ (HasTicks.ticks (f s)).get kd) :
    TickReadAt (modifyThe σ f : SemM ε σ E PUnit) s := TickReadAt.modify h

end

attribute [semwalk] TickReadAt.pure TickReadAt.throw TickReadAt.throwThe TickReadAt.get
  TickReadAt.getThe TickReadAt.getOf TickReadAt.set TickReadAt.setOf TickReadAt.modify
  TickReadAt.modifyThe TickReadAt.choose
  TickReadAt.bind TickReadAt.map TickReadAt.get_bind TickReadAt.tryCatch TickRead.forIn
  TickRead.mapM TickRead.foldlM TickRead.forIn_array TickRead.forIn_range
  Functor.discard_tickRead Functor.mapRev_tickRead SemM.emit_tickRead TickRead.liftExcept

end FVM

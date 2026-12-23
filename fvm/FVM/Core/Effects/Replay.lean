import FVM.Core.Effects.TickRead

/-!
# Replaying a run's choices (docs: effects layer, "FVM.Core.Effects.Replay")

A run of the semantic monad at fixed oracles is deterministic, and it reads the oracles through
`choose`, each at its counter, which it then advances. So the answers it read, as two lists, replay
it: at `Orc.replay`, the oracles that give those answers and zero past them, it is the same run
(docs: effects layer, "Replaying a run"). An instance's differential test can so run a program at
some oracles, record the answers its run read (the counters it ends with say how many of each
kind), and run it again at `Orc.ofList` of them.

* **In order** (`SemM.run_mapM_choose`): a sequence of choices of kinds `ks` returns `Orc.reads`
  (its `j`-th choice of a kind reads that kind's oracle at the counter plus `j`, `Orc.reads_eq`)
  and advances the counters by `Ticks.bumps`. From zero counters at `Orc.ofList int env`, as many
  internal choices as `int` has entries return `int` (`SemM.run_replicate_chooseInt_ofList`).
* **Replay** (`TickReadAt.replay`): a run of a computation that reads its oracles at its counters
  (`TickReadAt`, `FVM.Core.Effects.TickRead`) is the same run at the replay of its oracles up to the
  counters it ends with, and at any lists that agree with its oracles at the indices it read
  (`TickReadAt.ofList`). `choose` reads at its counters, and `bind`, `map`, `tryCatch` and loops
  keep the property; a computation that reads the oracle itself (`read`) at an index no counter
  covers does not have it, and its record need not replay it.
-/

namespace FVM

variable {ε σ E α : Type} [HasTicks σ]

open HasTicks

namespace SemM

/-- **A sequence of choices reads its oracles in order**: the choices of kinds `ks` return
`Orc.reads` from the state's counters, and leave the counters advanced by `Ticks.bumps`. -/
theorem run_mapM_choose (ks : List ChoiceKind) (o : Orc) (s : σ) :
    (ks.mapM (choose : ChoiceKind → SemM ε σ E Nat)).run o s =
      .ret [] (.ok (o.reads (ticks s) ks), setTicks s ((ticks s).bumps ks)) := by
  induction ks generalizing s with
  | nil =>
    show (T.ret [] (Except.ok [], s) : T E (Except ε (List Nat) × σ)) =
      T.ret [] (Except.ok [], setTicks s (ticks s))
    rw [setTicks_ticks]
  | cons k ks ih =>
    have hc : (choose k : SemM ε σ E Nat).run o s = .ret [] (.ok (o.get k (tick s k)), bump s k) :=
      rfl
    rw [List.mapM_cons]
    refine (run_bind _ _ o s).trans ((congrArg (fun x => x >>= _) hc).trans ?_)
    rw [T.ret_bind, T.prepend_nil]
    dsimp only
    refine (run_bind _ _ o _).trans ((congrArg (fun x => x >>= _) (ih _)).trans ?_)
    rw [T.ret_bind, T.prepend_nil]
    dsimp only
    refine (run_pure _ o _).trans ?_
    simp [Orc.reads, Ticks.bumps, tick, bump]

/-- **A run at `Orc.ofList` reads the list in order**: from zero counters, as many internal choices
as `int` has entries return `int`. -/
theorem run_replicate_chooseInt_ofList (int env : List Nat) (s : σ) (h : ticks s = {}) :
    ((List.replicate int.length ChoiceKind.int).mapM (choose : ChoiceKind → SemM ε σ E Nat)).run
      (Orc.ofList int env) s = .ret [] (.ok int, setTicks s ⟨int.length, 0⟩) := by
  rw [run_mapM_choose, h, Orc.reads_ofList_int]
  congr
  ext
  · exact (Ticks.bumps_get {} _ .int).trans (by simp)
  · exact (Ticks.bumps_get {} _ .env).trans (by rw [List.count_replicate]; rfl)

end SemM

namespace TickReadAt

/-- **A run is replayed at the answers it read**: a halted run of a computation that reads its
oracles at its counters is the same run at the replay of its oracles up to the counters it ends
with. -/
theorem replay {x : SemM ε σ E α} {s : σ} (hx : TickReadAt x s) {o : Orc} {l : List E}
    {r : Except ε α} {s₁ : σ} (h : x.run o s = .ret l (r, s₁)) :
    x.run (o.replay (ticks s₁)) s = .ret l (r, s₁) :=
  (hx o l r s₁ h).2 _ fun _ _ _ hn => (Orc.replay_get_lt hn).symm

/-- **A run is replayed at lists that hold the answers it read**: a halted run of a computation
that reads its oracles at its counters is the same run at `Orc.ofList int env`, where the lists
agree with its oracles from the counters it starts with up to those it ends with. -/
theorem ofList {x : SemM ε σ E α} {s : σ} (hx : TickReadAt x s) {o : Orc} {l : List E}
    {r : Except ε α} {s₁ : σ} (h : x.run o s = .ret l (r, s₁)) {int env : List Nat}
    (hl : ∀ k n, (ticks s).get k ≤ n → n < (ticks s₁).get k →
      (Orc.ofList int env).get k n = o.get k n) :
    x.run (Orc.ofList int env) s = .ret l (r, s₁) :=
  (hx o l r s₁ h).2 _ fun k n h₁ h₂ => (hl k n h₁ h₂).symm

end TickReadAt

end FVM

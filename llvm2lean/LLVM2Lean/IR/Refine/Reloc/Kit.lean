import FVM.Core.Choice.RelocWalk
import LLVM2Lean.IR.Refine.Frame
import LLVM2Lean.IR.Refine.Reloc.Walk

/-!
# The kit of the `Reloc` walk (docs: refinement, "Calls refine")

`Module.reloc_call` (`IR/Refine/Frame.lean`) asks that the three fields of `sem` be relocatable
(`Reloc`, FVM's `FVM/Core/Choice/Refine.lean`): a run depends on the internal oracle only through
the answers it reads, relative to its start counter. The walk proves it of every definition `sem`
reaches, one lemma each, in `IR/Concurrency/Bind/TicksSem.lean`'s order: `unfold X; rwalk`.

* `rwalk`, the walk (`IR/Refine/Reloc/Walk.lean`'s `walk_with`) at `Reloc`. A `get`'s side
  condition (its continuation ignores the internal counter) and a `modify`'s (its update commutes
  with it) are closed by `rfl` at all transparency (`atInt` is a plain definition), after the
  commuting lemmas `reloc_comm` rewrites with.
* `reloc_comm`: the commuting lemmas, for a side condition on which `rfl` gets stuck. Its first is
  `noteEnvStep_atInt`: `StG.noteEnvStep`'s untagged branch returns the read state itself, and
  `rfl` without the lemma times out instead of failing (at 200,000 and at 1,000,000 heartbeats).
  A later commuting lemma joins the simp set by the attribute `@[reloc_comm]`; `simp only` rewrites
  every instance of every lemma.
* The rules FVM does not register (`FVM/Core/Choice/RelocWalk.lean`): `discard`, `throwThe`,
  `either`, `chooseDef`, and the state primitives `IR/Refine/Inst.lean` leaves out (`chooseInt`,
  `popFrame`).
* The outcomes, `throw`s whose instance path the registry's keys miss.
-/

namespace LLVM2Lean.IR

open FVM FVM.SemM

variable {w : Who}

/-! ## The rules FVM does not register -/

section
variable {ε σ E α : Type} [HasTicks σ]

/-- `discard` keeps `Reloc`, as every closed property (`Closed.discard`). -/
@[semwalk] theorem reloc_discard {x : SemM ε σ E α} (hx : Reloc x) :
    Reloc (Functor.discard x) :=
  Closed.discard (Φ := fun _ x => Reloc x) hx

/-- `throwThe` is `throw`. -/
@[semwalk] theorem reloc_throwThe (e : ε) : Reloc (throwThe ε e : SemM ε σ E α) := reloc_throw e

end

attribute [semwalk] reloc_either reloc_chooseDef reloc_chooseInt reloc_popFrame

/-! ## The outcomes -/

section
variable {α : Type}

@[semwalk] theorem reloc_ub (why : String) : Reloc (ub why : M α) := reloc_throw _

@[semwalk] theorem reloc_unsupported (why : String) : Reloc (unsupported why : M α) :=
  reloc_throw _

@[semwalk] theorem reloc_throwIllFormed (why : String) : Reloc (throwIllFormed why : M α) :=
  reloc_throw _

end

/-! ## Commuting lemmas -/

/-- **Noting an environment step commutes with the internal counter.** `checkEnvStep`'s `get`
continuation reads `s₀.noteEnvStep …`, whose untagged branch returns `s₀` itself, so `rfl` on the
side condition stays stuck on `s₀.tagged`. `split` alone splits only the left `if`; the `rw` aligns
the two conditions first. In the simp set `reloc_comm`. -/
@[reloc_comm] theorem noteEnvStep_atInt (s : St) (ps : List ParamAttrs) (args : List Val)
    (before after : Mem) (t : Nat) :
    (atInt s t).noteEnvStep ps args before after = atInt (s.noteEnvStep ps args before after) t := by
  unfold StG.noteEnvStep; rw [show (atInt s t).tagged = s.tagged from rfl]; split <;> rfl

/-- A side condition of `reloc_get_bind` or `reloc_modify`: by `rfl` at all transparency, after the
commuting lemmas (the simp set `reloc_comm`: a new one is tagged `@[reloc_comm]`) have rewritten
every instance they match. -/
macro "reloc_side" : tactic => `(tactic| first
  | (dsimp only; simp only [reloc_comm]; all_goals with_unfolding_all rfl)
  | with_unfolding_all rfl)

/-! ## The walk -/

/-- **The `Reloc` walk**: `walk_with` with `Reloc`'s state rules, a `get` whose continuation
ignores the internal counter (`reloc_get_bind`) and a `modify` commuting with it (`reloc_modify`),
and the `throw`s and `pure`s of the value layer, generic in its monad, at default transparency. -/
macro "rwalk" : tactic => `(tactic| walk_with
  (state := first
    | with_reducible refine reloc_get_bind (fun _ _ => by reloc_side) (fun _ => ?_)
    | with_reducible exact reloc_modify (fun _ _ => by reloc_side))
  (leaf := first | exact reloc_throw _ | exact reloc_pure _))

end LLVM2Lean.IR

import LLVM2Lean.IR.Refine.Reloc
import LLVM2Lean.IR.Refine.Reloc.Env

/-!
# The walk's kit

`rwalk` on the environment step's check, the largest `get` continuation the walk meets, within
half the default heartbeats; two instances of a commuting lemma in one side condition; a side
condition the walk cannot close, left as it is; the rules the kit registers; the hypotheses of `Module.reloc_call`
that the walk discharges; and `walk_with` at a property other than `Reloc`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM LLVM2Lean.IR.Walk

namespace LLVM2Lean.Tests.IR.Refine.Reloc.Kit

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The environment step's check, at half the default heartbeats

Its `get` continuation keeps the read state, and its block holds a sequence of `if`s and `match`es,
each followed by a join point. Without `noteEnvStep_atInt` the side condition's `rfl` times out;
without `walk_have`, the join points are inlined into every branch and the walk needs more than
the default 200,000 heartbeats. With both it fits in 100,000, the gate's `half` stage. The two
checks it calls are `Reloc/Env.lean`'s. -/

set_option maxHeartbeats 100000 in
example (a : FnAttrs) (ps : List ParamAttrs) (args : List Val) (before after : Mem) :
    Reloc (checkEnvStep a ps args before after : M Unit) := by
  unfold checkEnvStep; rwalk

/-! ## Every instance of every commuting lemma

A `get` continuation that notes two environment steps of the read state, with different arguments:
two instances of `noteEnvStep_atInt`. `reloc_comm` is a simp set, so both are rewritten before
`rfl`; a single `rw` rewrote the first only, and the walk failed. -/

/-- Two environment steps noted from one read state. -/
def twoNotes (ps : List ParamAttrs) (args : List Val) (b a b' a' : Mem) : M Bool := do
  let s ← get
  let s1 := s.noteEnvStep ps args b a
  let s2 := s.noteEnvStep ps args b' a'
  pure (s1.envHeld.length + s2.envHeld.length == 0)

set_option maxHeartbeats 100000 in
example (ps : List ParamAttrs) (args : List Val) (b a b' a' : Mem) :
    Reloc (twoNotes ps args b a b' a') := by
  unfold twoNotes; rwalk

/-! ## A side condition the walk cannot close is left as it is

The continuation reads the internal counter, `n - n` of it: the side condition of `reloc_get_bind`
holds, but not by `rfl`. The walk leaves it open, its `have` intact, and `simp` closes it.
`walk_have` acts only on goals of the walked property: on this `Eq` it generalized the `have` of the
right-hand side into a fresh variable, and the goal left was false. -/

open HasTicks in
/-- A `get` continuation whose side condition needs a lemma. -/
def counterGap : M Nat := do
  let s ← get
  let d := tick s .int - tick s .int
  pure d

example : Reloc counterGap := by
  unfold counterGap
  rwalk
  all_goals (intros; simp)

/-! ## The rules the kit registers -/

example (x y : M Nat) (hx : Reloc x) (hy : Reloc y) : Reloc (either .int x y) := by rwalk

example (x y : M Nat) (hx : Reloc x) (hy : Reloc y) :
    Reloc (chooseDef .int [x, y] (List.cons_ne_nil _ _)) := by
  -- The walk leaves each definition of the list, as a member.
  rwalk
  simp_all
  rename_i hz
  rcases hz with rfl | rfl <;> assumption

example (x : M Nat) (hx : Reloc x) : Reloc (Functor.discard x) := by rwalk

example : Reloc (do let n ← chooseInt; if n = 0 then popFrame else ub "never" : M Unit) := by
  rwalk

/-! ## `Module.reloc_call`, without hypotheses -/

/-- Every call of every module is relocatable, so it may be the source of `Module.call_refines`. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) : Reloc (Module.call cfg m c) :=
  Module.reloc_call' cfg m c

/-- The three hypotheses of `Module.reloc_call`, each a theorem. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) : Reloc (Module.call cfg m c) :=
  Module.reloc_call (reloc_init cfg m) (reloc_fstep cfg m) (reloc_resume cfg m) c

/-! ## `walk_with` at another property

`Fixes Prod.fst`: the computation keeps the state's first component. FVM registers `Fixes`'s
structural rules; the state rule is its `modify'`, with the side condition by `rfl`. The local
helper `bump` and the join point after the `if` are walked once each (`walk_have`). -/

/-- A computation over a pair that writes only its second component. -/
def bumpTwice (b : Bool) : SemM Unit (Nat × Nat) Unit Nat := do
  let bump (k : Nat) : SemM Unit (Nat × Nat) Unit Unit := modify fun s => (s.1, s.2 + k)
  if b then bump 1 else bump 2
  let s ← get
  bump s.1
  pure s.2

example (b : Bool) : Fixes Prod.fst (bumpTwice b) := by
  unfold bumpTwice
  walk_with (state := with_reducible refine Fixes.modify' (fun _ => by with_unfolding_all rfl))

end LLVM2Lean.Tests.IR.Refine.Reloc.Kit

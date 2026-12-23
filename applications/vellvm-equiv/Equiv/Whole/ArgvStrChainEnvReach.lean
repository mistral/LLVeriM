import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.ArgvStrLockExamples

/-!
# Rule 6 for `ChainStep6` at reached configurations of the `"todo"` run

`chainStep6_of` takes, besides the opaque `ChainF6` clauses, `CallF6DeclLink` (proved: `callF6DeclLink`)
and `RetF6OfCallDecl`, these
non-opaque facts about the configuration `y`: `ReachL m f (argcArgsL "todo") o y`, `ChainCase6 y`,
`y.2.accessFree = true`, no exit handler (`handlers_of_reachStr`), `DeclsBuiltin m`, and the step's
shape (`machineT_init_decl_inv`, `envStep_stack_nh`, `envPending_init`/`_ret`, `exitEnv_step`).
Here they are discharged by kernel evaluation on `malloc0_free.ll`
(`malloc(0)`, `free(%p)`, `ret 0`) at
`ArgvStrSimExamples.oM`, through `LockEx.at?`/`reach_at` on the `"todo"` run (`argcArgsL "todo"`).
This is the `ReachL` shape that `ChainStepIn` quantifies over, at a different oracle: here it is the
hand-built `ArgvStrSimExamples.oM`, while `ChainStepIn` fixes `oracleOf6 p m "todo"`. The L-side
lemmas exercised here are oracle-generic. `mainargs.ll` has no `.call` of a
declaration, and neither has `ptr_callee_out.ll` (their configurations are classified,
including `mainargs`' steps 2 and 3 as case 6; not repeated here).

The run's 13 configurations: 0 the start `.call` (code `.fn`), 2 and 6 `.call` of `malloc` and `free`
(code `.decl`), 3 and 7 their acting environment frames, 4 and 8 the returns into `main`'s frame
(case 5), 10 the return into the start frame, 11 the start frame in exit processing, 12 `.ret r []`.

**Instances:** `malloc_reached` (step 2) and `free_reached` (step 6): the reached call is in case 6
with `accessFree` and no handler, its step is `init` into `envOf c d dc` (`EnvPending` from
`envPending_init`), and that frame's step returns above the same stack, which is `Module.call`'s
run at the call's state (`envPending_ret`). `exit_reached` (step 11): exit processing with no
handler returns on the empty stack (`exitEnv_step`), `ChainAt`'s `.ret` disjunct `st = []`.

**Mutation:** `start_not_case6`: the reached start configuration is a `.call` with code `.fn`, so
`ChainCase6` fails there (case 4 owns it).

Empirically, the C-tap counts 268 env-frame configurations over 87 rows.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainEnvReach

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.ArgvStrSimExamples (oM)

/-- `malloc0_free.ll`. -/
def mfM : Module := ll_file% "fixtures/memory-layout/malloc0_free.ll"

theorem declsBuiltin_mfM : Equiv.Corr.DeclsBuiltin mfM :=
  Equiv.Whole.UBFreeVCNoHandlers.declsBuiltin_of_B (by decide +kernel)

/-- At step `n` the run is at a `.call` of an existing declaration, with no handler and
`accessFree`, and that declaration's environment frame steps to a return. -/
def callDeclB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.call c st, s) =>
    match c.code with
    | .decl d =>
      match m.decls[d]? with
      | some dc => s.atexit.handlers.isEmpty && s.accessFree &&
          (match step? m o (.exec (.env (envOf c d dc)) st, s) with
           | some (_, (.ret _ _, _)) => true
           | _ => false)
      | none => false
    | _ => false
  | _ => false

theorem of_callDeclB {m : Module} {o : Orc} {n : Nat} (h : callDeclB m o n = true) :
    ∃ c st s d dc l r st' s', at? m "todo" o n = some (.call c st, s) ∧ c.code = .decl d ∧
      m.decls[d]? = some dc ∧ s.atexit.handlers = [] ∧ s.accessFree = true ∧
      step? m o (.exec (.env (envOf c d dc)) st, s) = some (l, (.ret r st', s')) := by
  unfold callDeclB at h
  split at h <;> try cases h
  rename_i c st s hx
  split at h <;> try cases h
  rename_i d hc
  split at h <;> try cases h
  rename_i dc hd
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hs, ha⟩, h⟩ := h
  split at h <;> try cases h
  rename_i l r st' s' hS
  exact ⟨c, st, s, d, dc, l, r, st', s', hx, hc, hd, hs, ha, hS⟩

/-- **What `chainStep6_of` uses, at a reached call of a declaration**: the configuration is
reached, in case 6, with `accessFree` and no handler; its step enters `envOf c d dc` (also case 6)
where `EnvPending` holds; that frame's step is a return above the same stack, equal to
`Module.call`'s run at the call's state. -/
def CallDeclInst (m : Module) (o : Orc) (n : Nat) : Prop :=
  ∃ c st s d dc l r s', at? m "todo" o n = some (.call c st, s) ∧
    ReachL m 0 (argcArgsL "todo") o (.call c st, s) ∧ ChainCase6 (.call c st, s) ∧
    s.accessFree = true ∧ s.atexit.handlers = [] ∧
    machineT {} m o (.call c st, s) = .ret [] (.inl (.exec (.env (envOf c d dc)) st, s)) ∧
    ChainCase6 (.exec (.env (envOf c d dc)) st, s) ∧ EnvPending m o c s [] (envOf c d dc) s ∧
    machineT {} m o (.exec (.env (envOf c d dc)) st, s) = .ret l (.inl (.ret r st, s')) ∧
    (haveI : Who := Who.main; Module.call {} m c).run o s = .ret l (.ok r, s')

theorem callDeclInst {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc} {n : Nat}
    (h : callDeclB m o n = true) : CallDeclInst m o n := by
  obtain ⟨c, st, s, d, dc, l, r, st', s', hx, hc, hd, hs, ha, hS⟩ := of_callDeclB h
  have hM := step?_eq hS
  obtain ⟨y, hy, hcase⟩ := envStep_stack_nh hdb hs hM
  rcases hcase with ⟨e', -, h1⟩ | ⟨r', rfl, h1⟩
  · cases h1
  · cases h1
    have hP := envPending_init (o := o) hc hd s
    have hrun := envPending_ret hP hy
    simp only [List.nil_append] at hrun
    exact ⟨c, st, s, d, dc, l, _, s', hx, reach_at hx, .inl ⟨c, st, d, rfl, hc⟩, ha, hs,
      machineT_init_decl hc hd, .inr (.inl ⟨_, _, rfl⟩), hP, hM, hrun⟩

set_option maxRecDepth 100000 in
theorem malloc_reachedB : callDeclB mfM oM 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem free_reachedB : callDeclB mfM oM 6 = true := by decide +kernel

/-- **Instance, `malloc(0)`** (step 2 of `malloc0_free.ll`'s `"todo"` run at `oM`). -/
theorem malloc_reached : CallDeclInst mfM oM 2 := callDeclInst declsBuiltin_mfM malloc_reachedB

/-- **Instance, `free(%p)`** (step 6). -/
theorem free_reached : CallDeclInst mfM oM 6 := callDeclInst declsBuiltin_mfM free_reachedB

/-- At step `n`, the start frame in exit processing on the empty stack, no handler, and a step. -/
def exitAtB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.exec (.env e) [], s) =>
    e.exit.isSome && s.atexit.handlers.isEmpty && (step? m o (.exec (.env e) [], s)).isSome
  | _ => false

set_option maxRecDepth 100000 in
theorem exit_reachedB : exitAtB mfM oM 11 = true := by decide +kernel

/-- **Instance, exit processing** (step 11): reached, in case 6, and its step is a return on the
empty stack with no event and the same state (`exitEnv_step`; `ChainAt`'s `.ret` arm `st = []`). -/
theorem exit_reached : ∃ e s l x', at? mfM "todo" oM 11 = some (.exec (.env e) [], s) ∧
    ReachL mfM 0 (argcArgsL "todo") oM (.exec (.env e) [], s) ∧
    ChainCase6 (.exec (.env e) [], s) ∧ machineT {} mfM oM (.exec (.env e) [], s) = .ret l (.inl x') ∧
    l = [] ∧ x'.2 = s ∧ ∃ r, x'.1 = .ret r [] := by
  have h := exit_reachedB
  unfold exitAtB at h
  split at h <;> try cases h
  rename_i e s hx
  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at h
  obtain ⟨⟨he, hs⟩, ⟨l, x'⟩, hS⟩ := h
  exact ⟨e, s, l, x', hx, reach_at hx, .inr (.inl ⟨_, _, rfl⟩), step?_eq hS,
    exitEnv_step (Option.isSome_iff_exists.2 he) hs (step?_eq hS)⟩

/-- At step `n`, a `.call` whose code is a function. -/
def callFnB (m : Module) (o : Orc) (n : Nat) : Bool :=
  match at? m "todo" o n with
  | some (.call c _, _) => match c.code with
    | .fn _ => true
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem start_fnB : callFnB mfM oM 0 = true := by decide +kernel

/-- **Mutation** (`ChainCase6`'s first disjunct asks `c.code = .decl d`): the reached start
configuration is a `.call` of `main` (code `.fn`), which is not in case 6. -/
theorem start_not_case6 : ∃ y, at? mfM "todo" oM 0 = some y ∧
    ReachL mfM 0 (argcArgsL "todo") oM y ∧ ¬ ChainCase6 y := by
  have h := start_fnB
  unfold callFnB at h
  split at h <;> try cases h
  rename_i c st s hx
  split at h <;> try cases h
  rename_i g hc
  refine ⟨_, hx, reach_at hx, ?_⟩
  rintro (⟨c', st', d, h1, h2⟩ | ⟨e, st', h1⟩ | ⟨r, e, st', h1⟩)
  · cases h1; rw [hc] at h2; cases h2
  · cases h1
  · cases h1

end Equiv.Whole.ArgvStrChainEnvReach

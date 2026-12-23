import Equiv.Whole.UBFreeOracleIndepAStepCall
import Equiv.Whole.UBFreeOracleIndepAStepMemArgv

/-!
# Oracle independence (A): the discharge of `EnvMemJ4Stmt`

`UBFreeOracleIndepAStepCall.EnvMemJ4Stmt` asks, at a reached `.call`-kind
environment frame, for one block list `A` with `MemJ4 A` on both memories and every argument of
the frame avoiding `A`. It is the `.call` counterpart of `UBFreeOracleIndepAStepMem`'s bundle `MemAccReach`, and
is discharged the same way (`UBFreeOracleIndepAStepMem.memAccReach_of`):

* `A` is the run's argv blocks (`ArgvBlocks`), fixed once for all oracles by `ArgvStartStmt`
  (`UBFreeOracleIndepAStepMem.argvStart`, proved);
* `MemJ4 A`'s `placed` half is `WfReach` (`wfReach_of_aux`, from `UBFreeOracleIndepAAux`'s `auxReach_stmt`), its
  `noFrag` half is `NoFragReach` (`UBFreeOracleIndepANoFragFn`'s `noFragReach_of_open`);
* the arguments' avoidance is `EnvArgsAvoidReach`, the environment-frame clause of the register
  invariant `EnvAvoidReach`: the arguments of a reached environment frame avoid the argv blocks.
  Unlike a function frame, an environment frame has no `argv` exemption: its arguments are
  evaluated call operands, and F4 never reads `@main`'s `argv` (`argvUnusedL`).

`envMemJ4_of (hS : ArgvStartStmt) (hW : WfReach) (hN : NoFragReach) (hE : EnvArgsAvoidReach) :
EnvMemJ4Stmt` is proved. `stepSimA_call_of_reach (hW) (hN) (hE) : StepSimAOn .call` puts it, at the
proved `argvStart`, into `stepSimA_call_of_memJ4`.

Rule 6 for the clause: `UBFreeOracleIndepAStepCallMemJ4Examples` (a `puts` frame with a
pointer to a global satisfies it; the same frame passed `argv`, or a pointer without provenance,
does not).

**Status: statements and proofs**, with no `sorry`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepCall
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAStepMem (ArgvBlocks ArgvStartStmt WfReach NoFragReach)
open Equiv.Whole.UBFreeOracleIndepAStepKind
set_option autoImplicit false

/-- **Reached environment frames' arguments avoid the argv blocks** (the environment-frame clause
of `UBFreeOracleIndepAStepMem.EnvAvoidReach`, same binders). -/
def EnvArgsAvoidReach : Prop :=
  ∀ m f args o (A : List BlockId), UBFreeOracleIndepAReach.InSetting m f args o →
    ArgvBlocks m f args A → ∀ (e : EnvFrame) (st : List CallFrame) (s : St),
      ReachL m f args o (.exec (.env e) st, s) → ∀ v ∈ e.args, VAvoid A v

/-- `MemJ4 A` at a reached configuration, from `WfReach` and `NoFragReach`. -/
theorem memJ4_of_reach (hW : WfReach) (hN : NoFragReach) {m : Module} {f : FnId}
    {args : M (List Val)} {o : Orc} {A : List BlockId}
    (hC : UBFreeOracleIndepAReach.InSetting m f args o) (hB : ArgvBlocks m f args A) {x : MCfg}
    (hx : ReachL m f args o x) : UBFreeOracleIndepAMemJ.MemJ4 A x.2.mem :=
  ⟨(hW m f args o hC x hx).1.placed, hN m f args o A hC hB x hx⟩

/-- **The discharge of `EnvMemJ4Stmt`** from the argv blocks at the start and three invariants of
reached configurations. -/
theorem envMemJ4_of (hS : ArgvStartStmt) (hW : WfReach) (hN : NoFragReach)
    (hE : EnvArgsAvoidReach) : EnvMemJ4Stmt := by
  intro p m file o x x' hP e st hx _
  obtain ⟨hs, _, ⟨f, args, hst, hr, hr'⟩, hl, h1, _⟩ := hP
  obtain ⟨A, hB⟩ := hS p m file hs f args hst
  have hC : UBFreeOracleIndepAReach.InSetting m f args o := ⟨p, file, hs, hst, hl⟩
  have hC' : UBFreeOracleIndepAReach.InSetting m f args Orc.zero :=
    ⟨p, file, hs, hst, libOk_zero m file⟩
  refine ⟨A, memJ4_of_reach hW hN hC hB hr, memJ4_of_reach hW hN hC' hB hr', ?_⟩
  obtain ⟨c, s⟩ := x
  simp only at hx
  subst hx
  exact hE m f args o A hC hB e st s hr

/-- **`StepSimAOn .call` from the reach invariants**: `stepSimA_call_of_memJ4` with `EnvMemJ4Stmt`
discharged by `envMemJ4_of` at the proved `argvStart`. -/
theorem stepSimA_call_of_reach (hW : WfReach) (hN : NoFragReach) (hE : EnvArgsAvoidReach) :
    StepSimAOn .call :=
  stepSimA_call_of_memJ4 (envMemJ4_of UBFreeOracleIndepAStepMem.argvStart hW hN hE)

end Equiv.Whole.UBFreeOracleIndepAStepCall

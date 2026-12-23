import Equiv.Whole.UBFreeOracleIndepACompose

/-!
# Oracle independence (A): `StepSimAStmt` split by step kind

`StepSimAStmt` (`UBFreeOracleIndepACompose`) is cut into five pieces by one classifier,
`stepKind m x.1`, on the machine state. Because the classifier is a function, the pieces are
disjoint and exhaustive by construction, and `stepSimA_of_kinds` puts them back together.

| `StepKind` | machine states |
|---|---|
| `.ops` | a function frame at `bin`/`icmp`/`cast`/`select`/`freeze`/`extractValue`/`insertValue`/`extractElement`/`insertElement`/`shuffleVector`/`gep`, or at a `br`/`condBr`/`switch`/`unreachable` terminator |
| `.mem` | a function frame at `load`/`store`, or at a call of the intrinsic `memcpy`/`memmove`/`memset` (run inline by `beginCall`) |
| `.alloc` | a function frame at `alloca`; an environment frame that acts (`exit = none`) for a declaration named `malloc` or `free` |
| `.call` | `.call c st` (`init`); a function frame at a `call` of a defined or external callee (`beginCall`) or at a `ret` terminator (`leave`); an environment frame in exit processing (`exit = some _`) or acting for any declaration other than `malloc`/`free` (`puts`, `putchar`, or any other declared external); `.ret r (fr :: st)` (`fnResume`, `EnvFrame.resume`) |
| `.triv` | the rest: a function frame whose function or block does not exist (`fnStep` throws `illFormed`), an environment frame whose declaration does not exist, `.ret r []` (the machine halts), and the instructions and terminators outside F4 (`instL4`/`callL4`/`termL4` false: `fbin`, `fneg`, `fcmp`, `fcast`, `bitextract`, `bitinsert`, `cmpxchg`, `atomicrmw`, `fence`, a call of an indirect callee or of another intrinsic, `invoke`, `resume`, `indirectbr`) |

In an F4 module (`InF4L`, from `UBFreeF4.Setting`) every instruction and terminator of every block
is in F4, so `.triv`'s instruction and terminator arms are vacuous. The rest of `.triv` is a throw of
`illFormed` or the halt, which runs the same at both oracles.

Each piece `StepSimAOn K` is `StepSimAStmt` with the one extra premise `stepKind m x.1 = K`, and
the same conclusion.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepKind
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
set_option autoImplicit false

/-- The five pieces of `StepSimAStmt` (see the module docstring). -/
inductive StepKind where
  | ops | mem | alloc | call | triv
  deriving DecidableEq, Repr

/-- The kind of a function frame's step at instruction `i`. -/
def instKind : Inst → StepKind
  | .call c =>
    match c.callee with
    | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => .mem
    | .defined _ | .external _ => .call
    | _ => .triv
  | .alloca .. => .alloc
  | .load .. | .store .. => .mem
  | .bin .. | .icmp .. | .cast .. | .select .. | .freeze .. | .extractValue .. | .insertValue ..
  | .extractElement .. | .insertElement .. | .shuffleVector .. | .gep .. => .ops
  | _ => .triv

/-- The kind of a function frame's step at terminator `t`. -/
def termKind : Term → StepKind
  | .br _ | .condBr .. | .switch .. | .unreachable => .ops
  | .ret _ => .call
  | _ => .triv

/-- **The kind of a machine step** of module `m` from machine state `x` (`mstep (sem {} m)`:
`init`, `fnStep`, `envStep`, `fnResume`, `EnvFrame.resume`). -/
def stepKind (m : Module) : MState CallTarget CallFrame Ret → StepKind
  | .call _ _ => .call
  | .exec (.fn fr) _ =>
    match m.funcs[fr.fn]? with
    | none => .triv
    | some fn =>
      match fn.blocks[fr.blk]? with
      | none => .triv
      | some b =>
        match b.insts[fr.pc]? with
        | some i => instKind i
        | none => termKind b.term
  | .exec (.env e) _ =>
    if e.exit.isSome then .call
    else
      match m.decls[e.decl]? with
      | some dc => if dc.name = "malloc" ∨ dc.name = "free" then .alloc else .call
      | none => .triv
  | .ret _ [] => .triv
  | .ret _ (_ :: _) => .call

/-- **One piece of `StepSimAStmt`**: `StepSimAStmt` with the premise that the step at `o` is of
kind `K` (`stepKind m x.1 = K`), and the same conclusion. -/
def StepSimAOn (K : StepKind) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (x x' : MCfg), ReachL m f args o x → ReachL m f args Orc.zero x' →
      x.1 = x'.1 → stepKind m x.1 = K → StRen x.2 x'.2 → InvOwn4 x → InvOwn4 x' →
      ∀ (l : List Event) (y : MCfg ⊕ MEnd), machineT {} m o x = .ret l y →
        (∃ s, y = .inr (.error .oom, s)) ∨
          (∃ l' s', machineT {} m Orc.zero x' = .ret l' (.inr (.error .oom, s'))) ∨
          ∃ y', machineT {} m Orc.zero x' = .ret l y' ∧ StepRelA y y'

/-- **The dispatcher**: the five pieces give `StepSimAStmt`. -/
theorem stepSimA_of_kinds (hO : StepSimAOn .ops) (hM : StepSimAOn .mem)
    (hA : StepSimAOn .alloc) (hC : StepSimAOn .call) (hT : StepSimAOn .triv) : StepSimAStmt := by
  intro p m file hs hg f args hst o hl x x' hx hx' h1 hr hi hi' l y hy
  have hK : ∀ K, StepSimAOn K → stepKind m x.1 = K → _ := fun K hK hk =>
    hK p m file hs hg f args hst o hl x x' hx hx' h1 hk hr hi hi' l y hy
  cases e : stepKind m x.1
  · exact hK _ hO e
  · exact hK _ hM e
  · exact hK _ hA e
  · exact hK _ hC e
  · exact hK _ hT e

/-- **`StepSimAStmt` is the conjunction of its pieces** (`stepSimA_of_kinds` and the converse). -/
theorem stepSimA_iff_kinds : StepSimAStmt ↔ ∀ K, StepSimAOn K := by
  refine ⟨fun h K => ?_, fun h => stepSimA_of_kinds (h _) (h _) (h _) (h _) (h _)⟩
  intro p m file hs hg f args hst o hl x x' hx hx' h1 _ hr hi hi' l y hy
  exact h p m file hs hg f args hst o hl x x' hx hx' h1 hr hi hi' l y hy

end Equiv.Whole.UBFreeOracleIndepAStepKind

import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Run

/-!
# UB/control pairs: running one side of a pair

A pair is two `.ll` files with a `main`: `X.ub.ll`, whose run must be UB with a message naming the
check (`ubWith`), or, where the rule is an `unsupported` boundary (LangRef gives it no
consequence), `unsupported` with that message, and `X.ok.ll`, a minimal variant that must not be
UB and returns a known value (`verdict`). Each file is parsed, elaborated with the default options, checked by `Module.wf` and
its `main` run by the reference semantics (`IR.runAt`) at an oracle, the zero oracle by default
(llubi's `--deterministic`), under a `SemCfg`, the reference one by default: the pipeline of
`EndToEnd.runText`.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- The two sides of a pair: the program that must be UB and its control. -/
structure Pair where
  ub : String
  ok : String

/-- How a run ended, in the terms a pair compares. -/
inductive Verdict where
  /-- The function returned the `i32` value `v`. -/
  | ret (v : Int)
  /-- The function returned another value: poison, `void`, another type. -/
  | other
  | ub (why : String)
  | unsupported (what : String)
  /-- The program called `exit` with this status. -/
  | exit (code : Nat)
  /-- Another outcome: `trap`, `oom`, `illFormed`, a stack overflow. -/
  | outcome (o : Outcome)
  /-- Rejected by the parser, the elaborator or `Module.wf`; no such function; or divergence. -/
  | rejected (why : String)
  deriving Repr, BEq, Inhabited

/-- Parse, elaborate, check and run `fname` of `src` under `cfg` at the oracle `o`: the result or
outcome, and the standard output (the bytes of the trace's `out 1` events). -/
def runMain (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) (fname := "main") :
    Except String (Except Outcome Ret × String) := do
  let m ← elaborateText src
  m.wf
  let some f := m.funcs.findIdx? (·.name == fname) | throw s!"no function {fname}"
  match runAt cfg m f [] o with
  | .ret evs (r, _) =>
    let out := evs.foldl (fun acc e => match e with
      | .out 1 bs => acc ++ String.ofList (bs.map (Char.ofNat ·.toNat))
      | _ => acc) ""
    return (r, out)
  | .div _ => throw "diverges"

/-- The verdict of a run of `fname` (`runMain`). -/
def verdict (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) (fname := "main") :
    Verdict :=
  match runMain src cfg o fname with
  | .ok (.ok (.ret (.int 32 (.val x))), _) => .ret x.toInt
  | .ok (.ok _, _) => .other
  | .ok (.error (.ub why), _) => .ub why
  | .ok (.error (.unsupported what), _) => .unsupported what
  | .ok (.error (.exit c), _) => .exit c.toNat
  | .ok (.error e, _) => .outcome e
  | .error e => .rejected e

/-- The standard output of a run that ended (`runMain`); empty if it was rejected. -/
def stdout (src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) : String :=
  match runMain src cfg o with
  | .ok (_, out) => out
  | .error _ => ""

/-- `needle` occurs in `s`. -/
def hasSub (s needle : String) : Bool := (s.splitOn needle).length > 1

/-- **The UB side of a pair:** the run is UB, and its message contains `needle`, which names the
check that fired (for a check that makes a value poison, the use that turns the poison into UB:
`noundef` or `br on poison`). -/
def ubWith (needle src : String) (cfg : SemCfg := {}) (o : Orc := Orc.zero) (fname := "main") :
    Bool :=
  match verdict src cfg o fname with
  | .ub why => hasSub why needle
  | _ => false

/-- `src` with every occurrence of `attr` removed: the UB side of a pair whose check only makes a
value poison, without the attribute or metadata, must be defined, so the attribute is the cause. -/
def without (src attr : String) : String := src.replace attr ""

#guard hasSub "readonly: a store through the parameter" "readonly:"
#guard !hasSub "readonly" "readnone"
#guard without "ptr nonnull noundef %p" "nonnull " == "ptr noundef %p"

end LLVM2Lean.Tests.IR.Sem.Pairs

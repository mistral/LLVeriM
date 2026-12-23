import SvComp.Termination
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.Frontend.Verified
import Lean.Data.Json.Printer

namespace SvComp
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- Proof-grade target and alias metadata requirements, without pending/assume-unmodelled. -/
def proofOptions : Elab.Options := { requireTarget := true, noAliasMd := true }

/-- Parse and elaborate a module once, for admission, execution and the canonical properties. With
`digest?`, the parsed module's verified digest (`Frontend.verifiedTextOf` + SHA-256) must match
`digest?`, checked before elaboration. -/
def load (src : ByteArray) (digest? : Option String := none) : Except String Module := do
  let raw ← parseModuleBytes src
  if let some expected := digest? then
    let actual := sha256Hex (verifiedTextOf raw).toUTF8
    if actual != expected then
      throw s!"verified digest mismatch: expected {expected}, got {actual}"
  let m ← elaborateWith proofOptions raw
  m.wf
  return m

structure Cli where
  cfg : Config := {}
  fuel : Nat := 10000
  seed : Nat := 0
  /-- Explicit environment answers, in order, replacing the seeded oracle when present. -/
  env : Option (List Nat) := none
  admitOnly : Bool := false
  file : Option String := none

private def natArg (flag value : String) : Except String Nat :=
  match value.toNat? with
  | some n => .ok n
  | none => .error s!"{flag} requires a natural number"

private def parseArgs (c : Cli) : List String → Except String Cli
  | [] => if c.file.isSome then pure c else throw "missing FILE"
  | "--property" :: p :: rest => do
    let property ← match p with
      | "unreach-call" => pure Property.unreachCall
      | "valid-memsafety" => pure Property.validMemsafety
      | "no-overflow" => pure Property.noOverflow
      | "termination" => pure Property.termination
      | _ => throw s!"unknown property {p}"
    let cfg := if property == .termination then termConfig else { c.cfg with property }
    parseArgs { c with cfg } rest
  | "--target" :: target :: rest => parseArgs { c with cfg := { c.cfg with target } } rest
  | "--fuel" :: n :: rest => do parseArgs { c with fuel := ← natArg "--fuel" n } rest
  | "--seed" :: n :: rest => do parseArgs { c with seed := ← natArg "--seed" n } rest
  | "--env" :: xs :: rest => do
    let env ← (xs.splitOn ",").mapM (natArg "--env")
    parseArgs { c with env := some env } rest
  | "--admit-only" :: rest => parseArgs { c with admitOnly := true } rest
  | f :: rest =>
    if f.startsWith "--" then throw s!"unknown or incomplete option {f}"
    else if c.file.isSome then throw "multiple input files"
    else parseArgs { c with file := some f } rest

/-- Reproducible witness search only. Default seed 0 is the all-zero oracle; each nonzero seed
supplies full-width defined integer answers (not the sparse havoc oracle). -/
def searchOracle (seed : Nat) : Orc :=
  if seed = 0 then Orc.zero else
    { Orc.zero with env := fun i =>
      let z := (UInt64.ofNat seed + UInt64.ofNat (i + 1) * 0x9E3779B97F4A7C15)
      let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
      let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
      (z ^^^ (z >>> 31)).toNat }

private def report (status reason subproperty : String) : Lean.Json :=
  Lean.Json.mkObj [("status", .str status), ("admitted", .bool (status != "rejected")),
    ("reason", .str reason),
    ("subproperty", .str subproperty),
    ("scope", .str "admitted LP64 LLVM; C poison/subobject bridge trusted"),
    ("valid_memtrack", .str "stack-only/no-heap invariant required; heap bridge blocked")]

private def termJson (status reason outcome : String) : Lean.Json :=
  Lean.Json.mkObj [("status", .str status), ("admitted", .bool true), ("reason", .str reason),
    ("subproperty", .str "termination"), ("outcome", .str outcome),
    ("scope", .str "admitted LP64 LLVM; C poison/subobject bridge trusted")]

/-- The run mode of `termination`: one oracle's run with fuel through `TStep.check`. For a bad
outcome, `outcome` names the outcome's constructor (`ub`, `oom`, ...) and `reason` gives it in
full. -/
private def termReport (r : TStep.Verdict MEnd) : Lean.Json :=
  match r with
  | .halts (.ok r, _) =>
    let why := match r with | .ret _ => "main returned" | .unwind _ => "exception out of main"
    termJson "terminated" s!"one oracle terminated ({why}); not a termination proof" ""
  | .halts (.error e, _) =>
    if Outcome.termBad e then
      let outcome := match e with
        | .ub _ => "ub" | .unsupported _ => "unsupported" | .illFormed _ => "ill-formed"
        | .oom => "oom" | .stackOverflow => "stack-overflow" | .exit _ => "exit" | .trap => "trap"
        | .cut _ => "cut"
      termJson "bad-outcome" s!"{repr e}" outcome
    else
      termJson "terminated" s!"one oracle terminated (defined end {repr e}); not a termination proof" ""
  | .lasso lead n =>
    termJson "lasso" s!"non-terminating lasso (stem {lead}, cycle {n})" ""
  | .unknown =>
    termJson "fuel-exhausted" "fuel exhausted; inconclusive" ""

def checkFile (c : Cli) (src : ByteArray) : Lean.Json :=
  match load src with
  | .error why => report "rejected" why "admission"
  | .ok m =>
    match admitModule c.cfg m with
    | .error why => report "rejected" why "admission"
    | .ok main =>
      if c.admitOnly then report "accepted" "admitted; no safety theorem established" "admission"
      else
        let o := (c.env.map (Orc.ofList [])).getD (searchOracle c.seed)
        if c.cfg.property == .termination then
          match (setup m main).run o St.init with
          | .ret _ (.ok c', s) =>
            termReport ((SemM.machineStep (sem termConfig m) o).check c.fuel (.call c' rootStack, s))
          | .ret _ (.error e, s) =>
            if Outcome.termBad e then termReport (.halts (.error e, s))
            else termJson "unknown" s!"initialization outcome: {repr e}" ""
          | .div _ => termJson "unknown" "initialization diverged" ""
        else match check c.cfg m o c.fuel with
        | .violation sub why => report "violation" why sub
        | .unknown why => report "unknown" why ""
        | .runCompleted => report "run-completed" "one oracle completed; not a safety proof" ""

/-- **The `svcomp-check` command** (the executable's root, `MainSvCompCheck.lean`, calls it): parse
the arguments, run `checkFile` on the file and print its JSON report on one line, exit status 0.
Arguments `parseArgs` refuses, or a file it cannot read, print a `rejected` report with the reason
and exit with status 2. -/
def main (args : List String) : IO UInt32 := do
  let out ← IO.getStdout
  match parseArgs {} args with
  | .error why =>
    out.putStrLn (Lean.Json.mkObj [("status", .str "rejected"), ("admitted", .bool false), ("reason", .str why)]).compress
    return 2
  | .ok c =>
    try
      let some file := c.file | return 2
      let src ← IO.FS.readBinFile file
      out.putStrLn (checkFile c src).compress
      return 0
    catch e =>
      out.putStrLn (Lean.Json.mkObj [("status", .str "rejected"), ("admitted", .bool false),
        ("reason", .str e.toString)]).compress
      return 2

end SvComp

import Pbt.ValueLaws
import Pbt.Caps
import Pbt.Printf

/-!
# The properties and their driver

A property is a law `α → Option String × String` over a generated input type `α`: the first
component is `none` when the law holds and otherwise says what went wrong; the second is a label
that classifies the case (reported as a histogram, so that a property that only ever meets
trivial cases shows it).

The driver uses Plausible's generators (`Arbitrary`) and shrinkers (`Shrinkable`) but runs the
loop itself, unlike `Plausible.Testable.runSuite`: case `i` has its own seed (SplitMix64 of
`seed * 1000003 + i`) and size (`i mod (maxSize + 1)`, cycling instead of Plausible's ramp), so a
failure is replayed alone by `pbt --only NAME --seed SEED --from i --n 1`, and each property
reports its label histogram, which `Testable.checkIO` cannot.
-/

namespace Pbt

open Plausible LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend Pbt.Exec

/-! ## Program properties -/

def fuel : Nat := 100000

/-- The first line where two texts differ. -/
def firstDiff (a b : String) : String :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  match ((la.zip lb).zipIdx.find? fun ((x, y), _) => x != y) with
  | some ((x, y), i) => s!"line {i + 1}: `{x}` vs `{y}`"
  | none => s!"lengths {la.length} vs {lb.length} lines"

/-- Where two raw modules differ, as precisely as cheaply possible. -/
def rawDiff (m m' : Raw.Module) : String :=
  let t := print m
  let t' := print m'
  if t != t' then s!"reprinted text differs at {firstDiff t t'}" else
  match (m.functions.zip m'.functions).find? fun (f, f') => !(f == f') with
  | some (f, f') =>
    match ((f.body.getD []).zip (f'.body.getD [])).find? fun (b, b') => !(b == b') with
    | some (b, b') =>
      match (b.insts.zip b'.insts).find? fun (s, s') => !(s == s') with
      | some (s, s') => s!"same text, different statements: {repr s} vs {repr s'}"
      | none => s!"same text, different blocks: {repr b.label}/{repr b.term} vs {repr b'.label}/{repr b'.term}"
    | none => s!"same text, different function headers: {repr f.name} {repr f.params} vs {repr f'.name} {repr f'.params}"
  | none => "same text, different module-level entities"

def Prog.Case.nInsts (c : Prog.Case) : Nat := c.f.blocks.foldl (fun n b => n + b.phis.length + b.insts.length) 0

/-- Whether some block is unreachable from the entry. -/
def Prog.Func.hasUnreachable (f : Prog.Func) : Bool := Id.run do
  let mut seen := [0]
  let mut todo := [0]
  for _ in [0:f.blocks.size] do
    let next := todo.flatMap fun b => (f.blocks.getD b default).term.edges
    todo := next.filter (!seen.contains ·)
    seen := seen ++ todo
  return (List.range f.blocks.size).any (!seen.contains ·)

def sizeLabel (c : Prog.Case) : String :=
  s!"{c.f.blocks.size} block(s){if c.f.hasUnreachable then " (some unreachable)" else ""}"

/-- (a) `parse ∘ print = id` on raw modules, and `print ∘ parse ∘ print = print`. -/
def roundTripLaw (c : Prog.Case) : Option String × String :=
  let raw := c.raw
  let txt := print raw
  let numbered := c.nm.vals.any (· matches .num _) || c.nm.blocks.any (· matches .num _)
  let lbl := if numbered then "with numbered names" else "named only"
  match parseModule txt with
  | .error e => (some s!"the printed module does not parse: {e}", lbl)
  | .ok raw' =>
    if raw' == raw then
      if print raw' == txt then (none, lbl) else (some "print ∘ parse ∘ print ≠ print", lbl)
    else (some s!"parse (print m) ≠ m: {rawDiff raw raw'}", lbl)

/-- Implicit numbering: printed with some numbered values and blocks unnamed, the module parses
back to the same AST (the parser numbers them as `LLParser` does). -/
def implicitLaw (c : Prog.Case) : Option String × String :=
  let n := c.nm.implVals.length + c.nm.implBlocks.length
  let lbl := if n == 0 then "nothing unnamed" else if c.nm.implBlocks.isEmpty then "unnamed values"
    else "unnamed values and blocks"
  match parseModule c.implicitText with
  | .error e => (some s!"the module with unnamed entities does not parse: {e}", lbl)
  | .ok raw' => if raw' == c.raw then (none, lbl)
    else (some s!"numbering differs: {rawDiff c.raw raw'}", lbl)

/-- (b) A generated well-formed module elaborates, and the result passes `Module.wf`. -/
def elabLaw (c : Prog.Case) : Option String × String :=
  match elabCheck c.raw with
  | .error e => (some e, sizeLabel c)
  | .ok _ => (none, sizeLabel c)

/-- The interpreter at the zero oracle against the integer model (`Exec.evalFunc`). -/
def modelLaw (c : Prog.Case) (mutant : Nat := 0) : Option String × String :=
  match elabCheck c.raw with
  | .error e => (some e, "rejected")
  | .ok m =>
    let got := run' {} m 0 c.argVals Orc.zero fuel
    let want := evalFunc c.f c.args 0 mutant
    match got, want with
    | .ret (.int w pv), .ret v =>
      let gotV := match pv with | .val x => some x.toNat | .poison => none
      if w == c.f.ret && gotV == v then (none, if v.isNone then "ret poison" else "ret value")
      else (some s!"semantics returns i{w} {repr pv}, model {v}", "mismatch")
    | .out (.ub _), .ub why => (none, s!"UB ({why})")
    | _, _ => (some s!"semantics {repr got}, model {repr want}", "mismatch")

/-- Whether every `ret` returns the result of a `freeze`. -/
def returnsFreeze (f : Prog.Func) : Bool :=
  let frozen := f.blocks.toList.flatMap fun b => b.insts.filterMap fun i =>
    if i.op matches .freeze _ then some i.id else none
  f.blocks.all fun b => match b.term with
    | .ret (.var id) => frozen.contains id
    | .ret _ => false
    | _ => true

/-- `freeze` never returns poison, at the zero oracle and at the case's random oracle; and no run
at a random oracle is `illFormed`, stuck or out of fuel. -/
def freezeLaw (c : Prog.Case) : Option String × String :=
  match elabCheck c.raw with
  | .error e => (some e, "rejected")
  | .ok m =>
    let rf := returnsFreeze c.f
    let check (o : Orc) (which : String) : Option String :=
      match run' {} m 0 c.argVals o fuel with
      | .ret (.int _ .poison) => if rf then some s!"returned poison through freeze at the {which} oracle" else none
      | .out (.illFormed w) => some s!"illFormed at the {which} oracle: {w}"
      | .stuck => some s!"stuck at the {which} oracle"
      | .timeout => some s!"out of fuel at the {which} oracle"
      | _ => none
    let lbl := if rf then "returns a freeze" else "other"
    match check Orc.zero "zero" with
    | some e => (some e, lbl)
    | none => (check (oracleOf c.oracle) "random", lbl)

/-! ## The driver -/

/-- SplitMix64's finaliser: consecutive seeds give unrelated generators (`mkStdGen` of nearby
seeds gives nearby first draws). -/
def mix (x : Nat) : Nat :=
  let m := 2 ^ 64
  let z := (x + 0x9E3779B97F4A7C15) % m
  let z := ((z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9) % m
  let z := ((z ^^^ (z >>> 27)) * 0x94D049BB133111EB) % m
  z ^^^ (z >>> 31)

/-- Run `g` at `size` with its own seed. -/
def sample {α : Type} (g : Gen α) (size seed : Nat) : Except String α :=
  match ((StateT.run g (ULift.up (mkStdGen (mix seed)))).run (ULift.up size)) with
  | .ok (a, _) => .ok a
  | .error (.genError e) => .error e

structure Failure where
  index : Nat
  input : String
  message : String
  shrinks : Nat

structure Report where
  name : String
  cases : Nat
  ms : Nat
  failure : Option Failure := none
  labels : List (String × Nat) := []

/-- The kind of a failure: a rejection by the front end or the checker is not the same failure
as a wrong result, so shrinking never trades one for the other. -/
def category (msg : String) : String :=
  (["elaborate:", "wf:", "the printed module does not parse", "front end rejects"].find?
    (msg.startsWith ·)).getD "other"

/-- Shrink a failing input greedily: take the first candidate that still fails in the same
category, at most `budget` times. -/
def shrinkLoop {α : Type} [Shrinkable α] (law : α → Option String × String) :
    Nat → Nat → α → String → α × String × Nat
  | 0, k, x, msg => (x, msg, k)
  | budget + 1, k, x, msg =>
    match (Shrinkable.shrink x).findSome? fun y =>
        (law y).1.bind fun m => if category m == category msg then some (y, m) else none with
    | some (y, msg') => shrinkLoop law budget (k + 1) y msg'
    | none => (x, msg, k)

structure Prop' where
  name : String
  doc : String
  /-- Default number of cases. -/
  cases : Nat
  run : (n maxSize seed start : Nat) → IO Report

def bump (labels : List (String × Nat)) (l : String) : List (String × Nat) :=
  if labels.any (·.1 == l) then labels.map fun (k, v) => if k == l then (k, v + 1) else (k, v)
  else labels ++ [(l, 1)]

def mkProp {α : Type} [Repr α] [Shrinkable α] [Arbitrary α] (name doc : String) (cases : Nat)
    (law : α → Option String × String) : Prop' :=
  { name, doc, cases, run := fun n maxSize seed start => do
      let t0 ← IO.monoMsNow
      let mut labels : List (String × Nat) := []
      let mut done := 0
      let mut failure : Option Failure := none
      for i in [start:start + n] do
        -- The size depends on the index only, so `--from i --n 1` replays case `i`.
        let size := i % (maxSize + 1)
        match sample (Arbitrary.arbitrary : Gen α) size (seed * 1000003 + i) with
        | .error e => failure := some ⟨i, "", s!"generator failed: {e}", 0⟩; break
        | .ok x =>
          let (r, l) := law x
          done := done + 1
          labels := bump labels l
          if let some msg := r then
            let (y, msg', k) := shrinkLoop law 300 0 x msg
            failure := some ⟨i, reprStr y, msg', k⟩
            break
      let t1 ← IO.monoMsNow
      return { name, cases := done, ms := t1 - t0, failure, labels } }

/-- The last component of a `repr`: `Pbt.Value.BitLaw.shlNuw` is `shlNuw`. -/
def short {α : Type} [Repr α] (x : α) : String := ((reprStr x).splitOn ".").getLast!

def opsLabel : Value.FlagCase → String
  | .bin w op _ _ a b => match Model.bin w op {} (Value.residue a) (Value.residue b) with
    | .ub => s!"{short op} UB"
    | _ => if Model.isDiv op then s!"{short op} defined" else "other op"
  | .icmp .. => "icmp"
  | .cast .. => "cast"

/-- Every property, in the order they run. -/
def all : List Prop' := [
  mkProp "flags" "adding a poison flag only adds poison (binary ops, icmp samesign, trunc/zext flags)"
    5000 fun c => (Value.flagsLaw c, match c with
      | .bin .. => "binary" | .icmp .. => "icmp" | .cast .. => "cast"),
  mkProp "ops" "operation table = integer model: UB exactly on LangRef's division conditions, poison exactly on the flags', values equal"
    5000 fun (o : Value.OpCase) => (Value.opsLaw o.c, opsLabel o.c),
  mkProp "freeze-value" "Val.freeze: no poison leaf, defined leaves kept, poison leaf k takes choice k"
    3000 fun c => (Value.freezeLaw c, if Value.noPoison c.v then "no poison in input" else "poison in input"),
  mkProp "flag-bits" "poisonCond's shift-back tests = LangRef's bit-level wording (shl nuw/nsw, lshr/ashr exact, trunc nuw/nsw)"
    5000 fun c => (Value.bitLaw c, short c.law),
  mkProp "intrinsics" "bswap byte law, funnel shifts, saturating ops = integer model"
    3000 fun c => (Value.intrLaw c, short c.law),
  mkProp "printf" "Libc.format on integer conversions, %c and %% = a model of C17 7.21.6.1 (with the bulk cap)"
    5000 Printf.law,
  mkProp "roundtrip" "parse (print m) = m and print (parse (print m)) = print m on generated raw modules"
    2000 roundTripLaw,
  mkProp "implicit-names" "unnamed values and unlabeled blocks are numbered back as LLParser does"
    2000 implicitLaw,
  mkProp "elab" "generated well-formed modules elaborate and pass Module.wf" 2000 elabLaw,
  mkProp "model" "interpreter at the zero oracle = integer model of the generated function" 5000 modelLaw,
  mkProp "freeze" "a returned freeze is never poison; no run at a random oracle is illFormed, stuck or out of fuel"
    1000 freezeLaw,
  mkProp "caps" "a capped run is unsupported (bulk cap) or the uncapped run at some allocation-failure oracle"
    2000 fun c => Caps.law c]

/-- Deliberately wrong variants, each of which must fail: evidence that the generators reach the
cases that matter and that the driver reports and shrinks a failure. -/
def canaries : List Prop' := [
  mkProp "canary-mul0" "model with the constant fold x*0 → 0, which erases poison"
    1000 fun c => modelLaw c (mutant := 1),
  mkProp "canary-smin" "model that computes llvm.smin as llvm.umin (an elaborator mapping slip)"
    1000 fun c => modelLaw c (mutant := 2),
  mkProp "canary-sdiv" "ops against a model without the rule that a poison dividend of sdiv/srem by -1 is UB"
    3000 fun (o : Value.OpCase) => (Value.opsLaw o.c (poisonDividend := false), ""),
  mkProp "canary-flags" "the flag law reversed: eval fl ⊑ eval (fl ∪ extra)"
    3000 fun (c : Value.FlagCase) => (match c with
      | .bin _ op fl ex a b => if op.eval fl a b ⊑ op.eval (Value.IFlags.union fl ex) a b then none
          else some "removing flags removed poison"
      | _ => none, ""),
  mkProp "canary-caps" "caps claiming that a capped run equals the uncapped one (no failure oracle)"
    300 fun c => Caps.law c (depth := some 1)]

end Pbt

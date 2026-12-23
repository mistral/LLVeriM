import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec
import Pbt.Prog
import Pbt.Model

/-!
# Running generated programs, and the integer model of a generated function

`run` is the interpreter's pipeline (`Interp.lean`: elaborate, `Module.wf`, the fuelled
machine `Exec.run`), without its JSON layer and with an explicit configuration and oracle, so that
a property can compare runs. (`Interp.lean` defines `main`, so the test executable cannot import
it.)

`evalFunc` runs a generated `Prog.Func` on `Pbt.Model`: an independent reading of LangRef, with
control flow, phis and the UB of a poison branch condition or switch value added.
-/

namespace Pbt.Exec

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-- How a run ends, comparable. -/
inductive RunRes where
  | ret (v : Val)
  | unwind
  | out (o : Outcome)
  | timeout
  | stuck
  deriving DecidableEq, Repr, Inhabited

def RunRes.ofHalt : Exec.Halt Event MCfg MEnd → RunRes
  | .done _ (.ok (.ret v), _) => .ret v
  | .done _ (.ok (.unwind _), _) => .unwind
  | .done _ (.error e, _) => .out e
  | .outOfFuel .. => .timeout
  | .stuck _ => .stuck

/-- Internal-oracle answers from a list (`0` beyond it); environment answers all `0`. The list is
read as an array, so that each answer takes constant time. -/
def oracleOf (cs : List Nat) : Orc :=
  let a := cs.toArray
  ⟨fun k => a[k]?.getD 0, fun _ => 0⟩

/-- Run defined function `f` of `m` on `args` at oracle `o`, observing configurations with `tap`. -/
def run {O : Type} (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc) (fuel : Nat)
    (tap : O → MCfg → List Event → O) (o₀ : O) : RunRes × O :=
  letI : Who := Who.main  -- a sequential run: the main thread's (`Interp.lean`)
  let setup : M CallTarget := do
    initModule m
    return { code := .fn f, args }
  let (h, x) := IR.Exec.run cfg m setup o tap fuel o₀
  (RunRes.ofHalt h, x)

/-- The standard output of a run (the `out 1` events, `Exec.stdout`). -/
def Halt.stdout : IR.Exec.Halt Event MCfg MEnd → List UInt8
  | .done evs _ | .outOfFuel evs _ | .stuck evs => (IR.Exec.stdout evs).toList

/-- `run`, with the run's standard output. -/
def runOut {O : Type} (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc)
    (fuel : Nat) (tap : O → MCfg → List Event → O) (o₀ : O) : (RunRes × List UInt8) × O :=
  letI : Who := Who.main
  let setup : M CallTarget := do
    initModule m
    return { code := .fn f, args }
  let (h, x) := IR.Exec.run cfg m setup o tap fuel o₀
  ((RunRes.ofHalt h, Halt.stdout h), x)

/-- Run without observer. -/
def run' (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc) (fuel : Nat) : RunRes :=
  (run cfg m f args o fuel (fun () _ _ => ()) ()).1

/-- The front end and the checker, as `llvm2lean-run` applies them. -/
def elabCheck (raw : Raw.Module) : Except String Module := do
  let m ← (elaborate raw).mapError ("elaborate: " ++ ·)
  match m.wf with
  | .ok () => pure m
  | .error e => throw s!"wf: {e}"

/-! ## The model of a generated function -/

inductive MRes where
  | ret (v : Option Nat)
  | ub (why : String)
  deriving Repr, BEq, Inhabited

def litVal (w : Nat) : Prog.Lit → Option Nat
  | .int v => some (Model.norm w v)
  | .bool b => some (if b then 1 else 0)
  -- The semantics reads `undef` as `poison` (`Const.eval_undef`; docs: readings of LangRef, "undef
  -- read as poison"): an over-approximation the model follows.
  | .poison | .undef => none

abbrev MEnv := Std.HashMap Nat (Option Nat)

def opnd (env : MEnv) (w : Nat) : Prog.Opnd → Option Nat
  | .var id => env.getD id none
  | .lit l => litVal w l

/-- An integer intrinsic of width `w` (LangRef "Standard C/C++ Library Intrinsics", "Bit
Manipulation Intrinsics", "Arithmetic with Saturation", `llvm.expect`): poison in, poison out;
`abs` of `INT_MIN` is `INT_MIN` or, with `is_int_min_poison`, poison; `ctlz`/`cttz` of `0` is `w`
or, with `is_zero_poison`, poison; `bswap` reverses the bytes; funnel shifts concatenate, shift by
the amount modulo `w` and keep a half; saturating operations clamp the exact result. -/
def intrinsic (name : String) (w : Nat) (args : List (Option Nat)) (imm : Option Bool) :
    Option Nat := do
  let xs ← args.mapM id
  let x := xs.getD 0 0
  let y := xs.getD 1 0
  let z := xs.getD 2 0
  let (sx, sy) := (Model.sgn w x, Model.sgn w y)
  let flag := imm.getD false
  let clampU (i : Int) : Nat := if i < 0 then 0 else if 2 ^ w ≤ i then 2 ^ w - 1 else i.toNat
  let clampS (i : Int) : Nat := Model.norm w (max (-(2 ^ (w - 1) : Int)) (min (2 ^ (w - 1) - 1) i))
  let bitLen (n : Nat) : Nat := (List.range w).foldl (fun l k => if Model.bit n k then k + 1 else l) 0
  match name with
  | "umin" => some (min x y)
  | "umax" => some (max x y)
  | "smin" => some (if sx ≤ sy then x else y)
  | "smax" => some (if sx ≤ sy then y else x)
  | "uadd.sat" => some (clampU (x + y))
  | "usub.sat" => some (clampU ((x : Int) - y))
  | "sadd.sat" => some (clampS (sx + sy))
  | "ssub.sat" => some (clampS (sx - sy))
  | "abs" => if x == 2 ^ (w - 1) then (if flag then none else some x) else some (Model.norm w sx.natAbs)
  | "ctlz" => if x == 0 then (if flag then none else some w) else some (w - bitLen x)
  | "cttz" => if x == 0 then (if flag then none else some w) else
      some (((List.range w).find? (Model.bit x ·)).getD w)
  | "ctpop" => some ((List.range w).countP (Model.bit x ·))
  | "bswap" => some ((List.range (w / 8)).foldl (fun acc k => acc + (x / 2 ^ (8 * k) % 256) * 2 ^ (8 * (w / 8 - 1 - k))) 0)
  | "fshl" => some ((x * 2 ^ w + y) * 2 ^ (z % w) / 2 ^ w % 2 ^ w)
  | "fshr" => some ((x * 2 ^ w + y) / 2 ^ (z % w) % 2 ^ w)
  | "expect" => some x
  | _ => none

/-- Field `field` of `llvm.<name>.with.overflow.iW`: the wrapped result, or whether the exact
result does not fit (signed for `s*`, unsigned for `u*`); both fields poison if an operand is. -/
def overflow (name : String) (w field : Nat) (a b : Option Nat) : Option Nat := do
  let x ← a
  let y ← b
  let (sx, sy) := (Model.sgn w x, Model.sgn w y)
  let (exact, signed) : Int × Bool := match name with
    | "sadd" => (sx + sy, true) | "uadd" => (x + y, false)
    | "ssub" => (sx - sy, true) | "usub" => ((x : Int) - y, false)
    | "smul" => (sx * sy, true) | _ => (x * y, false)
  if field == 0 then return Model.norm w exact
  let fits := if signed then Model.fitsS w exact else 0 ≤ exact && exact < 2 ^ w
  return if fits then 0 else 1

/-- One instruction: its value, or UB. `frz` is what `freeze` of poison gives. -/
def evalInst (env : MEnv) (frz : Nat) (i : Prog.Inst) (mutant : Nat := 0) :
    Except String (Option Nat) :=
  let v := opnd env
  match i.op with
  -- The canary: a constant fold `x * 0 → 0` that erases poison.
  | .bin .mul fl a b =>
    if mutant == 1 && (a == .lit (.int 0) || b == .lit (.int 0)) then .ok (some 0) else
    match Model.bin i.w .mul fl (v i.w a) (v i.w b) with
    | .ub => .error "mul"
    | .poison => .ok none
    | .val n => .ok (some n)
  | .bin op fl a b =>
    match Model.bin i.w op fl (v i.w a) (v i.w b) with
    | .ub => .error ((reprStr op).splitOn ".").getLast!
    | .poison => .ok none
    | .val n => .ok (some n)
  | .icmp ss p w a b => .ok ((Model.icmp w ss p (v w a) (v w b)).map fun b => if b then 1 else 0)
  -- "If the condition is poison, the result is poison"; otherwise the chosen arm, whatever the
  -- other one is (`LangRef c46feed:14070-14072`).
  | .select c a b => .ok (match v 1 c with
      | none => none
      | some 1 => v i.w a
      | some _ => v i.w b)
  | .freeze a => .ok (some ((v i.w a).getD (frz % 2 ^ i.w)))
  | .cast op fl src a => .ok (Model.cast op fl src i.w (v src a))
  -- Canary 2 confuses `smin` with `umin`.
  | .intr name args imm =>
    .ok (intrinsic (if mutant == 2 && name == "smin" then "umin" else name) i.w (args.map (v i.w)) imm)
  | .ovf name w field a b => .ok (overflow name w field (v w a) (v w b))

/-- Run the function from block `j`, entered from `pred`. Every edge goes forward, so
`f.blocks.size` blocks are enough. -/
def evalFrom (f : Prog.Func) (frz : Nat) (mutant : Nat) : Nat → Nat → Option Nat → MEnv → MRes
  | 0, _, _, _ => .ub "model: out of fuel (not a DAG?)"
  | fuel + 1, j, pred, env =>
    let b := f.blocks.getD j default
    -- Phis read the predecessor's scope, in parallel.
    let env := match pred with
      | none => env
      | some p => b.phis.foldl (init := env) fun e φ =>
          e.insert φ.id (match φ.inc.lookup p with
            | some o => opnd env φ.w o
            | none => none)
    let rec insts (env : MEnv) : List Prog.Inst → Except String MEnv
      | [] => .ok env
      | i :: is => do insts (env.insert i.id (← evalInst env frz i mutant)) is
    match insts env b.insts with
    | .error why => .ub why
    | .ok env =>
      match b.term with
      | .ret a => .ret (opnd env f.ret a)
      | .br t => evalFrom f frz mutant fuel t (some j) env
      -- Branching on poison is UB (`LangRef c46feed:10593-10594`), so is a poison switch value
      -- (`:10639-10640`).
      | .condBr c t e => match opnd env 1 c with
        | none => .ub "br on poison"
        | some 1 => evalFrom f frz mutant fuel t (some j) env
        | some _ => evalFrom f frz mutant fuel e (some j) env
      | .switch w c d cs => match opnd env w c with
        | none => .ub "switch on poison"
        | some x =>
          let t := (cs.find? fun (k, _) => Model.norm w k == x).map (·.2) |>.getD d
          evalFrom f frz mutant fuel t (some j) env

/-- The model's result of `f` on argument residues `args`, `freeze` of poison giving `frz`. -/
def evalFunc (f : Prog.Func) (args : List Nat) (frz : Nat := 0) (mutant : Nat := 0) : MRes :=
  let env : MEnv := (f.params.zip args).foldl (fun e ((id, _), a) => e.insert id (some a)) {}
  evalFrom f frz mutant (f.blocks.size + 1) 0 none env

/-- The arguments of a case, as dynamic values. -/
def _root_.Pbt.Prog.Case.argVals (c : Prog.Case) : List Val :=
  (c.f.params.zip c.args).map fun ((_, w), a) => .int w (.val (BitVec.ofNat w a))

end Pbt.Exec

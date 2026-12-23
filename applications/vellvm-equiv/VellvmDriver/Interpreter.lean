import Vellvm.Semantics.TopLevel
import Vellvm.Syntax.ReprAST
import VellvmDriver.RocqRepr

/-!
# Running the interpreter (not a port: Vellvm's OCaml driver, `ml/interpreter.ml`, `ml/result.ml`)

`TopLevel.interpreter` produces a tree of the events that the semantics leaves to its driver
(`MCFGEbot`: external calls, out of memory, LLVM exceptions, undefined behaviour, debug messages,
failure). `step` walks it as Vellvm's `Interpreter.step` does, matching the same events in the
same order, at the same positions of the sum `MCFGEbot`:
* `ExternalCall` (an external call the semantics does not interpret): the `UninterpretedCall`
  exit;
* `IO_stdout`, `IO_stderr`: write the bytes, continue with `()`;
* `OOME`, `LLVMExcE`, `UBE`: the `OutOfMemory`, `LLVMException`, `UndefinedBehavior` exits;
* `DebugE`: print the debug message when debugging is on (it never is here), continue;
* `FailureE`: the `Failed` exit.

The message of an exit is the location `printer_get_loc ()` reports. Rocq's `printer_object`
(which the port keeps) reports the empty string; Vellvm's extraction replaces it with an OCaml
object recording the location of the current instruction (`ml/extracted/Extract.v`). The
differential test compares the kinds of the exits, not their messages.
-/

namespace VellvmDriver.Interpreter

open ITree
open Vellvm.Numeric
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory

/-- The ways a run ends other than by returning a value (`Result.exit_condition`). -/
inductive exit_condition where
  | UninterpretedCall (msg : String)
  | OutOfMemory (msg : String)
  | UndefinedBehavior (msg : String)
  | Failed (msg : String)
  | LLVMException (msg : String)
  deriving Inhabited, Repr

/-- `Result.string_of_exit_condition`. -/
def string_of_exit_condition : exit_condition → String
  | .UninterpretedCall s => "Uninterpreted Call: " ++ s
  | .OutOfMemory s => "Out Of Memory: " ++ s
  | .UndefinedBehavior s => "Undefined Behavior: " ++ s
  | .Failed s => "Failed: " ++ s
  | .LLVMException s => "LLVM Level Exception: " ++ s

/-- The name of an exit's kind, as `difftest_prog.ml`'s `kind_of_exit` prints it. -/
def kind_of_exit : exit_condition → String
  | .UninterpretedCall _ => "UninterpretedCall"
  | .OutOfMemory _ => "OutOfMemory"
  | .LLVMException _ => "LLVMException"
  | .UndefinedBehavior _ => "UndefinedBehavior"
  | .Failed _ => "Failed"

/-- A Rocq `string` as a Lean `String` (its bytes, read as UTF-8). -/
def ocamlStr (s : string) : String :=
  let b := bytesOfString s
  String.fromUTF8? b |>.getD (String.ofList (b.toList.map fun c => Char.ofNat c.toNat))

/-- `Interpreter.string_of_dvalue`: `show_dvalue` at the interpreter's parameters. -/
def string_of_dvalue (d : dvalue) : String := ocamlStr (show_dvalue d)

/-- `Interpreter.char_of_I8`: the byte of an `i8`. -/
def char_of_I8 (x : Vellvm.Semantics.VellvmIntegers.int8) : UInt8 :=
  (Integers.unsigned 8 x).toInt.toNat.toUInt8

/-- `Interpreter.string_of_bytes`. -/
def string_of_bytes (bytes : List Vellvm.Semantics.VellvmIntegers.int8) : ByteArray :=
  ⟨(bytes.map char_of_I8).toArray⟩

/-- Whether `DebugE` messages are printed (`Interpreter.debug_flag`); off, as in the tests. -/
def debug_flag : Bool := false

/-- The location of the current instruction, as the driver reports it. -/
def loc_str : String := ocamlStr (printer_object.printer_get_loc ())

/-- The trees `TopLevel.interpreter` produces (`Interpreter.interp_state`: `Res dvalue`). -/
abbrev Tree := MCFGbot (Res dvalue)

/-- Write bytes to a stream (`output_bytes`); the stream is flushed, as `interpret` makes
Vellvm's unbuffered. -/
def output_bytes (h : IO.FS.Stream) (b : ByteArray) : IO Unit := do
  h.write b
  h.flush

/-- One step of the driver (`Interpreter.single_step`): the output it writes, if any, and `.inl t`
to continue with `t`, `.inr r` when the run ends with `r`. The cases are `interpreter.ml`'s, in its
order. (A tree is in `Type 1`, which an `IO` action cannot return: the step is a function, and
`step` performs its output.) -/
def single_step (m : Tree) : Option (IO Unit) × (Tree ⊕ Except exit_condition dvalue) :=
  match observe m with
  -- Internal steps compute as nothing
  | .TauF x => (none, .inl x)
  -- We finished the computation
  | .RetF (_, v) => (none, .inr (.ok v))
  -- The ExternalCallE effect
  | .VisF (.inl1 (ExternalCall t _ dvs)) _ =>
      let typ_str := ocamlStr (Vellvm.Syntax.ReprAST.repr_dtyp t)
      let args_str := toString dvs.length
      (none, .inr (.error (.UninterpretedCall
        s!"{loc_str}: Call with return type {typ_str}, {args_str} dvalues.")))
  -- The IO_stdout effect
  | .VisF (.inl1 (IO_stdout bytes)) k =>
      (some (do output_bytes (← IO.getStdout) (string_of_bytes bytes)), .inl (k ()))
  -- The IO_stderr effect
  | .VisF (.inl1 (IO_stderr bytes)) k =>
      (some (do output_bytes (← IO.getStderr) (string_of_bytes bytes)), .inl (k ()))
  -- The OOME effect
  | .VisF (.inr1 (.inl1 _)) _ => (none, .inr (.error (.OutOfMemory loc_str)))
  -- LLVM Exception event
  | .VisF (.inr1 (.inr1 (.inl1 _))) _ => (none, .inr (.error (.LLVMException loc_str)))
  -- UBE event
  | .VisF (.inr1 (.inr1 (.inr1 (.inl1 _)))) _ => (none, .inr (.error (.UndefinedBehavior loc_str)))
  -- The DebugE effect
  | .VisF (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 (Debug _)))))) k =>
      (if debug_flag then some (IO.println s!"DEBUG: {loc_str}") else none, .inl (k ()))
  -- The FailureE effect is a failure
  | .VisF (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 _))))) _ => (none, .inr (.error (.Failed loc_str)))

/-- Run the tree to its end (`Interpreter.step`). `fuel`, if given, bounds the number of steps
(not in Vellvm's driver; `none` runs to the end, as Vellvm does); `none` is returned when it runs
out. -/
partial def step (m : Tree) (fuel : Option Nat := none) :
    IO (Option (Except exit_condition dvalue)) :=
  go m 0
where
  go (m : Tree) (n : Nat) : IO (Option (Except exit_condition dvalue)) :=
    if fuel.any (n ≥ ·) then pure none else
    match single_step m with
    | (none, .inl x) => go x (n + 1)
    | (some out, .inl x) => do out; go x (n + 1)
    | (none, .inr r) => pure (some r)
    | (some out, .inr r) => do out; pure (some r)

/-- `Interpreter.interpret`: run `TopLevel.interpreter` on a linked program, with `args` as
`main`'s arguments. -/
def interpret (args : List String) (prog : Vellvm.Semantics.TopLevel.ll_toplevel_entities) :
    IO (Except exit_condition dvalue) := do
  match ← step (Vellvm.Semantics.TopLevel.interpreter (args.map stringOfLean) prog) with
  | some r => pure r
  | none => pure (.error (.Failed "unreachable: no fuel bound"))

end VellvmDriver.Interpreter

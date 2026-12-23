/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Utils.ITreeUtil
import Vellvm.Semantics.EOU
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.DynamicValues

/-!
# LLVM Events (Rocq: `Vellvm.Semantics.LLVMEvents`)

Vellvm's semantics relies on _Interaction Trees_, a generic data-structure allowing to model
effectful computations. This file defines the interface provided to the interaction trees, that
is the set of events that a LLVM program can trigger: function calls (`CallE`), external calls
(`ExternalCallE`), calls to intrinsics (`IntrinsicE`), the global and local environments
(`GlobalE`, `LocalE`), the frame stack (`StackE`), the memory (`MemoryE`), the choice of an
arbitrary value (`DrawE`), LLVM exceptions (`LLVMExcE`), undefined behaviour (`UBE`), failure
(`FailureE`), running out of memory (`OOME`) and debugging messages (`DebugE`). These events are
then interpreted by the handlers. Ported literally, in the source order.

Notes on the port:
* `Section withParams` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`;
  Lean adds `Pa` to the declarations that use it (the event families on `dvalue`s), as Rocq does
  (the extraction shows which). Rocq's `Arguments DrawE {_} _` is the default here.
* An event family is an inductive family `Type → Type`, each constructor with its answer type;
  the constructors are exported, as Rocq's are global names. Rocq's `void` is `Empty`, `A + B` is
  `A ⊕ B`.
* `trigger e` is ITree's (Rocq's notation `trigger e := ITree.trigger (subevent _ e)`), and Rocq's
  `trigger_cast e` is ITreeUtil's `trigger_cast'` of `subevent e`. A Rocq `{E} `{F -< E}` is
  `{E : Type → Type} [F -< E]`.
* `printer_object` is Rocq's: its fields do nothing (`set_loc` and `get_loc` return the empty
  string, `print_msg` returns `tt`). The extraction replaces it with an OCaml object that records
  the location and prints the messages (`ml/extracted/Extract.v`); that replacement is not part
  of the port.
* `exc` and the sums of events (`CFGEtop`, `MCFGEtop`, …) and their trees (`CFGtop`, …) are
  `abbrev`s, so that instance search (`ReSum`) and unification see through them, as Rocq's do
  (Rocq: `#[export] Hint Unfold CFGEtop CFGtop MCFGEtop MCFGtop MCFGEbot MCFGbot`). The sums keep
  Rocq's order and nesting (`+'` associates to the right in both).
* `withCall : MCFGtop ~> CFGtop` takes its answer type implicitly, as handlers do here:
  `{X : Type} → MCFGtop X → CFGtop X`.
-/

namespace Vellvm.Semantics.LLVMEvents

open ITree
open Vellvm.Utils.ITreeUtil
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Pointer

section withParams

variable [Pa : Params]

/-- Exceptions are carried around as `dvalue`s -/
abbrev exc : Type := dvalue

/-- Interactions with global variables for the LLVM IR. Note: Globals are read-only, except for
the initialization. We could want to reflect this in the events themselves. -/
inductive GlobalE : Type → Type where
  | GlobalWrite (id : raw_id) (dv : dvalue) : GlobalE Unit
  | GlobalRead (id : raw_id) : GlobalE dvalue

export GlobalE (GlobalWrite GlobalRead)

def gwrite {E : Type → Type} [GlobalE -< E] (id : raw_id) (dv : dvalue) : itree E Unit :=
  trigger (GlobalWrite id dv)

def gread {E : Type → Type} [GlobalE -< E] (id : raw_id) : itree E dvalue :=
  trigger (GlobalRead id)

/-- Interactions with local variables for the LLVM IR -/
inductive LocalE : Type → Type where
  | LocalWrite (id : raw_id) (dv : dvalue) : LocalE Unit
  | LocalRead (id : raw_id) : LocalE dvalue

export LocalE (LocalWrite LocalRead)

def lwrite {E : Type → Type} [LocalE -< E] (id : raw_id) (dv : dvalue) : itree E Unit :=
  trigger (LocalWrite id dv)

def lread {E : Type → Type} [LocalE -< E] (id : raw_id) : itree E dvalue :=
  trigger (LocalRead id)

inductive StackE : Type → Type where
  /-- Pushes a fresh environment during a call -/
  | StackPush (args : List (raw_id × dvalue)) : StackE Unit
  /-- Pops it back during a ret -/
  | StackPop : StackE Unit
  /-- Place exception onto the stack, does not pop -/
  | StackRaise : exc → StackE Unit
  /-- Fetches and clears the currently raised exception if there is one -/
  | StackGetExc : StackE (Option exc)

export StackE (StackPush StackPop StackRaise StackGetExc)

def stack_push {E : Type → Type} [StackE -< E] (args : List (raw_id × dvalue)) : itree E Unit :=
  trigger (StackPush args)

def stack_pop {E : Type → Type} [StackE -< E] : itree E Unit :=
  trigger StackPop

def stack_raise {E : Type → Type} [StackE -< E] (e : exc) : itree E Unit :=
  trigger (StackRaise e)

def stack_get_exc {E : Type → Type} [StackE -< E] : itree E (Option exc) :=
  trigger StackGetExc

/-- Interactions with the memory -/
inductive MemoryE : Type → Type where
  | MemPush : MemoryE Unit
  | MemPop : MemoryE Unit
  | Alloca (t : dtyp) (num_elements : N) (align : Option N) : MemoryE dvalue
  | Load (t : dtyp) (a : dvalue) : MemoryE dvalue
  | Store (t : dtyp) (a : dvalue) (v : dvalue) : MemoryE Unit
  | Conv (cv : impure_conversion) (t_from : dtyp) (v : dvalue) (t_to : dtyp) : MemoryE dvalue

export MemoryE (MemPush MemPop Alloca Load Store Conv)

def mem_push {E : Type → Type} [MemoryE -< E] : itree E Unit :=
  trigger MemPush

def mem_pop {E : Type → Type} [MemoryE -< E] : itree E Unit :=
  trigger MemPop

def alloca {E : Type → Type} [MemoryE -< E] (t : dtyp) (num_elements : N) (align : Option N) :
    itree E dvalue :=
  trigger (Alloca t num_elements align)

def load {E : Type → Type} [MemoryE -< E] (t : dtyp) (a : dvalue) : itree E dvalue :=
  trigger (Load t a)

def store {E : Type → Type} [MemoryE -< E] (t : dtyp) (a : dvalue) (v : dvalue) : itree E Unit :=
  trigger (Store t a v)

def conv {E : Type → Type} [MemoryE -< E] (cv : impure_conversion) (t_from : dtyp) (v : dvalue)
    (t_to : dtyp) : itree E dvalue :=
  trigger (Conv cv t_from v t_to)

/-- An event resolving the non-determinism of `freeze`: an arbitrary value of type `dt` (see
Operations/Freeze.v). The executable handler picks a canonical default (Handlers/Draw.v). -/
inductive DrawE : Type → Type where
  | Draw (dt : dtyp) : DrawE dvalue

export DrawE (Draw)

def draw {E : Type → Type} [DrawE -< E] (dt : dtyp) : itree E dvalue :=
  trigger (Draw dt)

/-- Generic calls, refined by `denote_mcfg` -/
inductive CallE : Type → Type where
  /-- `cc`: the calling convention of the call site, which must match the callee's. `t` is the
  return type of the call, and each argument comes with the type the call site passes it at. A
  `dvalue` does not determine its type (poison, empty aggregates), so the callee needs these,
  e.g. to lay out the variadic arguments. -/
  | Call (t : dtyp) (cc : cconv) (f : dvalue) (args : List (dtyp × dvalue)) : CallE (exc ⊕ dvalue)

export CallE (Call)

def call {E : Type → Type} [CallE -< E] (t : dtyp) (cc : cconv) (f : dvalue)
    (args : List (dtyp × dvalue)) : itree E (exc ⊕ dvalue) :=
  trigger (Call t cc f args)

/-- `ExternalCallE` values are the "observable" events by which one should compare the
equivalence of two LLVM IR programs. These should never be interpreted away by the rocq
semantics, except the calls that write to `stdout` and `stderr`: `ExternalCall` represents
interactions with the OS, `IO_stdout` and `IO_stderr` the bytes sent to `stdout` and `stderr`
(printed to the console by `interpreter.ml`). -/
inductive ExternalCallE : Type → Type where
  /-- `t` and the argument types are as for `Call` -/
  | ExternalCall (t : dtyp) (f : dvalue) (args : List (dtyp × dvalue)) : ExternalCallE dvalue
  /-- This event corresponds to writing to the `stdout` channel. -/
  | IO_stdout (str : List int8) : ExternalCallE Unit
  /-- This event corresponds to writing to the `stderr` channel. -/
  | IO_stderr (str : List int8) : ExternalCallE Unit

export ExternalCallE (ExternalCall IO_stdout IO_stderr)

def external_call {E : Type → Type} [ExternalCallE -< E] (t : dtyp) (f : dvalue)
    (args : List (dtyp × dvalue)) : itree E dvalue :=
  trigger (ExternalCall t f args)

def io_stdout {E : Type → Type} [ExternalCallE -< E] (str : List int8) : itree E Unit :=
  trigger (IO_stdout str)

def io_stderr {E : Type → Type} [ExternalCallE -< E] (str : List int8) : itree E Unit :=
  trigger (IO_stderr str)

/-- Call to an intrinsic whose implementation do not rely on the implementation of the memory
model. Intrinsics may raise an exception by returning inl. -/
inductive IntrinsicE : Type → Type where
  /-- `t` and the argument types are as for `Call` -/
  | Intrinsic (t : dtyp) (f : string) (args : List (dtyp × dvalue)) (vararg : Option ptr) :
      IntrinsicE (exc ⊕ dvalue)

export IntrinsicE (Intrinsic)

def intrinsic {E : Type → Type} [IntrinsicE -< E] (t : dtyp) (f : string)
    (args : List (dtyp × dvalue)) (vararg : Option ptr) : itree E (exc ⊕ dvalue) :=
  trigger (Intrinsic t f args vararg)

/-- LLVM exceptions -/
inductive LLVMExcE : Type → Type where
  | LLVMExc : exc → LLVMExcE Empty

export LLVMExcE (LLVMExc)

def raiseLLVM {E : Type → Type} {A : Type} [LLVMExcE -< E] (e : exc) : itree E A :=
  trigger_cast (LLVMExc e)

/-- See src/ml/Extract.v for the special handling of these operation. This function can be
replaced with print operations during extraction to print the error messages of Throw and
(indirectly) ThrowUB: `set_loc` records the current source location (and returns the empty
string), `print_msg` prints a message, `get_loc` formats the location. -/
structure printer : Type where
  mk_printer ::
  printer_set_loc : Option file_info → string
  printer_print_msg : string → Unit
  printer_get_loc : Unit → string

export printer (mk_printer printer_set_loc printer_print_msg printer_get_loc)

def printer_object : printer :=
  mk_printer (fun (_ : Option file_info) => string% "") (fun (_ : string) => ())
    (fun (_ : Unit) => string% "")

def set_loc : Option file_info → string := printer_object.printer_set_loc
def print_msg : string → Unit := printer_object.printer_print_msg
def get_loc : Unit → string := printer_object.printer_get_loc

/-- Undefined behaviour carries a string. -/
inductive UBE : Type → Type where
  | ThrowUB : Unit → UBE Empty

export UBE (ThrowUB)

/-- Since the output type of `ThrowUB` is `void`, we can make it an action with any return
type. -/
def raiseUB {E : Type → Type} [UBE -< E] {X : Type} (msg : string) : itree E X :=
  trigger_cast (ThrowUB (print_msg msg))

/-- Failure. Carries a string for a message. -/
inductive FailureE : Type → Type where
  | Throw : Unit → FailureE Empty

export FailureE (Throw)

def raise {E : Type → Type} {A : Type} [FailureE -< E] (msg : string) : itree E A :=
  trigger_cast (Throw (print_msg msg))

/-- Out of memory / abort. Carries a string for a message. -/
inductive OOME : Type → Type where
  | ThrowOOM : Unit → OOME Empty

export OOME (ThrowOOM)

/-- Since the output type of `ThrowOOM` is `void`, we can make it an action with any return
type. -/
def raiseOOM {E : Type → Type} [OOME -< E] {X : Type} (msg : string) : itree E X :=
  trigger_cast (ThrowOOM (print_msg msg))

/-- Debug is identical to the "Trace" effect from the itrees library, but debug is probably a
less confusing name for us. -/
inductive DebugE : Type → Type where
  | Debug : Unit → DebugE Unit

export DebugE (Debug)

/-- Utilities to conveniently trigger debug events -/
def debug {E : Type → Type} [DebugE -< E] (msg : string) : itree E Unit :=
  trigger (Debug (print_msg msg))

/-- Core effects. -/
abbrev CFGEtop : Type → Type :=
  CallE +' ExternalCallE +' IntrinsicE +' GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +'
    OOME +' LLVMExcE +' UBE +' DebugE +' FailureE

abbrev MCFGEtop : Type → Type :=
  ExternalCallE +' IntrinsicE +' GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +'
    LLVMExcE +' UBE +' DebugE +' FailureE

abbrev CFGtop := itree CFGEtop
abbrev MCFGtop := itree MCFGEtop

def withCall {X : Type} : MCFGtop X → CFGtop X := translate sum1.inr1

/-- For multiple CFG, after interpreting `LocalE` and `MemoryE` and `IntrinsicE` that are memory
intrinsics and `DrawE` -/
abbrev CFGEbot : Type → Type :=
  CallE +' ExternalCallE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE

abbrev MCFGEbot : Type → Type :=
  ExternalCallE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE

abbrev CFGbot := itree CFGEbot
abbrev MCFGbot := itree MCFGEbot

end withParams

def EOU_to_itree {E : Type → Type} [FailureE -< E] [OOME -< E] [UBE -< E] : EOU ~> itree E :=
  fun x => match x with
    | raise_error s => raise s
    | raise_oom s => raiseOOM s
    | raise_ub s => raiseUB s
    | raise_ret v => pure v

end Vellvm.Semantics.LLVMEvents

/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Numeric.Integers
import Vellvm.Numeric.Rocqlib
import Vellvm.Utils.DList
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.DynamicTypes
import Vellvm.Syntax.AstLib
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.Implementations.Memory
import Vellvm.Semantics.Denotation
import Vellvm.Semantics.Handlers

/-!
# Library functions (Rocq: `Vellvm.Semantics.Libraries`)

The semantics of the C library functions that Vellvm defines directly (`puts`, `putchar`): their
denotations as interaction trees, the list `_LIBRARIES` of them, and `library_functions`, the
ones a program declares. Ported literally, in the source order.

Notes on the port:
* Rocq's `Section withParams` (`Context {Pa : Params}`) is a `section` with `variable [Pa :
  Params]`.
* Rocq's patterns `DVALUE_I 8 b` match the width's constructors: `DVALUE_I (xO (xO (xO xH))) b`.
  `Pos.eq_dec 32 sz` is a `Decidable`, matched on. `repr (unsigned x32)` are `VellvmIntegers`'
  (`VInt_Bounded`, as the extraction shows); the `@Integers.eq 8`, `@Integers.zero 8`,
  `@Integers.repr 8` of `puts` are `Integers`', with the width explicit.
* ExtLib's `ret`/`bind`/`fmap` at `itree` are `pure`/`bind`/`<$>` (`inr <$> t` is `ITree.map
  Sum.inr t`); Rocq's triple `(c, bytes, offset)` is `((c, bytes), offset)`; `ITree.iter` is
  written qualified. `DVALUE_Pointer addr` is coerced to a `dvalue` in Rocq
  (`DVALUE_Base`, written out).
* `Rocqlib.proj_sumbool (RawIDOrd.eq_dec s n)` on a `Decidable` is `decide`
  (`Vellvm/Numeric/Rocqlib.lean`); `existsb f l` is `List.any l f`, `filter` is `List.filter`.
* Rocq's `Require Import` of `Handlers`, `Operations`, `IntrinsicsDefinitions` and
  `InterpretationStack` provide nothing this file uses: `Handlers` is imported (it is in the
  closure), `InterpretationStack` is not.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Libraries

open ITree
open Vellvm.Numeric
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.AstLib
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.Memory (ptr_byte_offset)
open Vellvm.Semantics.Denotation (function_denotation)

/-! ## Rocq: `Section withParams` -/

section withParams

variable [Pa : Params]

/-! IO & library functions: `puts`, `putchar`.

* puts: `int puts(const char *s);` The function puts() writes the string s, and a terminating
  newline character, to the stream stdout. The functions fputs() and puts() return a nonnegative
  integer on success and EOF on error.
* putchar: `int putchar (int c);` The function putchar() writes the character c to the stream
  stdout. The functions fputc() and putc() return the value written on success and EOF on error.

SAZ/RAB: it isn't clear what kinds of errors count as "errors" for puts and putchar. Our
implementation will never explicitly return EOF (since that seems to be a stdout stream error).
It will only ever raise "semantic" errors. -/

/-- A semantic function to read an i8 value at `strptr + index` from the memory. Propagates all
memory failures and raises a Vellvm "Failure" if the value read does not concretize to a
DVALUE_I8. -/
def i8_str_index (strptr : ptr) (index : Z) : CFGtop (Integers.bit_int 8) := do
  let iptr ← EOU_to_itree (from_Z index)
  let addr ← EOU_to_itree (ptr_byte_offset strptr iptr)
  let d_byte ← load (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer addr))
  match d_byte with
  | DVALUE_Base (DVALUE_I (xO (xO (xO xH))) b) => pure b
  | bad => raise (string% "i8_str_index failed with non-DVALUE_I8 " ++ show_dvalue bad)

/-- Semantic function that triggers a single IO_stdout event to print the passed-in character.
The character comes in as an i32, so the function truncates to an i8 to match types with
IO_stdout. -/
def putchar_denotation : function_denotation :=
  let putchar_body (u_char : dvalue) : CFGtop dvalue :=
    match u_char with
    | DVALUE_Base (DVALUE_I sz x32) =>
        match Pos.eq_dec 32 sz with
        | isTrue _ =>
          let x8 : int8 := repr (unsigned x32)
          do
          io_stdout [x8]
          pure (DVALUE_Base (DVALUE_I 8 x8))
        | isFalse _ =>
          raiseUB (string% "putc got non-i32 integer argument")
    | bad => raiseUB (string% "putc got non-i32 argument " ++ show_dvalue bad)
  fun (_ : cconv) (_ : dtyp) (args : List (dtyp × dvalue)) =>
    match args with
    | [(_, char)] => Sum.inr <$> putchar_body char
    | _ => raise (string% "putc called with zero or more than one arguments")

/-- Semantic function that treats `u_strptr` as a C-style string pointer: reads i8 values from
memory until it encounters a null-terminator (i8 0), and triggers an IO_stdout event with the
bytes plus a newline. -/
def puts_denotation : function_denotation :=
  let puts_body (u_strptr : dvalue) : CFGtop dvalue :=
    match u_strptr with
    | DVALUE_Base (DVALUE_Pointer strptr) => do
        let char ← i8_str_index strptr 0
        let bytes ←
          ITree.iter
            (fun (((c, bytes), offset) : (Integers.bit_int 8 × List (Integers.bit_int 8)) × Z) =>
               if Integers.eq 8 c (Integers.zero 8) then
                 -- null terminated string so end the iteration, add the newline
                 pure (.inr ((Integers.repr 8 10) :: bytes))
               else do
                 let next_char ← i8_str_index strptr offset
                 pure (.inl ((next_char, c :: bytes), offset + 1)))
            ((char, []), (1 : Z))
        let v ← io_stdout (Vellvm.Utils.DList.rev_tail_rec bytes)
        pure (DVALUE_Base (DVALUE_I 8 (Integers.zero 8)))
    | bad => raiseUB (string% "puts got non-address argument " ++ show_dvalue bad)
  fun (_ : cconv) (_ : dtyp) (args : List (dtyp × dvalue)) =>
    match args with
    | [(_, strptr)] => Sum.inr <$> puts_body strptr
    | _ => raise (string% "puts called with zero or more than one arguments")

/-- *********DO NOT USE DIRECTLY********* Program should ONLY use `built_in_functions`, defined
below, which filters out unused functions from _BUILTINS.

Lists all functions built-in by default. As vellvm gains more, they should go into this list. -/
def _LIBRARIES : List (function_id × function_denotation) :=
  [(Name (string% "puts"), puts_denotation),
   (Name (string% "putchar"), putchar_denotation)]

/-- `built_in_functions`: a list of standard library functions whose semantics can/must be
expressed directly in the semantic model. They are not LLVM intrinsics, so they _do_ get
addresses.

These definitions assume that the built-in functions are declared in the .ll file but that their
semantics as itrees are defined here. Note that the type at which the function is declared in the
ll file should match that used for the semantics, but there is no check about that.

For example, to use the C `<stdio.h> puts` function, one would include the following declaration
as part of the ll file: `declare i32 puts(i8* %str)`. See /tests/io for some examples. -/
def library_functions (decls : List (declaration dtyp)) :
    List (function_id × function_denotation) :=
  List.filter (fun ((n, d) : function_id × function_denotation) =>
            List.any
              (List.map (@dc_name dtyp) decls)
              (fun s => @decide _ (RawIDOrd.eq_dec s n)))
    -- if we have many builtins, pull out this List.map to a let-bind for explicit optimization
    _LIBRARIES

end withParams

end Vellvm.Semantics.Libraries

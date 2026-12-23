/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.IntrinsicsDefinitions

/-!
# Handler for intrinsics (Rocq: `Vellvm.Semantics.Handlers.Intrinsics`)

LLVM _intrinsic_ functions are used like ordinary function calls, but they have a special
interpretation.

- any global identifier that starts with the prefix "llvm." is considered to be an intrinsic
  function
- intrinsic functions must be delared in the global scope (to ascribe them types)
- it is _illegal_ to take the address of an intrinsic function (they do not always map directly
  to external functions, e.g. arithmetic intrinsics may be lowered directly to in-lined assembly on
  platforms that support the operations natively.

As a consequence of the above, it is possible to _statically_ determine that a call is an
invocation of an intrinsic by looking for instructions of the form: `call t @llvm._ (args...)`.

The intrinsics interpreter looks for Calls to intrinsics defined by its argument and runs their
semantic function, raising an error in case of exception. Unknown Calls (either to other
intrinsics or external calls) are passed through unchanged. Ported literally, in the source
order; the lemmas of `Section Structural_Lemmas` (and the instance `eutt_interp_intrinsics`, a
proof) are not ported.

Notes on the port:
* `handle_intrinsics`: Rocq's dependent match `match e in IntrinsicE Y return X = Y -> itree E Y
  with … end eq_refl`, whose unknown-intrinsic case casts `trigger e` by `eq_rect`, is a `match`
  with that motive (on the answer type `X` and `e`) applied to `rfl`, the cast being `Eq.rec`: the
  unknown intrinsic re-triggers the event `e` itself. `named_intrinsic_semantics` is
  called at the section's `E` (`(E := E)`), with the instances of the section (Rocq: `Context {E}
  `{FailureE -< E} `{UBE -< E} `{OOME -< E} `{MemoryE -< E} `{IntrinsicE -< E}`).
* Rocq's `Section PARAMS` (`Variable (E F : Type -> Type)`, `Context `{MemoryE -< F}
  `{FailureE -< F} `{UBE -< F} `{OOME -< F} `{LLVMExcE -< F}`): as Rocq does (`About`, and the
  extraction), `E_trigger` and `F_trigger` take `E F` explicitly, `interp_intrinsics_h` and
  `interp_intrinsics` implicitly, with the four instances they use (`LLVMExcE -< F` is not used).
  Rocq's `Handler E Eff` is `E ~> itree Eff`; the answer types of handlers are implicit, as is
  `interp_intrinsics`'s `R` (Rocq: `[R]`). `case_` is written with its event families named, as
  in `Handlers/Global.lean`.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Handlers.Intrinsics

open ITree
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.IntrinsicsDefinitions

/-! ## Rocq: `Section Intrinsics` -/

section Intrinsics

variable [Pa : Params]

def handle_intrinsics {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] [MemoryE -< E]
    [IntrinsicE -< E] : IntrinsicE ~> itree E :=
  fun {X} (e : IntrinsicE X) =>
    (match (motive := ∀ Y, IntrinsicE Y → X = Y → itree E Y) X, e with
     | _, Intrinsic t fname args varargs =>
         match named_intrinsic_semantics (E := E) t fname with
         | some f => fun pf => f (List.map Prod.snd args) varargs
         | none => fun pf => Eq.rec (motive := fun a _ => itree E a) (trigger e) pf) rfl

end Intrinsics

/-! ## Rocq: `Section PARAMS` -/

section PARAMS

variable [Pa : Params]

-- Notation Eff := (E +' IntrinsicE +' F).

def E_trigger (E F : Type → Type) : E ~> itree (E +' IntrinsicE +' F) := fun e => trigger e
def F_trigger (E F : Type → Type) : F ~> itree (E +' IntrinsicE +' F) := fun e => trigger e

def interp_intrinsics_h {E F : Type → Type} [MemoryE -< F] [FailureE -< F] [UBE -< F]
    [OOME -< F] : (E +' IntrinsicE +' F) ~> itree (E +' IntrinsicE +' F) :=
  (case_ (E := E) (F := IntrinsicE +' F) (E_trigger E F)
    (case_ (E := IntrinsicE) (F := F) handle_intrinsics (F_trigger E F)))

def interp_intrinsics {E F : Type → Type} [MemoryE -< F] [FailureE -< F] [UBE -< F] [OOME -< F]
    {R : Type} : itree (E +' IntrinsicE +' F) R → itree (E +' IntrinsicE +' F) R :=
  interp interp_intrinsics_h

end PARAMS

end Vellvm.Semantics.Handlers.Intrinsics

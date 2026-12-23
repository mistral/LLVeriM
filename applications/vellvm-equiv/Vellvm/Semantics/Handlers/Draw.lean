/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues

/-!
# Draw handler (Rocq: `Vellvm.Semantics.Handlers.Draw`)

Interpretation of `DrawE` (draw an arbitrary dvalue of a given type). The executable handler
returns the canonical default; the propositional spec layer (when wired) makes this
non-deterministic. Ported literally, in the source order.

Notes on the port:
* Rocq's `Section PARAMS` (`Context {Pa : Params}`, `Variable (E G : Type -> Type)`,
  `Context `{FailureE -< G} …`): each definition takes the section variables it uses, with
  Rocq's explicitness (`About`): `E_trigger` and `G_trigger` take `E G` explicitly, `interp_draw_h`
  and `interp_draw` implicitly. The answer types of the handlers are implicit,
  and `itree Effin ~> itree Effout` is written
  `{T : Type} → itree Effin T → itree Effout T` (an `itree` family is not `Type → Type`).
* `trigger e` is ITree's (Rocq's notation `trigger e := ITree.trigger (subevent _ e)`).
* `case_ h₁ h₂` is written with its event families named, `case_ (E := …) (F := …) h₁ h₂`: given
  only handlers whose answer type is implicit, Lean's unifier would otherwise solve the families
  by higher-order patterns (`fun X => E ?n`) instead of `E`.
-/

namespace Vellvm.Semantics.Handlers.Draw

open ITree
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues

/-! ## Rocq: `Section PARAMS` -/

section PARAMS

variable [Pa : Params]

def handle_draw {E : Type → Type} [FailureE -< E] [OOME -< E] [UBE -< E] :
    DrawE ~> itree E :=
  fun e => match e with | Draw τ => EOU_to_itree (default_dvalue_of_dtyp τ)

-- Notation Effin := (E +' DrawE +' G).
-- Notation Effout := (E +' G).

def E_trigger (E G : Type → Type) : E ~> itree (E +' G) :=
  fun e => trigger e

def G_trigger (E G : Type → Type) : G ~> itree (E +' G) :=
  fun e => trigger e

def interp_draw_h {E G : Type → Type} [FailureE -< G] [OOME -< G] [UBE -< G] :
    (E +' DrawE +' G) ~> itree (E +' G) :=
  case_ (E := E) (F := DrawE +' G) (E_trigger E G)
    (case_ (E := DrawE) (F := G) handle_draw (G_trigger E G))

def interp_draw {E G : Type → Type} [FailureE -< G] [OOME -< G] [UBE -< G] {T : Type} :
    itree (E +' DrawE +' G) T → itree (E +' G) T :=
  interp interp_draw_h

end PARAMS

end Vellvm.Semantics.Handlers.Draw

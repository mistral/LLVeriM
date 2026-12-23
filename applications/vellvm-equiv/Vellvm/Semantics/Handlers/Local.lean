/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import ExtLib.Structures.Maps
import Vellvm.Syntax.RawIdMaps
import Vellvm.Syntax.ShowAST
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues

/-!
# Local handler (Rocq: `Vellvm.Semantics.Handlers.Local`)

Interpretation of the `LocalE` events into a state monad. Ported literally, in the source
order; the lemmas of `Section Structural_Lemmas` (and the instances `Proper_interp_local`,
`Proper_interp_local_pointwise`, proofs) are not ported.

Notes on the port:
* `local_env` (Rocq's local notation `map`) is an `abbrev`. `Maps.add`, `Maps.lookup`,
  `Maps.empty` are ExtLib's methods at `Map_rmap`; `show k` on a `raw_id` resolves, in Rocq as
  here, to `DShowShow dshowRawId` (the extraction: `coq_DShowShow dshowRawId k`).
* `ret` in `stateT local_env (itree E)` is ITree's `Monad_stateT` (state first), in `itree E`
  `Monad_itree`; Rocq's `Ret` is ITree's `Ret`.
* `locals_object` is Rocq's no-op debug object (`locals_set` returns `tt`, `locals_get` the
  empty map). The extraction replaces it with an OCaml reference cell for the debugger
  (`ml/extracted/Extract.v`); that replacement is not part of the port.
* `update_locals_ref` takes the instance `[FailureE -< E]` it does not use, as Rocq's does
  (`About`, and the extraction).
* Rocq's `Section PARAMS` (`Variable (E F G : Type -> Type)`, `Context `{FailureE -< G}`): each
  definition takes the section variables it uses, with Rocq's explicitness (`About`): the
  triggers take `E F G` explicitly, `interp_local_h` and `interp_local` implicitly. The answer
  types of handlers are implicit; `itree Effin ~> stateT map (itree Effout)`
  is written `{T : Type} → itree Effin T → stateT local_env (itree Effout) T`. `case_ h₁ h₂` is
  written with its event families named (`case_ (E := …) (F := …)`), as Lean's unifier would
  otherwise solve them by higher-order patterns.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Handlers.Local

open ITree
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ShowAST Vellvm.Utils.StringUtil
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues

/-! ## Rocq: `Section Locals` -/

section Locals

variable [Pa : Params]

abbrev local_env : Type := rmap dvalue
-- #[local] Notation map := (local_env).

def handle_local {E : Type → Type} [FailureE -< E] : LocalE ~> stateT local_env (itree E) :=
  fun e env =>
    match e with
    | LocalWrite k v => pure (Maps.add k v env, ())
    | LocalRead k =>
        match Maps.lookup k env with
        | some v => Ret (env, v)
        | none => raise (string% "Could not look up id " ++ Show.show k)

/-- See `src/ml/extracted/Extract.v` for the OCaml-side patching: in extraction
`locals_set`/`locals_get` become a mutable ref-cell that gives the OCaml debugger live access to
the current locals. The Rocq-level defaults below are pure no-ops. -/
structure debug_locals : Type where
  mk_debug_locals ::
  locals_set : local_env → Unit
  locals_get : Unit → local_env

export debug_locals (mk_debug_locals locals_set locals_get)

def locals_object : debug_locals :=
  mk_debug_locals (fun (_ : local_env) => ()) (fun (_ : Unit) => (Maps.empty : local_env))

def update_locals_ref {E : Type → Type} [FailureE -< E] {T : Type} (e : LocalE T) :
    stateT local_env (itree E) Unit :=
  fun gs => pure (gs, locals_object.locals_set gs)

def handle_local_debug {E : Type → Type} [FailureE -< E] :
    LocalE ~> stateT local_env (itree E) :=
  fun e => do
    let res ← handle_local e
    update_locals_ref e
    pure res

/-! ### Rocq: `Section PARAMS` -/

-- Notation Effin := (E +' F +' LocalE +' G).
-- Notation Effout := (E +' F +' G).

def E_trigger (E F G : Type → Type) {M : Type} : E ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def F_trigger (E F G : Type → Type) {M : Type} : F ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def G_trigger (E F G : Type → Type) {M : Type} : G ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def interp_local_h {E F G : Type → Type} [FailureE -< G] :
    (E +' F +' LocalE +' G) ~> stateT local_env (itree (E +' F +' G)) :=
  (case_ (E := E) (F := F +' LocalE +' G) (E_trigger E F G)
    (case_ (E := F) (F := LocalE +' G) (F_trigger E F G)
      (case_ (E := LocalE) (F := G) handle_local_debug (G_trigger E F G))))

def interp_local {E F G : Type → Type} [FailureE -< G] {T : Type} :
    itree (E +' F +' LocalE +' G) T → stateT local_env (itree (E +' F +' G)) T :=
  interp_state interp_local_h

end Locals

end Vellvm.Semantics.Handlers.Local

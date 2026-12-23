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
# Global handler (Rocq: `Vellvm.Semantics.Handlers.Global`)

Interpretation of the `GlobalE` events into a state monad. Ported literally, in the source
order; the lemmas of `Section Structural_Lemmas` (and the instance `eutt_interp_global`, a proof)
are not ported.

Notes on the port:
* `global_env` (Rocq's local notation `map`) is an `abbrev`. `Maps.add`, `Maps.lookup`,
  `Maps.empty` are ExtLib's methods at `Map_rmap`; `show k` on a `raw_id` resolves, in Rocq as
  here, to `DShowShow dshowRawId` (the extraction: `coq_DShowShow dshowRawId k`).
* `ret` in `stateT global_env (itree E)` is ITree's `Monad_stateT` (state first), in `itree E`
  `Monad_itree`; Rocq's `Ret` is ITree's `Ret`.
* `globals_object` is Rocq's no-op debug object (`globals_set` returns `tt`, `globals_get` the
  empty map). The extraction replaces it with an OCaml reference cell for the debugger
  (`ml/extracted/Extract.v`); that replacement is not part of the port.
* `update_globals_ref` takes the instance `[FailureE -< E]` it does not use, as Rocq's does
  (`About`, and the extraction).
* Rocq's `Section PARAMS` (`Variable (E F G H : Type -> Type)`, `Context `{FailureE -< G}`): each
  definition takes the section variables it uses, with Rocq's explicitness (`About`): the
  triggers take `E F G` explicitly, `interp_global_h` and `interp_global` implicitly. The answer
  types of handlers are implicit; `itree Effin ~> stateT map (itree Effout)`
  is written `{T : Type} → itree Effin T → stateT global_env (itree Effout) T`. `case_ h₁ h₂` is
  written with its event families named (`case_ (E := …) (F := …)`), as Lean's unifier would
  otherwise solve them by higher-order patterns.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Handlers.Global

open ITree
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ShowAST Vellvm.Utils.StringUtil
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues

/-! ## Rocq: `Section Globals` -/

section Globals

variable [Pa : Params]

abbrev global_env : Type := rmap dvalue
-- #[local] Notation map := (global_env).

def handle_global {E : Type → Type} [FailureE -< E] : GlobalE ~> stateT global_env (itree E) :=
  fun e env =>
    match e with
    | GlobalWrite k v => pure (Maps.add k v env, ())
    | GlobalRead k =>
        match Maps.lookup k env with
        | some v => Ret (env, v)
        | none => raise (string% "Could not look up global id " ++ Show.show k)

/-- See `src/ml/extracted/Extract.v` for the OCaml-side patching: in extraction
`globals_set`/`globals_get` become a mutable ref-cell that gives the OCaml debugger live access to
the current globals. The Rocq-level defaults below are pure no-ops. -/
structure debug_globals : Type where
  mk_debug_globals ::
  globals_set : global_env → Unit
  globals_get : Unit → global_env

export debug_globals (mk_debug_globals globals_set globals_get)

def globals_object : debug_globals :=
  mk_debug_globals (fun (_ : global_env) => ()) (fun (_ : Unit) => (Maps.empty : global_env))

def update_globals_ref {E : Type → Type} [FailureE -< E] {T : Type} (e : GlobalE T) :
    stateT global_env (itree E) Unit :=
  fun gs => pure (gs, globals_object.globals_set gs)

def handle_global_debug {E : Type → Type} [FailureE -< E] :
    GlobalE ~> stateT global_env (itree E) :=
  fun e => do
    let res ← handle_global e
    update_globals_ref e
    pure res

/-! ### Rocq: `Section PARAMS` -/

-- Notation Effin := (E +' F +' GlobalE +' G).
-- Notation Effout := (E +' F +' G).

def E_trigger (E F G : Type → Type) {M : Type} : E ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def F_trigger (E F G : Type → Type) {M : Type} : F ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def G_trigger (E F G : Type → Type) {M : Type} : G ~> stateT M (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def interp_global_h {E F G : Type → Type} [FailureE -< G] :
    (E +' F +' GlobalE +' G) ~> stateT global_env (itree (E +' F +' G)) :=
  (case_ (E := E) (F := F +' GlobalE +' G) (E_trigger E F G)
    (case_ (E := F) (F := GlobalE +' G) (F_trigger E F G)
      (case_ (E := GlobalE) (F := G) handle_global_debug (G_trigger E F G))))

def interp_global {E F G : Type → Type} [FailureE -< G] {T : Type} :
    itree (E +' F +' GlobalE +' G) T → stateT global_env (itree (E +' F +' G)) T :=
  interp_state interp_global_h

end Globals

end Vellvm.Semantics.Handlers.Global

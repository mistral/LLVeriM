/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import ExtLib.Structures.Maps
import Vellvm.Syntax.RawIdMaps
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.Handlers.Local

/-!
# Stack handler (Rocq: `Vellvm.Semantics.Handlers.Stack`)

Definition of the handler interpreting the `StackE` events to push and pop the stack of local
frames during function calls. Ported literally, in the source order.

Notes on the port:
* The records keep Rocq's constructor names (`Build_stack_frame`, `mk_debug_local_stack`); their
  projections are exported, as Rocq's are names of the module. `stack` is an `abbrev`.
* `local_stack_object` is Rocq's no-op debug object; `printer_object` (whose `printer_get_loc`
  gives the location recorded in a frame) is Rocq's too, whose `printer_get_loc` returns the empty
  string (`Vellvm/Semantics/LLVMEvents.lean`). The extraction replaces both with OCaml objects
  (`ml/extracted/Extract.v`: a reference cell for the debugger; the location of the current
  instruction, `"[??:??.??-??.??]"` when none was recorded); those replacements are not part of
  the port.
* `ret x ;; k` in `itree E` (Rocq: `ret (local_stack_object.(local_stack_push) frame);; Ret …`) is
  written `ITree.bind (pure x : itree E Unit) (fun _ => k)`: Lean's `do` notation drops a
  statement `pure x` of type `Unit` (the trees are the same, `bind (Ret x) k` being `k x`, but the
  bind is kept, as in Rocq). The destructuring `fun _ e '(env, stk) => …` of the state is a
  `match` on it.
* `List.fold_right f Maps.empty args` is `List.foldr f Maps.empty args`; Rocq's
  `fun '(x, dv) => Maps.add x dv` is a `match` on the pair.
* Rocq's `Section PARAMS` (`Variable (E F G : Type -> Type)`, `Context `{FailureE -< E +' F +'
  G}`): as in `Handlers/Global.lean`, the triggers take `E F G` explicitly, `interp_local_stack_h`
  and `interp_local_stack` implicitly; `case_` is written with its event families named.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Handlers.Stack

open ITree
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local

/-! ## Rocq: `Section StackMap` -/

section StackMap

variable [Pa : Params]

structure stack_frame : Type where
  Build_stack_frame ::
  stack_vars : local_env
  stack_exc : Option dvalue
  stack_loc : Option string

export stack_frame (Build_stack_frame stack_vars stack_exc stack_loc)

abbrev stack : Type := List stack_frame

/-- See `src/ml/extracted/Extract.v` for the OCaml-side patching: in extraction these hooks become
a mutable ref-cell that backs the OCaml debugger's view of the call stack. Default Rocq
implementations are pure no-ops. -/
structure debug_local_stack : Type where
  mk_debug_local_stack ::
  local_stack_set : stack_frame → Unit
  local_stack_get : Unit → stack
  local_stack_push : stack_frame → Unit
  local_stack_pop : Unit → Unit

export debug_local_stack (mk_debug_local_stack local_stack_set local_stack_get local_stack_push
  local_stack_pop)

def local_stack_object : debug_local_stack :=
  mk_debug_local_stack (fun (_ : stack_frame) => ()) (fun (_ : Unit) => [])
    (fun (_ : stack_frame) => ()) (fun (_ : Unit) => ())

def handle_stack {E : Type → Type} [FailureE -< E] :
    StackE ~> stateT (stack_frame × stack) (itree E) :=
  fun e s =>
    match s with
    | (env, stk) =>
      match e with
      | StackPush args =>
          let init := List.foldr (fun (p : raw_id × dvalue) => match p with
            | (x, dv) => Maps.add x dv) (Maps.empty : local_env) args
          let frame := Build_stack_frame init none (some (printer_object.printer_get_loc ()))
          ITree.bind (pure (local_stack_object.local_stack_push frame) : itree E Unit) (fun _ =>
          Ret ((frame, env :: stk), ()))
      | StackPop =>
          match stk with
          | [] => raise (string% "Tried to pop too many stack frames.")
          | (env' :: stk') =>
              ITree.bind (pure (local_stack_object.local_stack_pop ()) : itree E Unit) (fun _ =>
              Ret ((env', stk'), ()))
      | StackRaise x =>
          let new_frame := Build_stack_frame env.stack_vars (some x) env.stack_loc
          Ret ((new_frame, stk), ())
      | StackGetExc =>
          -- Consuming read: clear the slot so a landingpad reached without a fresh `StackRaise`
          -- errors out instead of seeing a stale payload.
          let new_frame := Build_stack_frame env.stack_vars none env.stack_loc
          Ret ((new_frame, stk), env.stack_exc)

def upd_local_sf (env : stack_frame) (l : local_env) : stack_frame :=
  { stack_vars := l,
    stack_exc := env.stack_exc,
    stack_loc := env.stack_loc }

/-- Transform a local handler that works on maps to one that works on stacks. Also sync the
OCaml-side `local_stack_object` on every local event so the debugger sees an up-to-date top
frame. The sync is a no-op in pure Rocq (see `local_stack_object`) and is replaced by a ref-cell
update on extraction. -/
def handle_local_stack {E : Type → Type} [FailureE -< E]
    (h : LocalE ~> stateT local_env (itree E)) :
    LocalE ~> stateT (stack_frame × stack) (itree E) :=
  fun e s =>
    match s with
    | (env, stk) => do
      let (lenv, r) ← h e env.stack_vars
      let new_frame := upd_local_sf env lenv
      ITree.bind (pure (local_stack_object.local_stack_set new_frame) : itree E Unit) (fun _ =>
      pure ((new_frame, stk), r))

/-! ### Rocq: `Section PARAMS` -/

-- Notation Effin := (E +' F +' (LocalE +' StackE) +' G).
-- Notation Effout := (E +' F +' G).

def E_trigger (E F G : Type → Type) {S : Type} : E ~> stateT S (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def F_trigger (E F G : Type → Type) {S : Type} : F ~> stateT S (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def G_trigger (E F G : Type → Type) {S : Type} : G ~> stateT S (itree (E +' F +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def interp_local_stack_h {E F G : Type → Type} [FailureE -< E +' F +' G]
    (h : LocalE ~> stateT local_env (itree (E +' F +' G))) :
    (E +' F +' (LocalE +' StackE) +' G) ~> stateT (stack_frame × stack) (itree (E +' F +' G)) :=
  (case_ (E := E) (F := F +' (LocalE +' StackE) +' G) (E_trigger E F G)
         (case_ (E := F) (F := (LocalE +' StackE) +' G) (F_trigger E F G)
                (case_ (E := LocalE +' StackE) (F := G)
                       (case_ (E := LocalE) (F := StackE) (handle_local_stack h)
                              handle_stack)
                       (G_trigger E F G))))

def interp_local_stack {E F G : Type → Type} [FailureE -< E +' F +' G] {T : Type} :
    itree (E +' F +' (LocalE +' StackE) +' G) T →
      stateT (stack_frame × stack) (itree (E +' F +' G)) T :=
  interp_state (interp_local_stack_h handle_local_debug)

end StackMap

end Vellvm.Semantics.Handlers.Stack

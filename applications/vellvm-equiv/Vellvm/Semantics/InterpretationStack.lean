/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Utils
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.Interfaces.Memory
import Vellvm.Semantics.Implementations.Memory
import Vellvm.Semantics.Handlers

/-!
# The interpretation stack (Rocq: `Vellvm.Semantics.InterpretationStack`)

Interpretation of the trees produced by the denotation of VIR programs. The executable
interpreter runs in two passes rather than one per event family:
- `interp_intrinsics` first: the semantic functions of pure intrinsics may themselves emit
  `MemoryE`/`IntrinsicE` events, which the second pass consumes;
- a single fused `interp_state` pass over the product of the global, local/stack and memory
  states, dispatching every remaining event family to the per-family handlers of `Handlers/`.

Ported literally, in the source order.

Notes on the port:
* Rocq's `Section withParams` (`Context {Pa : Params}`, `Existing Instance
  MemoryModelPrimitivesV`) is a `section` with `variable [Pa : Params]` and `attribute
  [local instance] MemoryModelPrimitivesV`: `state` is then `MemoryModelStateV`'s (`State`), as
  in Rocq and the extraction.
* `FusedS` and `Res` are `abbrev`s (Rocq's transparent definitions of types), so that
  unification sees through them. Rocq's triple-free pairs are written as in Rocq:
  `FusedS := state × ((stack_frame × stack) × global_env)`.
* The destructuring `fun '(m, rest) => …` of `on_mem`, `on_ls`, `on_genv` is a `match` on the
  state; `'(m', r) <- f m ;; ret …` is `do let (m', r) ← f m; pure …` (the extraction: `bind (f m)
  (fun x -> let (m', r) = x in ret …)`).
* Handlers take their answer type implicitly: Rocq's `fun T e => …` and
  `forall T, F T -> …` are `fun e => …` and `F ~> …`. `fused_trigger`'s `{F} `{F -< MCFGEbot}` is
  `{F : Type → Type} [F -< MCFGEbot]`.
* The handlers of `Handlers/` are called at the event family `MCFGEbot` (`(E := MCFGEbot)`); their
  `ReSum` instances are the injections into `MCFGEbot` that the extraction's dictionaries spell
  (`ExternalCallE` first, `FailureE` last): each family occurs once in `MCFGEbot`, so the
  injection is unique (checked against `ml/extracted/InterpretationStack.ml` during
  the port).
* `case_` is written with its event families named, as in `Handlers/`: given handlers whose
  answer type is implicit, Lean's unifier would otherwise solve the families by higher-order
  patterns. The nesting is Rocq's, which is `MCFGEtop`'s.
* `interp_mcfg'`'s untyped binders `g l m` have the types Rocq infers from `(m, (l, g)) : FusedS`.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.InterpretationStack

open ITree
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers

/-! ## Rocq: `Section withParams` -/

section withParams

variable [Pa : Params]

attribute [local instance] MemoryModelPrimitivesV

/-- Product of the three threaded states. -/
abbrev FusedS : Type := state × ((stack_frame × stack) × global_env)

abbrev Res (X : Type) : Type := FusedS × X

/-- Lift a handler acting on one component of `FusedS`. -/
def on_mem {T : Type} (f : stateT state (itree MCFGEbot) T) : stateT FusedS (itree MCFGEbot) T :=
  fun s =>
    match s with
    | (m, rest) => do
      let (m', r) ← f m
      pure ((m', rest), r)

def on_ls {T : Type} (f : stateT (stack_frame × stack) (itree MCFGEbot) T) :
    stateT FusedS (itree MCFGEbot) T :=
  fun s =>
    match s with
    | (m, (ls, g)) => do
      let (ls', r) ← f ls
      pure ((m, (ls', g)), r)

def on_genv {T : Type} (f : stateT global_env (itree MCFGEbot) T) :
    stateT FusedS (itree MCFGEbot) T :=
  fun s =>
    match s with
    | (m, (ls, g)) => do
      let (g', r) ← f g
      pure ((m, (ls, g')), r)

/-- Events not interpreted here (external calls, aborts, debug) are re-emitted unchanged. -/
def fused_trigger {F : Type → Type} [F -< MCFGEbot] : F ~> stateT FusedS (itree MCFGEbot) :=
  fun e s => do
    let r ← trigger e
    pure (s, r)

def fused_intrinsic : IntrinsicE ~> stateT FusedS (itree MCFGEbot) :=
  fun e => on_mem (handle_intrinsic (E := MCFGEbot) memM_interp e)

def fused_global : GlobalE ~> stateT FusedS (itree MCFGEbot) :=
  fun e => on_genv (handle_global_debug (E := MCFGEbot) e)

def fused_local : LocalE ~> stateT FusedS (itree MCFGEbot) :=
  fun e => on_ls (handle_local_stack (E := MCFGEbot) handle_local_debug e)

def fused_stack : StackE ~> stateT FusedS (itree MCFGEbot) :=
  fun e => on_ls (handle_stack (E := MCFGEbot) e)

def fused_memory : MemoryE ~> stateT FusedS (itree MCFGEbot) :=
  fun e => on_mem (handle_memory (E := MCFGEbot) memM_interp e)

def fused_draw : DrawE ~> stateT FusedS (itree MCFGEbot) :=
  fun e s => do
    let r ← handle_draw (E := MCFGEbot) e
    pure (s, r)

def interp_vellvm_h : MCFGEtop ~> stateT FusedS (itree MCFGEbot) :=
  case_ (E := ExternalCallE)
        (F := IntrinsicE +' GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +' LLVMExcE
                +' UBE +' DebugE +' FailureE)
        (fused_trigger (F := ExternalCallE))
  (case_ (E := IntrinsicE)
         (F := GlobalE +' (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +' LLVMExcE +' UBE
                 +' DebugE +' FailureE)
         fused_intrinsic
  (case_ (E := GlobalE)
         (F := (LocalE +' StackE) +' MemoryE +' DrawE +' OOME +' LLVMExcE +' UBE +' DebugE
                 +' FailureE)
         fused_global
  (case_ (E := LocalE +' StackE)
         (F := MemoryE +' DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE)
         (case_ (E := LocalE) (F := StackE) fused_local fused_stack)
  (case_ (E := MemoryE) (F := DrawE +' OOME +' LLVMExcE +' UBE +' DebugE +' FailureE)
         fused_memory
  (case_ (E := DrawE) (F := OOME +' LLVMExcE +' UBE +' DebugE +' FailureE)
         fused_draw
  (case_ (E := OOME) (F := LLVMExcE +' UBE +' DebugE +' FailureE)
         (fused_trigger (F := OOME))
  (case_ (E := LLVMExcE) (F := UBE +' DebugE +' FailureE)
         (fused_trigger (F := LLVMExcE))
  (case_ (E := UBE) (F := DebugE +' FailureE)
         (fused_trigger (F := UBE))
  (case_ (E := DebugE) (F := FailureE)
         (fused_trigger (F := DebugE))
         (fused_trigger (F := FailureE)))))))))))

def interp_mcfg' {R : Type} (t : MCFGtop R) (g : global_env) (l : stack_frame × stack)
    (m : state) : MCFGbot (Res R) :=
  interp_state interp_vellvm_h (interp_intrinsics t) (m, (l, g))

def interp_mcfg {R : Type} (t : MCFGtop R) (s : FusedS) : MCFGbot (Res R) :=
  interp_state interp_vellvm_h (interp_intrinsics t) s

end withParams

end Vellvm.Semantics.InterpretationStack

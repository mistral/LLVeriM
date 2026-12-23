/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Vellvm.Utils.IntMaps
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.Interfaces.Memory
import Vellvm.Semantics.Implementations.Memory

/-!
# Memory handler (Rocq: `Vellvm.Semantics.Handlers.Memory`)

Interpretation of `MemoryE` events into a state monad over the memory model: `memM_interp` runs a
computation of the memory monad `memM` (`Interfaces/Memory.lean`) from a state, answering its
choices (the next free address, aligned; a fresh provenance), and the handlers of the memory and
intrinsic events run `handle_memoryM` and `handle_intrinsicM` (`Implementations/Memory.lean`)
through it. Ported literally, in the source order.

Notes on the port:
* Rocq's `Existing Instance MemoryModelPrimitivesV` (in both sections) is
  `attribute [local instance] MemoryModelPrimitivesV`: `memM`, `state` are then those of
  `MemoryModelStateV`, as in Rocq.
* Rocq's `Section withParams` (`Context {E} `{FailureE -< E} `{UBE -< E} `{OOME -< E}`): each
  definition takes the section variables it uses, as in Rocq (`About`) and the extraction:
  `handle_memory` and `handle_intrinsic` bind their own `{E}` and take no instance,
  `fresh_provenance` takes `E` only, `memM_interp` takes the three instances, in this order.
* `memM_interp` is structural on the `memS` tree, as Rocq's `Fixpoint`; the answer type is
  implicit (`memM ~> stateT state (itree E)`). The choices: `Cnext_key _ align` is answered by
  `next_key_with_alignment` of the memory, `Cfresh_prov` by `fresh_provenance`, `Cexposed_prov` by
  `None`.
* `pad_amount` and `pad_to` are this file's (Rocq's definitions here shadow `Sizeof`'s of the same
  names); `%N` arithmetic is `N`'s (`-` truncates, `mod 0` is the identity).
* Rocq's `Section PARAMS` (`Variable (E F G : Type -> Type)`, `Context `{FailureE -< G} …`):
  `E_trigger` and `G_trigger` take `E G` explicitly, `interp_memory_h` and `interp_memory`
  implicitly (`About`; `F` is not used); `case_` is written with its event families named, as in
  `Handlers/Global.lean`.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Handlers.Memory

open ITree
open Vellvm.Utils.IntMaps
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Implementations.Memory

/-! ## Rocq: `Section withParams` -/

section withParams

variable [Pa : Params]

attribute [local instance] MemoryModelPrimitivesV

def handle_memory {E : Type → Type} (h : memM ~> stateT state (itree E)) :
    MemoryE ~> stateT state (itree E) :=
  fun e => h (handle_memoryM e)

def fresh_provenance {E : Type → Type} : stateT state (itree E) provenance :=
  fun σ => let p' := next_provenance σ.state_provenance
           pure ({ state_memory_stack := σ.state_memory_stack,
                   state_provenance := p' : State }, p')

def pad_amount (align : N) (offset : N) : N :=
  ((align - (offset % align)) % align)

def pad_to (align : N) (sz : N) : N :=
  (sz + pad_amount align sz)

def next_key_with_alignment {A : Type} (m : IntMap A) (align : N) : Z :=
  match IM_greatest_key m with
  | some k => Z.of_N (pad_to align (1 + Z.to_N k))
  -- Never allocate at address 0: that is null's address, and no allocated object (function,
  -- global, alloca, heap block) may compare equal to null.
  | none => Z.of_N (pad_to align 1)

def memM_interp {E : Type → Type} [FailureE -< E] [UBE -< E] [OOME -< E] :
    memM ~> stateT state (itree E) :=
  fun m σ => match m with
    | Mret x => pure (σ, x)
    | Moom s => raiseOOM s
    | Mub s => raiseUB s
    | Merr s => raise s
    | Mget   k => memM_interp (k σ) σ
    | Mput σ' k => memM_interp (k ()) σ'
    | Mchoose (Cnext_key _ align) k =>
        memM_interp
          (k (next_key_with_alignment σ.state_memory_stack.Memory_stack_memory align))
          σ
    | Mchoose Cfresh_prov k => do
        let (σ', p) ← fresh_provenance σ
        memM_interp (k p) σ'
    -- TODO deal with provenance
    | Mchoose Cexposed_prov k => memM_interp (k none) σ

-- TODO: Same signature for the model, but branching based on ctrees instead.
--   Fixpoint memM_model
--   : memM ~> stateT state (itree E).
--   fun T m σ => match m with
--             | Mret x => ret (σ, x)
--             | Moom s => raiseOOM s
--             | Mub s => raiseUB s
--             | Merr s => raise s
--             | Mget   k => memM_interp (k σ) σ
--             | Mput σ' k => memM_interp k σ'
--             | Mnext_key k =>
--             | Mfresh_prov k =>
--             end
-- .

def handle_intrinsic {E : Type → Type} (h : memM ~> stateT state (itree E)) :
    IntrinsicE ~> stateT state (itree E) :=
  fun e => h (handle_intrinsicM e)

end withParams

/-! ## Rocq: `Section PARAMS` -/

section PARAMS

variable [Pa : Params]

attribute [local instance] MemoryModelPrimitivesV

-- Notation Effin := (E +' IntrinsicE +' MemoryE +' G).
-- Notation Effout := (E +' G).

def E_trigger (E G : Type → Type) {M : Type} : E ~> stateT M (itree (E +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def G_trigger (E G : Type → Type) {M : Type} : G ~> stateT M (itree (E +' G)) :=
  fun e m => do let r ← trigger e; pure (m, r)

def interp_memory_h {E G : Type → Type} [FailureE -< G] [UBE -< G] [OOME -< G] :
    (E +' IntrinsicE +' MemoryE +' G) ~> stateT state (itree (E +' G)) :=
  case_ (E := E) (F := IntrinsicE +' MemoryE +' G) (E_trigger E G)
    (case_ (E := IntrinsicE) (F := MemoryE +' G) (handle_intrinsic memM_interp)
      (case_ (E := MemoryE) (F := G) (handle_memory memM_interp) (G_trigger E G)))

def interp_memory {E G : Type → Type} [FailureE -< G] [UBE -< G] [OOME -< G] {T : Type} :
    itree (E +' IntrinsicE +' MemoryE +' G) T → stateT state (itree (E +' G)) T :=
  interp_state interp_memory_h

end PARAMS

end Vellvm.Semantics.Handlers.Memory

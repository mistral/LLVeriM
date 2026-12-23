/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Semantics.EOU
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.MemoryBytes

/-!
# The interface of the memory model (Rocq: `Vellvm.Semantics.Interfaces.Memory`)

The monad of the memory model, `memS`: a free monad over the state of the memory (`Mget`,
`Mput`), its failures (`Moom`, `Mub`, `Merr`) and the choices the model leaves to its interpreter
(`Mchoose`: the address of a new block, a fresh provenance, an exposed provenance), with its
`Monad` instance and its primitive operations; the classes `MemoryModelState` (the types of the
memory's state, their accessors and initial values) and `MemoryModelPrimitives` (the reads,
writes, allocations and frames of a memory model), and `memM`, the monad of a memory model.
Ported literally, in the source order.

Notes on the port:
* `memC` is a `Variant`, `memS` an `Inductive` whose parameters `S A P` are implicit in the
  constructors (Rocq: `Arguments Mret {S A P} [X]`, …); the constructors are exported, as Rocq's
  are global names. `memCType` is the type of the answer to a choice; Rocq's `{P}` is implicit.
* `memS_bind` is structural on the tree, as Rocq's `Fixpoint`; the continuation of `Mput` is
  thunked as in Rocq. `memS_mon` is a Lean `Monad` (ExtLib's `ret`/`bind` are `pure`/`bind`);
  Lean derives `map`, `seq` from `bind` as ExtLib's `Functor_Monad` does.
* `lift : EOU ~> memS S A P` takes the answer type implicitly, as handlers do here.
* The classes are Lean classes over `Pa : Params` (Rocq: `{Pa : Params}`); their type fields
  are `Type`s, so the classes live in `Type 1`. `Pa` is an `outParam`: Rocq's resolution of
  `@memory_stack ?Pa ?MMS` assigns `?Pa` from the instance it finds (e.g. `MemoryModelStateV`,
  which takes `{Pa}`), which Lean's does only for an `outParam`. Rocq's
  `mm_state :: @MemoryModelState Pa` is a field whose projection is an instance: here
  `attribute [instance] MemoryModelPrimitives.mm_state`.
  Within the class the later fields see `mm_state` as the `MemoryModelState` of `memM`, as in
  Rocq. The fields are exported to this namespace, as Rocq's are names of the module.
* `memM` (Rocq's `Section MemM`, `Context {Pa : Params} {MMS : @MemoryModelState Pa}`) is an
  `abbrev`, so that `memS_mon` is found for it, as Rocq's unfolding finds it.
* Rocq's `Require Import` of `Numeric`, `Utils`, `Syntax`, ITree, `VellvmIntegers`, `Operations`
  and the `Stdlib` modules provide nothing this file uses beyond `EOU`, `Params` (`ptr`,
  `provenance`) and `MemoryBytes` (`memory_byte`, through `Operations`): they are not imported.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Interfaces.Memory

open ITree
open Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.Interfaces.Provenance Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.MemoryBytes

/-- Memory choices -/
inductive memC : Type where
  | Cnext_key (size : N) (align : N) : memC
  | Cfresh_prov : memC
  | Cexposed_prov : memC

export memC (Cnext_key Cfresh_prov Cexposed_prov)

def memCType {P : Type} : memC → Type :=
  fun mc =>
  match mc with
  | Cnext_key size align => Z
  | Cfresh_prov => P
  | Cexposed_prov => (Option P)

inductive memS (S A P : Type) (X : Type) : Type where
  | Mret (x : X) : memS S A P X
  | Moom (s : string) : memS S A P X
  | Mub (s : string) : memS S A P X
  | Merr (s : string) : memS S A P X
  | Mget (k : S → memS S A P X) : memS S A P X
  /-- `k` is thunked (`Unit → memS X`, not a bare `memS X`) so that `memS_bind`'s `Mput` arm can
  defer its recursive call inside a closure like every other constructor, instead of forcing it
  eagerly as a strict data-constructor argument — see `memS_bind` below. -/
  | Mput (σ : S) (k : Unit → memS S A P X) : memS S A P X
  | Mchoose (c : memC) (k : (@memCType P c) → memS S A P X) : memS S A P X
  -- | Massert (c : S -> A -> P -> Prop) : memS unit ?????

export memS (Mret Moom Mub Merr Mget Mput Mchoose)

def Mnext_key {S A P : Type} {X : Type} (size : N) (align : N) (k : Z → memS S A P X) :
    memS S A P X :=
  Mchoose (Cnext_key size align) k

def Mfresh_prov {S A P : Type} {X : Type} (k : P → memS S A P X) : memS S A P X :=
  Mchoose Cfresh_prov k

def Mexposed_prov {S A P : Type} {X : Type} (k : (Option P) → memS S A P X) : memS S A P X :=
  Mchoose Cexposed_prov k

def memS_bind {S A P X Y : Type} (c : memS S A P X) (k : X → memS S A P Y) : memS S A P Y :=
  match c with
  | Mret x => k x
  | Moom s => Moom s
  | Mub s => Mub s
  | Merr s => Merr s
  | Mget g => Mget (fun σ => memS_bind (g σ) k)
  -- Closure-wrapped like every other case: constructing this `Mput` must not force
  -- `memS_bind (g tt) k` eagerly. A long chain of writes (e.g. `write_bytes` over a large
  -- buffer, bound via `loop_monad`) otherwise cascades into one native stack frame per
  -- element — see perf/global-init.ll.
  | Mput σ g => Mput σ (fun _ => memS_bind (g ()) k)
  | Mchoose c g => Mchoose c (fun a => memS_bind (g a) k)

instance memS_mon {S A P : Type} : Monad (memS S A P) where
  pure x := Mret x
  bind c k := memS_bind c k

-- Definition memS S A P := stateT S (memB S A P).
def lift {S A P : Type} : EOU ~> memS S A P :=
  fun c => match c with
    | raise_ret x => pure x
    | raise_oom s => Moom s
    | raise_ub s => Mub s
    | raise_error s => Merr s

def mub {S A P X : Type} (s : string) : memS S A P X := Mub s
def merr {S A P X : Type} (s : string) : memS S A P X := Merr s
def moom {S A P X : Type} (s : string) : memS S A P X := Moom s
def put {S A P : Type} (σ : S) : memS S A P Unit := Mput σ (fun _ => pure ())
def get {S A P : Type} : memS S A P S := Mget (fun σ => pure σ)
def next_key {S A P : Type} (size align : N) : memS S A P Z :=
  Mnext_key size align (fun a => pure a)
def fresh_prov {S A P : Type} : Unit → memS S A P P := fun _ => Mfresh_prov (fun p => pure p)
def exposed_prov {S A P : Type} : Unit → memS S A P (Option P) :=
  fun _ => Mexposed_prov (fun p => pure p)

/-! ## Internal state of memory

TODO: MemoryModelPrimitives feels fairly reasonable, but what is exposed in MemoryModelState
feels quite random. -/

class MemoryModelState (Pa : outParam Params) : Type 1 where
  state        : Type
  memory_stack : Type
  /-- Type for frames and frame stacks -/
  frame        : Type
  framestack   : Type
  /-- Heaps -/
  heap         : Type

  -- Accessors
  state_get_memory        : state → memory_stack
  state_get_provenance    : state → provenance
  memory_stack_framestack : memory_stack → framestack
  memory_stack_heap       : memory_stack → heap

  -- Update
  state_put_memory        : state → memory_stack → state

  -- Initial state
  initial_state           : state
  initial_frame           : frame
  initial_heap            : heap

export MemoryModelState (state memory_stack frame framestack heap state_get_memory
  state_get_provenance memory_stack_framestack memory_stack_heap state_put_memory initial_state
  initial_frame initial_heap)

/-! ## Rocq: `Section MemM` -/

section MemM

variable [Pa : Params] [MMS : MemoryModelState Pa]

abbrev memM : Type → Type := memS state ptr provenance

-- Definition get_state  : memM state := fun s => ret (s,s).
-- Definition get_memory : memM memory_stack := fun s => ret (s, state_get_memory s).

end MemM

/-! ## Primitives on memory -/

class MemoryModelPrimitives (Pa : outParam Params) : Type 1 where
  mm_state : MemoryModelState Pa

  /-- Reads -/
  read_byte : ptr → memM memory_byte

  /-- Writes -/
  write_byte : ptr → memory_byte → memM Unit

  /-- Stack allocations. TODO: The list of bytes get huge in practice when allocating big chunk
  of memory. For performance reasons, it might be better to take a different representation here
  (`Fin n -> memory_byte` for `n` the length of the list?) -/
  allocate_bytes_with_pr : List memory_byte → N → provenance → memM ptr

  /-- Heap operations -/
  malloc_bytes_with_pr : List memory_byte → N → provenance → memM ptr

  /-- The free intrinsics is implementation specific to avoid exposing in the interface both the
  lookup from heap to blocs, and an iterator over them. TODO: rethink if we are happy with it. -/
  free : ptr → memM Unit

  /-- Frame stacks -/
  mempush : memM Unit
  mempop  : memM Unit

attribute [instance_reducible] MemoryModelPrimitives.mm_state
attribute [instance] MemoryModelPrimitives.mm_state

export MemoryModelPrimitives (mm_state read_byte write_byte allocate_bytes_with_pr
  malloc_bytes_with_pr free mempush mempop)

end Vellvm.Semantics.Interfaces.Memory

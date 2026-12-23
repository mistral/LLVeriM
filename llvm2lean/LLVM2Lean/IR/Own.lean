import LLVM2Lean.IR.Own.Lift
import LLVM2Lean.IR.Own.Frame
import LLVM2Lean.IR.Own.Call
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.Arr
import LLVM2Lean.IR.Own.Bytes
import LLVM2Lean.IR.Own.StoredBytes
import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.CallFlat
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.Force
import LLVM2Lean.IR.Own.StoreSteps
import LLVM2Lean.IR.Own.Store
import LLVM2Lean.IR.Own.Pop
import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Arr32
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.IR.Own.LoopInv
import LLVM2Lean.IR.Own.Guarded
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.IR.Own.Intrinsic
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.TopFrame
import LLVM2Lean.IR.Own.IntOps
import LLVM2Lean.IR.Own.Arr64
import LLVM2Lean.IR.Own.Consts
import LLVM2Lean.IR.Own.Writers
import LLVM2Lean.IR.Own.GepSigned
import LLVM2Lean.IR.Own.WriterPair
import LLVM2Lean.IR.Own.Noalias
import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.WriterCall
import LLVM2Lean.IR.Own.Writers64
import LLVM2Lean.IR.Own.BlockTop
import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.IR.Own.PtrToInt
import LLVM2Lean.IR.Own.PtrLoad
import LLVM2Lean.IR.Own.ListSeg
import LLVM2Lean.IR.Own.Struct
import LLVM2Lean.IR.Own.Builtin
import LLVM2Lean.IR.Own.BuiltinStr
import LLVM2Lean.IR.Own.BuiltinMem
import LLVM2Lean.IR.Own.MemIntrinsic
import LLVM2Lean.IR.Own.BuiltinCmp
import LLVM2Lean.IR.Own.BuiltinErrno
import LLVM2Lean.IR.Own.BuiltinConv
import LLVM2Lean.IR.Own.BuiltinCtype
import LLVM2Lean.IR.Own.BodySpecs
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.Rec
import LLVM2Lean.IR.Own.BodySlots
import LLVM2Lean.IR.Own.OutCall
import LLVM2Lean.IR.Own.Atomic
import LLVM2Lean.IR.Own.WithOs
import LLVM2Lean.IR.Own.Sys
import LLVM2Lean.IR.Own.Sys.Free
import LLVM2Lean.IR.Own.Sys.Close
import LLVM2Lean.IR.Own.Sys.Write
import LLVM2Lean.IR.Own.Sys.Misc
import LLVM2Lean.IR.Own.Sys.Read
import LLVM2Lean.IR.Own.Sys.Seek
import LLVM2Lean.IR.Own.SysRaw
import LLVM2Lean.IR.Own.SysRaw.Write
import LLVM2Lean.IR.Own.SysRaw.Copy

/-!
# The ownership logic for LLVM

LLVM's contracts as local triples through the lens `stL`.

* **From whole-state proofs**: the lift of a whole-state triple through a memory relation
  (`Own.Lift`), the frame pop at a return (`Own.Frame`), a whole-state call contract that keeps
  the blocks and contents as a local triple, a callee's call-site specification included
  (`Own.Call`).
* **The walk**: `llvm_lvcgen`, the Core's `lvcgen` on LLVM's programs, which proves local triples
  with no whole-state proof underneath (`Own.VCGen`), the steps that read the state and keep it
  (`Own.Arr`), and the floating-point steps at `double`: comparisons, `select`, conversions to
  integers, conversions from integers without flags on a defined operand, literals, unflagged
  `fneg` (the sign flipped), an arithmetic step whose result is not a NaN, and the arithmetic,
  `fma`/`fmuladd` and unflagged format conversions that may return several values, every value
  kept (`Own.Float`); the integer min/max and `abs` intrinsics (`Own.IntOps`).
* **The body view**: `llvm_bwalk`, the Core's body walk on LLVM's blocks, which proves a block over
  the whole state at a fixed frame with the owned memory one hypothesis `Body stL R As Φ s`, walking
  the block monad as it is written, a block stated from its cut entry opened first (`llvm_bentry`
  alone) (`Own.BodyWalk`); the body forms of the memory steps' local
  specifications (`Own.BodySpecs`); `alloca` slots, the frame pop that frees them, the stores
  through an `initializes` out-parameter (`Own.BodyAlloca`); a call through the callee's contract,
  the caller's facts kept by the contract's `St.KeptR` (`Own.BodyCalls`); slots inside a
  call off the fast path, their accesses passing by the own-`alloca` exemption, and what a function
  that allocated leaves its caller (`Own.BodySlots`); the call of a function with an `initializes` out-parameter from its body
  (`Own.OutCall`). Contracts proved this way are the same `LTriple`s as `llvm_lvcgen`'s, so the
  choice is per body.
* **Atomics**: the effect checks of atomic accesses and fences (`nosync`, the policy, an atomic
  write's `initializes` rule) and the read-modify-write over owned memory (`Own.Atomic`).
* **Reads**: owned byte arrays, and cells owned whatever they hold, and a load inside them
  (`Own.Bytes`); stored bytes owned and read as integer values, from a whole-state array
  (`Own.StoredBytes`); the effect check of a plain `load` or `store` through the access policy, for
  a read and a write alike, the fast path a special case, and where the verdict changes the fact on
  the state (an `initializes` mark, a noted write) (`Own.Policy`), and a load's check at the
  policy's verdict (`Own.LoadCheck`).
* **Pointers read from memory**: a `load ptr` from owned bytes, the pointer decoded with the roots
  it was stored with, the comparison with `null` decided by the pointer, and the verdict on a read
  through a loaded pointer (`Own.PtrLoad`); owned cells across blocks, an owned list segment, and
  the list as loads see it owned (`Own.ListSeg`).
* **Structs**: the fields of owned cells read as values over a snapshot of the global part, a store
  into a field, the cells as the memory holds them and back, and a write set narrowed to the
  written fields (`Own.Struct`).
* **Calls**: the return of a call that kept its caller's state (`Own.Ret`); a defined function's
  call as its entry's and its body's local triples (`Own.CallLocal`), and a call contract from a
  body proved over owned memory (`Own.CallOfBody`), for a function whose entry roots nothing, its
  arguments needing no root, from the state inside the call (`Own.CallUnrooted`); a call inside a
  body, which costs the callee's contract as one specification: the call instruction's run out of
  the block monad (`Own.CallFlat`), the call's other steps for the walk and the contract kept at
  the call site (`Own.CallBody`), a call to a memory-free intrinsic (`Own.Intrinsic`); the bug
  theorems from native contracts (`Own.Force`).
* **Writes**: a plain `store`'s steps for the walk (`Own.StoreSteps`); the owned specifications of
  the memory writes: the typed store and its policed effect check, a store inside an owned array
  (an `i32` array's bytes with one element replaced), the landing pad's header write (`Own.Store`),
  the pop of a frame that owns blocks, the records of the blocks a memory holds, and an owned
  `alloca` (`Own.Pop`), the innermost frame's block records owned from a well-formed memory, for
  a body that pops a frame whatever blocks it owns (`Own.TopFrame`); a writer's call under its
  activation, what it leaves its caller (its stack and blocks' records), a change of its top
  activation alone (a marked or noted write), and the call rule that frames the caller's facts on
  the state, the policy state included (`Own.PolicyCall`); the load
  and the store of an owned `i32` array, keyed on a byte offset, and a writer's invariant inside its
  call (`Own.Arr32`).
* **Guards with the array**: an owned array together with its access guards, read off a snapshot
  of the memory, and the one relation that keeps them (`Own.Guarded`); the activation part of a
  callee's contract computed from its declaration's attributes (`Own.AttrContract`); an array of
  `iN` integers owned as the bytes stored there, whatever they are, read as its values, its loads
  at any width and a guarded reader's invariant over it, and its stored bytes from a whole-state
  array (`Own.StoredInts`); an array of 64-bit elements read at `double` (`Own.Arr64`);
  `getelementptr` by a signed index (`Spec.gep_sval64`, which the walk selects per declaration) and
  an owned array below a pointer, read at a negative offset (`Own.GepSigned`).
* **Constants and return attributes**: `undef` and `poison` at an integer type, poison as the
  semantics reads them, and a returned integer under a `range`, with the test of the range's
  wrapping interval (`Own.Consts`).
* **Back to whole-state statements**: a native contract read as a whole-state triple, with
  `Mem.Wf` at entry and the caller's state at the `ret`, a writer's contract read with what it wrote
  (`Mem.WritesOnly`), the `ret`'s frame pop inside a call that writes only `W` (the exit of a
  reader that exposed a block, `St.WritesOnlyR`, `ltripleL_popFrame_wr`), and the tactic
  `llvm_from_native` that derives an original statement from its native contract (`Own.Bridge`);
  a writer's original statement from its contract over a guarded `i32` array, and an owned array
  back to `IntArr` and `IntArrW` (`Own.StoredInts`); a writer's array by its values, its loads
  and stores, and a writer's original statement from it over a non-empty `IntArrW` with `Mem.Wf`
  at any width, or over the array owned beside a precise second resource given back
  (`Own.Writers`; the empty array has its own contract per writer), and their 64-bit forms,
  `double` included (`Own.Writers64`); a writer of two arrays: the destination's slots whatever
  they hold, a noted write through a `writeonly` parameter, the two arrays owned together and the
  reading of its contract with the source given back (`Own.WriterPair`).
* **Exact `noalias`**: the verdict of an access through the callee's own `noalias` shadows, a
  two-array writer's invariant under the exact check and its rooted entry, and the refutation
  form when the policy refuses an access, its check UB (`Own.Noalias`).
* **The exit of a function with `initializes` parameters**: the store through an out-parameter
  marking its range through the policy, the destination owned whatever it holds, the exit that
  writes nothing wherever finalisation is the identity (the marks covering the range), a read of
  marked bytes back and the value the store left there, and a writer's original statement over an
  `i32` out-parameter from its native contract, at a call or at any start memory
  (`Own.Initializes`).
* **Block lemmas from native contracts**: a block's whole-state triple from one of its run, the exit
  of a block entered from any state (its frame owning no block, or an `alloca`'s block and older
  ones), the `initializes` and noted-write facts of such a block, two out-parameters marked in one
  block, and the whole-state reading of a block updating elements of an `i32` array in place, at
  any start memory (`Own.BlockExit`); a block that pops its frame, entered from any non-empty frame
  stack (`Own.BlockTop`).
* **Callers of writers and readers**: the state inside a caller's own call kept across a callee
  that leaves `KeptG` or `St.KeptR`, and two arrays of one block, the second owned by its cells
  alone and lent to a reader at half permission with half the record (`Own.WriterCall`).
* **Global operands and the checks at a call site**: a global's address from the table at a fact
  on the state, a constant `getelementptr`, a pointer result's checks, and a ranged integer
  result's check with its condition given (`Own.Globals`).
* **Calls of built-in library functions**: the call of a built-in as its steps (the checks, the
  semantics under the built-in's own limits, the result's checks) composed from their local
  triples, the checks decided on the literal module, the begin of a direct call to a declaration,
  and the built-in's own activation letting an access pass (`Own.Builtin`); a C string read over
  its owned bytes, a call-site `dereferenceable(n)` check from a readable range, and `strlen`'s
  contract (`Own.BuiltinStr`); `memcpy` between owned areas and its contract (`Own.BuiltinMem`);
  `llvm.memcpy`, `llvm.memmove` and `llvm.memset` over owned memory (`Own.MemIntrinsic`).
* **`ptrtoint`**: the conversion over owned memory, its exposure (the block escaped, the pointer
  held by the environment) kept by every owned resource, and the facts on the state that every
  exposure keeps (`Own.PtrToInt`).
* **Recursion and partial correctness**: a function that calls itself, or functions that call
  each other, proved once by a call-level rule over a family of contracts indexed by a logical
  call: total by a well-founded measure (the decrease a conjunct of the assumed call's
  precondition, or a ghost index tied to the state), partial by fixpoint induction with the body
  at an approximant of the meaning of calls below `Module.call`, where a callee outside the
  family keeps its own contract (`ltripleL_call_le`, `callSpec_le`); their forms for call-site
  shaped contracts (`CallSpec`, what `ltripleL_call_keep` takes) (`Own.Rec`); the activation at
  any meaning of calls (`ltripleL_init_of_body`, `Own.CallOfBody`).
* **Port helpers**: concrete states for `Applies` tests, a memory of global blocks built and
  checked by evaluation (`Own.Concrete`); an array reader's loop invariant, its state facts and
  owned load (`Own.LoopInv`).
* **Beside the OS state**: a call's contract about the memory or the heap, read in the product
  with the OS state, which every call of a module without system calls keeps
  (`Module.noOsCalls`; `Module.call_withOs`, `Module.call_withOsH`; `Own.WithOs`).
-/

import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef

/-!
# The effect check under default `-O1` attributes: states, programs and executable checks

States with a rooted activation built as entering a function builds it (`pushAct`, then
`bindRoots`), with the attributes Clang infers at default `-O1` for the B2 functions
(`bench/b2/ll/*.O1.ll`), and executable checks of `checkEffect` on them:

* `sum`: `ptr nofree noundef readonly captures(none)` under `memory(argmem: read)`;
* `add_all`: `ptr nofree noundef captures(none)` under `memory(argmem: readwrite)`;
* `copy`: `writeonly` `dst` and `readonly` `src` under `memory(argmem: readwrite)`;
* `initializes`: the bytes the callee did not write become poison at its return;
* `list_len`: `memory(read, inaccessiblemem: none)`, its loads through pointers based on no
  parameter;
* a `readnone` parameter.

Then `effMod` (`get`, `set`, `put`: loads and stores through a rooted parameter) and the
activations entering its functions builds. The proofs over these states and programs are in
`LLVM2Lean/Tests/IR/Logic/{Effect,O1Effects}.lean` and `LLVM2Lean/Tests/IR/Own/Body/Effect.lean`. The names keep the
namespace of `LLVM2Lean/Tests/IR/Logic/Effect.lean`, where they were first defined.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace LLVM2Lean.Tests.IR.Logic.Effect
/-- The checks run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## Executable checks -/

/-- A caller's stack array of 16 bytes made before the callee's activation. -/
def arrMeta (addr : BitVec 64) : BlockMeta :=
  { size := 16, align := 8, addr, kind := .stack, live := .alive }

/-- A constant global of 16 bytes. -/
def constMeta : BlockMeta :=
  { size := 16, align := 8, addr := 0x3000, kind := .const, live := .alive }

/-- Memory with the null block, the caller's arrays (blocks 1 and 2) and a constant (block 3). -/
def m0 : Mem :=
  (((Mem.empty.newBlock (arrMeta 0x1000)).2.newBlock (arrMeta 0x2000)).2.newBlock constMeta).2

/-- The caller's pointer to block `b`, without roots. -/
def ptrTo (b : BlockId) (off : BitVec 64 := 0) : Ptr := ⟨b, off, []⟩

/-- `memory(argmem: read)`. -/
def argRead : MemEffects :=
  { argmem := .read, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- `memory(argmem: readwrite)`. -/
def argRW : MemEffects :=
  { argmem := .readwrite, inaccessiblemem := .none, errnomem := .none, other := .none }

/-- `memory(read, inaccessiblemem: none)` (`list_len`). -/
def readOnlyMem : MemEffects :=
  { argmem := .read, inaccessiblemem := .none, errnomem := .read, other := .read }

/-- The function attributes of B2 at default `-O1`, with memory effects `e`. -/
def o1Attrs (e : MemEffects) : FnAttrs :=
  { mem := e, nofree := true, nosync := true, nounwind := true, norecurse := true }

/-- `ptr nofree noundef readonly captures(none)`. -/
def roParam : ParamAttrs := { noundef := true, readonly := true, nofree := true, captures := .none }
/-- `ptr nofree noundef captures(none)`. -/
def rwParam : ParamAttrs := { noundef := true, nofree := true, captures := .none }
/-- `ptr noalias nofree noundef writeonly captures(none)` (`noalias` has no shadow without
`SemCfg.noaliasExact`). -/
def woParam : ParamAttrs :=
  { noundef := true, noalias := true, writeonly := true, nofree := true, captures := .none }
/-- `ptr noalias nofree noundef readonly captures(none)`. -/
def roNaParam : ParamAttrs := { roParam with noalias := true }
/-- `ptr nofree noundef readonly captures(address_is_null)` (`list_len`). -/
def roAddrParam : ParamAttrs :=
  { noundef := true, readonly := true, nofree := true, captures := ⟨.isNull, .none⟩ }
/-- `ptr readnone`. -/
def rnParam : ParamAttrs := { readnone := true }

/-- The final state and result of a run at the zero oracle, if it terminates. -/
def runM {α : Type} (x : M α) (s : St) : Option (Except Outcome α × St) :=
  match x.run Orc.zero s with
  | .ret _ r => some r
  | .div _ => none

/-- The state right after entering a function with attributes `fa` and parameters `ps` on the
arguments `args`, from `s`: the activation (`pushAct`), then the roots (`bindRoots`), as `enterFn`
runs them; and the arguments as the callee sees them. At the relaxed configuration
(`SemCfg.relaxed`): a `noalias` parameter (`copy`'s) gets no exact ledger, so the activations here
are the effect check's alone. -/
def enter (fa : FnAttrs) (ps : List ParamAttrs) (args : List Val) (s : St) :
    Option (St × List Val) :=
  match runM (do pushAct fa; bindRoots SemCfg.relaxed fa.mem ps args) s with
  | some (.ok vs, s') => some (s', vs)
  | _ => none

/-- The caller's state: memory `m0`, no activation. -/
def s0 : St := { mem := m0 }

/-- The state after entering, `s0` if entering failed (it does not). -/
def stOf (e : Option (St × List Val)) : St := (e.map (·.1)).getD s0

/-- The result of `checkEffect` through `q` (`n` bytes, a write when `w`) at state `s`: the masked
offsets, or the outcome; and the activations after. -/
def check (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    Option (Except Outcome (List Nat) × List Act) :=
  (runM (checkEffect (.val q) n w) s).map fun (r, s') => (r, s'.acts)

def isUB {β : Type} : Option (Except Outcome (List Nat) × β) → Bool
  | some (.error (.ub _), _) => true
  | _ => false

def maskOf {β : Type} : Option (Except Outcome (List Nat) × β) → Option (List Nat)
  | some (.ok ur, _) => some ur
  | _ => none

/-- An access changes nothing and masks nothing. -/
def quiet (s : St) (q : Ptr) (n : Nat) (w : Bool) : Bool :=
  match check s q n w with
  | some (.ok [], acts) => acts == s.acts
  | _ => false

/-- The pointer the callee sees for parameter `i` of activation `id`, keeping `keep`, into the
caller's block `b`. -/
def argPtr (id i : Nat) (keep : Keep) (b : BlockId) (off : BitVec 64 := 0) : Ptr :=
  ⟨b, off, [.arg id i keep]⟩

/-! ### `sum`: a `readonly captures(none)` parameter under `memory(argmem: read)` -/

def sumEntry : Option (St × List Val) :=
  enter (o1Attrs argRead) [roParam, {}] [.ptr (.val (ptrTo 1)), .int 32 (.val 4)] s0
def sumS : St := stOf sumEntry
def sumA : Ptr := argPtr 1 0 .none 1

/-- The activation entering `sum` builds, its `mark`, id and the argument's block symbolic. -/
def sumAct (mark id b : Nat) : Act :=
  { (o1Attrs argRead).act mark with
    id := id
    params := [{ idx := 0, blk := b, readonly := true, nofree := true, addr := .none }] }

-- Entering builds it literally: id 1, mark 4 (blocks 0 to 3), one `readonly nofree` shadow.
#guard match sumEntry with
  | some (s, [.ptr (.val q), _]) =>
    q == sumA && s.tagged && s.nextAct == 2 && s.acts == [sumAct 4 1 1]
  | _ => false
-- A load through `%a` (and at an offset: `getelementptr` keeps the roots): nothing changes.
#guard quiet sumS sumA 4 false
#guard quiet sumS (sumA.add 8) 4 false
-- A store through `%a` is UB: `readonly`, and `argmem: read`.
#guard isUB (check sumS sumA 4 true)
-- A load of the array through the caller's pointer (based on no parameter) is UB:
-- `memory(argmem: read)` leaves the other kinds `none`.
#guard isUB (check sumS (ptrTo 1) 4 false)
-- A read of a constant is exempt; a write to it is not.
#guard quiet sumS (ptrTo 3) 4 false
#guard isUB (check sumS (ptrTo 3) 4 true)
-- The new predicates agree: the load passes (`StG.passes`), the store breaks a rule (`Act.breaks`).
#guard sumS.passes sumA.tags false && !sumS.passes sumA.tags true
#guard (sumAct 4 1 1).breaks sumA.tags 1 (arrMeta 0x1000) true
#guard !(sumAct 4 1 1).breaks sumA.tags 1 (arrMeta 0x1000) false
#guard (sumAct 4 1 1).passesArg 0 false && !(sumAct 4 1 1).passesArg 0 true
#guard (sumAct 4 1 1).breaks [] 1 (arrMeta 0x1000) false

/-- `sum`'s state with an `alloca` of its own (block 4, made after the activation began). -/
def sumAllocaS : St := sumS.setMem (sumS.mem.newBlock (arrMeta 0x4000)).2
-- Its own `alloca` is exempt (`Act.exempt`), for reads and writes, through any pointer.
#guard quiet sumAllocaS (ptrTo 4) 4 false
#guard quiet sumAllocaS (ptrTo 4) 4 true
#guard (sumAct 4 1 1).exempt Mem.since 4 (arrMeta 0x4000) true
#guard !(sumAct 4 1 1).exempt Mem.since 1 (arrMeta 0x1000) false
-- The verdict with the exemption (`StG.passesPtr`) agrees with the semantics; `StG.passes`, which
-- reads no block, does not let the `alloca` or the constant through.
#guard sumAllocaS.passesPtr (ptrTo 4) true && sumAllocaS.passesPtr (ptrTo 4) false
#guard !sumAllocaS.passes [] true && !sumAllocaS.passes [] false
#guard sumS.passesPtr (ptrTo 3) false && !sumS.passesPtr (ptrTo 3) true
#guard !sumS.passesPtr (ptrTo 1) false

/-! ### `add_all`: a `captures(none)` parameter under `memory(argmem: readwrite)` -/

def addEntry : Option (St × List Val) :=
  enter (o1Attrs argRW) [rwParam, {}, {}]
    [.ptr (.val (ptrTo 1)), .int 32 (.val 4), .int 32 (.val 1)] s0
def addS : St := stOf addEntry
def addA : Ptr := argPtr 1 0 .none 1

-- Loads and stores through `%a` change nothing.
#guard quiet addS addA 4 false && quiet addS (addA.add 12) 4 true
#guard addS.passes addA.tags false && addS.passes addA.tags true
-- Through the caller's pointer, both are UB.
#guard isUB (check addS (ptrTo 1) 4 false) && isUB (check addS (ptrTo 1) 4 true)

/-! ### `copy`: a `writeonly` parameter and a `readonly` one under `memory(argmem: readwrite)` -/

def copyEntry : Option (St × List Val) :=
  enter (o1Attrs argRW) [woParam, roNaParam, {}]
    [.ptr (.val (ptrTo 1)), .ptr (.val (ptrTo 2)), .int 32 (.val 4)] s0
def copyS : St := stOf copyEntry
def copyDst : Ptr := argPtr 1 0 .none 1
def copySrc : Ptr := argPtr 1 1 .none 2

#guard match copyEntry with
  | some (s, [.ptr (.val d), .ptr (.val q), _]) => d == copyDst && q == copySrc &&
      s.acts.map (·.tracksWrites) == [true]
  | _ => false
-- A read through `dst` before any write reads every byte as poison (`writeonly`): the mask.
#guard maskOf (check copyS copyDst 4 false) == some [0, 1, 2, 3]
-- A store through `dst` passes and is noted: the activation records `[0, 4)` of block 1.
#guard match check copyS copyDst 4 true with
  | some (.ok [], [a]) => a.written == [(1, [(0, 4)])]
  | _ => false
/-- `copy` after its first store. -/
def copyS1 : St :=
  match check copyS copyDst 4 true with
  | some (_, acts) => copyS.setActs acts
  | none => copyS
-- Then those bytes read normally, the others still masked.
#guard maskOf (check copyS1 copyDst 4 false) == some []
#guard maskOf (check copyS1 (copyDst.add 2) 4 false) == some [4, 5]
-- `StG.noteWriteAt` is that post-state.
#guard (copyS.noteWriteAt copyDst 4).acts == copyS1.acts
-- Through `src`: a load passes unchanged, a store is UB (`readonly`).
#guard quiet copyS copySrc 4 false && isUB (check copyS copySrc 4 true)
-- The predicates: the store through `dst` does not pass unchanged but is admitted.
#guard !copyS.passes copyDst.tags true && copyS.admitsWrite copyDst.tags
#guard match copyS.acts with
  | [a] => !a.passesArg 0 true && a.admitsArg 0 && a.passesArg 1 false && !a.admitsArg 1
  | _ => false
-- The mask is the bytes not yet written (`unreadBytes` under a `writeonly` shadow).
#guard match copyS1.acts with
  | [a] => unreadBytes Mem.since (copyDst.add 2) (arrMeta 0x1000) 2 4 [a] == [4, 5]
  | _ => false

/-! ### `initializes`: the bytes the callee did not write become poison at its return

At a normal return the bytes of an `initializes` range that no store through the parameter marked
get "an undef value" (`LangRef c46feed:1885-1886`; here poison, `ParamShadow.finalize`):
`finalizeMem`, the memory `Spec.finalizeInit` leaves. -/

/-- `ptr nofree noundef captures(none) initializes((0, 8))`. -/
def initParam : ParamAttrs :=
  { noundef := true, nofree := true, captures := .none, initializes := [(0, 8)] }

def initEntry : Option (St × List Val) :=
  enter (o1Attrs argRW) [initParam] [.ptr (.val (ptrTo 1))] s0

/-- Inside the callee, the caller's array holding a defined `i64` (stored before the call). -/
def initS : St :=
  let s := stOf initEntry
  match s.mem.store (.int 64) (.val (ptrTo 1)) (.int 64 (.val 7)) 8 with
  | .ok m => s.setMem m
  | .error _ => s

/-- After the callee's store of 4 bytes through its parameter: they are marked. -/
def initS1 : St :=
  match check initS (argPtr 1 0 .none 1) 4 true with
  | some (_, acts) => initS.setActs acts
  | none => initS

-- The shadow records the range; the store through the parameter passes.
#guard match initS.acts with | [a] => a.params.map (·.inits) == [[(0, 8)]] | _ => false
#guard !isUB (check initS (argPtr 1 0 .none 1) 4 true)
-- Nothing written through the parameter: the whole range becomes poison at the return.
#guard initS.mem.byteAt 1 0 != Byte.poison && (finalizeMem 0 initS).byteAt 1 0 == Byte.poison
-- After the store of `[0, 4)`: those bytes stay, `[4, 8)` becomes poison.
#guard (finalizeMem 0 initS1).byteAt 1 0 == initS1.mem.byteAt 1 0 &&
  (finalizeMem 0 initS1).byteAt 1 4 == Byte.poison && initS1.mem.byteAt 1 4 != Byte.poison
-- A parameter without a shadow (the integer, index 1) changes nothing.
#guard (finalizeMem 1 initS1).byteAt 1 4 == initS1.mem.byteAt 1 4

/-! ### `list_len`: loads based on no parameter under `memory(read, inaccessiblemem: none)` -/

def listEntry : Option (St × List Val) :=
  enter (o1Attrs readOnlyMem) [roAddrParam] [.ptr (.val (ptrTo 1))] s0
def listS : St := stOf listEntry

-- A node pointer loaded from memory carries no root: its load passes (`memory(read)`), a store
-- through it is UB.
#guard quiet listS (ptrTo 2 8) 8 false
#guard isUB (check listS (ptrTo 2 8) 8 true)
#guard listS.passes [] false && !listS.passes [] true
-- Through the parameter (`captures(address_is_null)` keeps `none`): loads pass.
#guard quiet listS (argPtr 1 0 .none 1) 8 false

/-! ### A `readnone` parameter -/

def rnEntry : Option (St × List Val) :=
  enter (o1Attrs argRW) [rnParam] [.ptr (.val (ptrTo 1))] s0
-- Any access through it is UB.
#guard isUB (check (stOf rnEntry) (argPtr 1 0 .all 1) 4 false)
#guard isUB (check (stOf rnEntry) (argPtr 1 0 .all 1) 4 true)

/-! ### The activations entering builds, symbolic in their mark, id and blocks -/

/-- The activation entering `list_len` builds. -/
def listAct (mark id b : Nat) : Act :=
  { (o1Attrs readOnlyMem).act mark with
    id := id
    params := [{ idx := 0, blk := b, readonly := true, nofree := true, addr := .isNull }] }

#guard listS.acts == [listAct 4 1 1]
#guard (listAct 4 1 1).passesNone false && !(listAct 4 1 1).passesNone true

/-- The activation entering `copy` builds. -/
def copyAct (mark id d q : Nat) : Act :=
  { (o1Attrs argRW).act mark with
    id := id
    params := [{ idx := 0, blk := d, writeonly := true, nofree := true, addr := .none },
               { idx := 1, blk := q, readonly := true, nofree := true, addr := .none }] }

#guard copyS.acts == [copyAct 4 1 1 2]

/-! ## `effMod`: loads and stores through a rooted parameter -/

ll_def effMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @get(ptr noundef readonly captures(none) %p) memory(argmem: read) {
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define void @set(ptr noundef captures(none) %p, i64 noundef %i, i32 noundef %v)
    memory(argmem: readwrite) {
  %q = getelementptr inbounds nuw [4 x i8], ptr %p, i64 %i
  store i32 %v, ptr %q, align 4
  ret void
}
define void @put(ptr noundef writeonly captures(none) %p, i32 noundef %v) memory(argmem: write) {
  store i32 %v, ptr %p, align 4
  ret void
}"


/-- The activation entering `get` builds (`FnAttrs.act`, then `bindRoots`'s id and shadow). -/
def getAct (mark id b : Nat) : Act :=
  { (effMod.f0.attrs).act mark with
    id := id
    params := [{ idx := 0, blk := b, readonly := true }] }

/-- The activation entering `set` builds. -/
def setAct (mark id b : Nat) : Act :=
  { (effMod.f1.attrs).act mark with
    id := id
    params := [{ idx := 0, blk := b }] }

/-- The activation entering `put` builds. -/
def putAct (mark id b : Nat) : Act :=
  { (effMod.f2.attrs).act mark with
    id := id
    params := [{ idx := 0, blk := b, writeonly := true }] }

end LLVM2Lean.Tests.IR.Logic.Effect

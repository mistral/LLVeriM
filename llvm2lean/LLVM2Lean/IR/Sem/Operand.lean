import LLVM2Lean.IR.Sem.Gep
import LLVM2Lean.IR.Syntax.Env
import LLVM2Lean.IR.Syntax.Slice

/-!
# Operands and constants

(docs: reading a module, "Dominator-scoped environments"; types and values, "Values and their
types"; conversion and other operations, "Pointers and integers")

`Opd.eval ρ o` reads a local from the environment by de Bruijn level, or evaluates a constant.
Constants read the module's addresses (`Addrs`, fixed at initialisation) and evaluate their
constant expressions with the code the instructions use (`Val.binOp`, `castVal`, `gep`), so a
constant expression left after the front end's folds (`foldCast`, `foldBin`, `foldGep`, which
follow `LLParser`) and the instruction of the same operation agree by construction.

* `undef t` evaluates to `poison t` (an over-approximation of the
  UB; a named deviation, docs: readings of LangRef, "undef read as poison").
* Conversions (`castVal`) are shared with `Inst.cast`. Pointer conversions (docs: conversion and
  other operations, "Pointers and integers"): `inttoptr x` is `noprov x`; `ptrtoint`/`ptrtoaddr`
  give the pointer's address (`PPtr.addr?`), truncated or zero-extended: its block's base address
  plus its offset for a pointer with provenance (the null block is at 0, so
  `ptrtoint (gep T, null, k)`, Clang's `sizeof` and `offsetof` idiom, is the offset), `a` for
  `noprov a`; `unsupported` for a pointer into an `unnamed_addr` block (`Mem.unnamedAt`). A label
  address's conversion is `unsupported`: LangRef makes inspecting its bits UB, which the semantics
  does not follow (docs: readings of LangRef, "Inspecting a label address"). The checker admits `ptrtoint`/`ptrtoaddr` of a pointer of space
  0 only (`CastOp.scalarOk`): an address in another space is in that space's numbering, which the
  layout does not model (`IR/Target.lean`). `addrspacecast` is `Mem.castAS`
  (`IR/Memory/Space.lean`), and `unsupported` for the null pointer of a space other than 0, unless
  the cast is `nonnull`, which makes a null source poison (`castNonnull`). Block addresses are drawn
  from the internal oracle at allocation (`Mem.alloc`), so a theorem about a run holds under every
  layout.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H]

/-! ## Conversions -/

section
variable [Who]

/-- The address of a pointer in memory `m` (`Mem.addrOf`; docs: conversion and other operations,
"Pointers and integers"): its block's base address plus its offset, or the address of a pointer
without provenance; `none` for poison (and for a block that does not exist, which no run
creates). -/
def PPtr.addr? (m : Mem) : PPtr → Option (BitVec 64)
  | .val p => m.addrOf p
  | .noprov a .. => some a
  | .poison => none

end

@[simp] theorem PPtr.addr?_val (m : Mem) (p : Ptr) : (PPtr.val p).addr? m = m.addrOf p := rfl
@[simp] theorem PPtr.addr?_noprov (m : Mem) (a : BitVec 64) : (PPtr.noprov a).addr? m = some a := rfl
@[simp] theorem PPtr.addr?_poison (m : Mem) : PPtr.poison.addr? m = none := rfl

section
variable [Who]

/-- `addr?` from the fixed fields `k` of the pointer's block (`Mem.fixedP`), as the heap's record
request `fixedOf` answers them. -/
def PPtr.addrF (k : Option Fixed) : PPtr → Option (BitVec 64)
  | .val p => k.map (·.addr + p.off)
  | .noprov a .. => some a
  | .poison => none

end

@[simp] theorem PPtr.addrF_fixedP (m : Mem) (p : PPtr) : p.addrF (m.fixedP p) = p.addr? m := by
  cases p with
  | val q => simp only [PPtr.addrF, Mem.fixedP, Mem.fixedOf_map_addr, PPtr.addr?_val]
  | noprov a => rfl
  | poison => rfl

section
variable [Who]

/-- `ptrtoint`/`ptrtoaddr` to `iB` (`LangRef.md`, `ptrtoint`): the address, truncated or
zero-extended; poison for a poison pointer, and for one derived from an `inrange` GEP (LangRef: "the
result of a pointer comparison or `ptrtoint` (including `ptrtoint`-like operations involving
memory) involving a pointer derived from a `getelementptr` with the `inrange` keyword is
undefined"). `ptrtoaddr` gives the same bits (the fixed target has no non-address bits). Neither
is recorded as an exposure (there is no exposure set; docs: conversion and other operations,
"Pointers and integers"): `ptrtoint` makes the block escape instead (`exposeR`, in `castVal`),
`ptrtoaddr` does not. -/
def PPtr.toInt (m : Mem) (b : Nat) (p : PPtr) : PVal b :=
  match p.addr? m with
  | some a => if p.inrFree then .val (a.setWidth b) else .poison
  | none => .poison

/-- `ptrtoint`/`ptrtoaddr` to `iB` from the pointer's address `a?` (`PPtr.addrR`): `PPtr.toInt`
with the address given (`PPtr.toInt_eq_ofAddr`). -/
def PPtr.intOfAddr (b : Nat) (p : PPtr) : Option (BitVec 64) → PVal b
  | some a => if p.inrFree then .val (a.setWidth b) else .poison
  | none => .poison

end

theorem PPtr.toInt_eq_ofAddr (m : Mem) (b : Nat) (p : PPtr) :
    p.toInt m b = p.intOfAddr b (p.addr? m) := rfl

section
variable [Who]

/-- **The address of a pointer, read through the heap** (`PPtr.addr?`): its block's base address
from the record request `fixedOf`, plus its offset. At `Mem` it is `addr?` of the
memory (`Mem.addrOf_eq_fixedOf`). -/
def PPtr.addrR : PPtr → MG H (Option (BitVec 64))
  | .val p => do return ((← LHeap.access ‹Who› (.fixedOf p.blk)).map (·.addr + p.off))
  | .noprov a .. => pure (some a)
  | .poison => pure none

end

/-- At `Mem`, `addrR` reads the memory's `addr?` (`Mem.addrOf_eq_fixedOf`). -/
theorem PPtr.addrR_run {w : Who} (p : PPtr) (o : Orc) (s : St) :
    (p.addrR : M (Option (BitVec 64))).run o s = .ret [] (.ok (p.addr? s.mem), s) := by
  cases p with
  | val q => rw [PPtr.addr?_val, Mem.addrOf_eq_fixedOf]; rfl
  | noprov a => rfl
  | poison => rfl

section
variable [Who]

/-- **`ptrtoint`/`ptrtoaddr` to `iB` through the heap** (`PPtr.toInt`): the address read by
`addrR`. At `Mem` it is `toInt` of the memory (`PPtr.toIntR_run`). -/
def PPtr.toIntR (b : Nat) (p : PPtr) : MG H (PVal b) := do return p.intOfAddr b (← p.addrR)

/-- **`addrspacecast` to `dst` through the heap** (`Mem.castAS`): the block's home space read by
`fixedR` (`Mem.castASF`); `unsupported` where the result is the target's
(`Mem.castASRefusedF`). At `Mem` it is `castAS` of the memory (`PPtr.castR_run`). -/
def PPtr.castR (dst : AddrSpace) (p : PPtr) : MG H PPtr := do
  let k? ← p.fixedR
  if Mem.castASRefusedF k? dst p then
    unsupported "addrspacecast whose result is the target's: a null pointer, an address without \
      provenance, or a block the destination space does not reach"
  else
    return Mem.castASF k? dst p

end

theorem PPtr.castR_run {w : Who} (dst : AddrSpace) (p : PPtr) (o : Orc) (s : St)
    (h : s.mem.castASRefused dst p = false) :
    (p.castR dst : M PPtr).run o s = .ret [] (.ok (s.mem.castAS dst p), s) := by
  unfold PPtr.castR
  rw [SemM.run_bind, PPtr.fixedR_run, ← Mem.castASF_fixedP]
  simp only [Mem.castASRefused] at h
  simp only [T.ret_bind, T.prepend_nil, h, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem PPtr.toIntR_run {w : Who} (b : Nat) (p : PPtr) (o : Orc) (s : St) :
    (p.toIntR b : M (PVal b)).run o s = .ret [] (.ok (p.toInt s.mem b), s) := by
  unfold PPtr.toIntR
  rw [SemM.run_bind, PPtr.addrR_run]; rfl

/-- **`q`'s offset was set from its block's address**: it carries an anchor of `llvm.ptrmask`
(`Root.mask`), which the mask records exactly when it aligns the address beyond the block's
alignment (`Ptr.masked`), so that the offset differs between placements of the block. Two such
offsets compared within the block read the address (`PPtr.sameBlockIn`). -/
def _root_.LLVM2Lean.IR.Ptr.maskAnchored (q : Ptr) : Bool :=
  q.tags.any fun
    | .mask .. => true
    | _ => false

/-- **A parameter whose `captures` allows `k` of its address keeps private a read of `c` of it**:
`k` allows nothing of the address (`none`) and `c` is some of it.
* `address_is_null` keeps nothing private, whatever is read: LLVM 23.1.6 reads that clause only as
  an address capture (`capturesAddress`, `ModRef.h:387-388` at `llvmorg-23.1.6`; no pass consults
  `address_is_null` apart from `address`), so no pass acts on a read beyond nullness: LLVM's code
  settles it (`corpus/llvm-readings/c65-capnull-cmp-stack-move.ll`; docs: readings of LangRef, "How
  a reading is chosen"). llubi models no capture (`tools/llubi/lib/Value.h:180`): its defined run
  is silence, not a reading.
* `none` keeps every read private, a null check included: the step that reads makes the read `none`
  where no placement of the block can change its answer (`cmpCapture` on a pointer inside its
  block against null, `c68-capnone-nullchk.ll`). -/
def CaptureAddress.barsRead (k c : CaptureAddress) : Bool :=
  k == .none && c != .none

/-- Reading nothing of an address is never kept private. -/
@[simp] theorem CaptureAddress.barsRead_none (k : CaptureAddress) : k.barsRead .none = false := by
  cases k <;> rfl

/-- A read the clause allows (`c ≤ k`) is never kept private. -/
theorem CaptureAddress.barsRead_of_le {k c : CaptureAddress} (h : c ≤ k) : k.barsRead c = false := by
  revert h; cases k <;> cases c <;> decide

/-- **Reading less is kept private less**: a read `c ≤ c'` is barred only where `c'` is. -/
theorem CaptureAddress.barsRead_le {k c c' : CaptureAddress} (hc : c ≤ c')
    (h : k.barsRead c' = false) : k.barsRead c = false := by
  revert hc h; cases k <;> cases c <;> cases c' <;> decide

/-- **`q` carries an `arg` root `f` accepts** (activation, parameter). -/
def _root_.LLVM2Lean.IR.Ptr.anyArg (f : Nat → Nat → Bool) (q : Ptr) : Bool :=
  q.tags.any fun
    | .arg a i _ => f a i
    | _ => false

mutual
/-- **A value carries an `arg` root `f` accepts**: on a pointer, or on the pointer fragments of
its bytes, in any lane or element. -/
def _root_.LLVM2Lean.IR.Val.anyArg (f : Nat → Nat → Bool) : Val → Bool
  | .ptr (.val q) => q.anyArg f
  | .byte bs => bs.any fun
    | .frag q _ _ => q.anyArg f
    | _ => false
  | .vec vs | .agg vs => Val.anyArgList f vs
  | _ => false
/-- `Val.anyArg` on a list. -/
def _root_.LLVM2Lean.IR.Val.anyArgList (f : Nat → Nat → Bool) : List Val → Bool
  | [] => false
  | v :: vs => v.anyArg f || Val.anyArgList f vs
end

/-- **The value carries some `arg` root**: the cheap guard of the check at a `ret`
(`StG.retCaptured`), false on an integer, a pointer without roots or `unit`. -/
abbrev _root_.LLVM2Lean.IR.Val.argRooted (v : Val) : Bool := v.anyArg fun _ _ => true

/-- An integer carries no root: a function that returns one skips the check at its `ret`. -/
@[simp] theorem _root_.LLVM2Lean.IR.Val.argRooted_int (w : Nat) (x : PVal w) :
    (Val.int w x).argRooted = false := rfl

/-- `unit` (a `ret void`) carries no root. -/
@[simp] theorem _root_.LLVM2Lean.IR.Val.argRooted_unit : Val.unit.argRooted = false := rfl

/-- **Some parameter's `captures` keeps the address private** (`none`, the clause whose `ret`
location `StG.retCaptured` reads): the functions whose `ret` is checked. By recursion on the list,
its `cons` equation also stated on the constructor's fields (`capRestr_cons_mk`), so that the walks
decide it on a literal function, as `retBad`. -/
def _root_.LLVM2Lean.IR.capRestr : List ParamAttrs → Bool
  | [] => false
  | a :: as => a.captures.address == .none || capRestr as

@[simp] theorem _root_.LLVM2Lean.IR.capRestr_nil : capRestr [] = false := rfl
@[simp] theorem _root_.LLVM2Lean.IR.capRestr_cons (a : ParamAttrs) (as : List ParamAttrs) :
    capRestr (a :: as) = (a.captures.address == .none || capRestr as) := rfl
theorem _root_.LLVM2Lean.IR.capRestr_cons_mk (nu nn wr na ro wo rn nf nfo ret dou dor : Bool)
    (al : Option Nat) (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress)
    (r : Option (Int × Int)) (re : Bool)
    (sr by_ : Option Ty) (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs)
    (nfc : Option (FTy × BitVec 10)) (as : List ParamAttrs) :
    capRestr (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_ ini
      dbn ab nfc :: as) = (cp.address == .none || capRestr as) := rfl
@[simp] theorem _root_.LLVM2Lean.IR.CaptureAddress.all_beq_none :
    (CaptureAddress.all == .none) = false := rfl

/-- A pointer without roots carries none. -/
@[simp] theorem _root_.LLVM2Lean.IR.Val.argRooted_ptr_nil (b : BlockId) (off : BitVec 64) :
    (Val.ptr (.val ⟨b, off, []⟩)).argRooted = false := rfl

section
variable [Who]

/-- `inttoptr` (docs: pointers, "inttoptr: an address without provenance"): a pointer without
provenance at the zero-extended or truncated address. -/
def PVal.toPtr {w : Nat} : PVal w → PPtr
  | .val x => .noprov (x.setWidth 64)
  | .poison => .poison

/-- The lane count and lane width of a type `bitcast` reinterprets; a scalar is one lane. -/
def Ty.bitLanes : Ty → Option (Nat × Nat)
  | .int w => some (1, w)
  | .fp f => some (1, f.width)
  | .vec n (.int w) => some (n, w)
  | .vec n (.fp f) => some (n, f.width)
  | _ => none

/-- The lanes of a value of an integer-like type of lane width `w` (a scalar is one lane). -/
def Val.bitLanes (w : Nat) : Val → MG H (List (PVal w))
  | .vec vs => vs.mapM (Val.asInt w)
  | v => do return [← v.asInt w]

/-- **A live activation forbids capturing the part `c` of `q`'s address** (LangRef "Address
capture": "The address of the pointer is considered to be captured if the function can exhibit
different observable behavior based on the address of the pointer", `LangRef c46feed:3956-3957`):
`q` is based on parameter `i` of an activation that is still running (its root `Root.arg`, which a
parameter whose `captures` restricts the address gets, `ParamAttrs.rooted`), on this thread or, over
a heap that carries the other threads' (the registry's, `WithReg`), on another (`StG.liveActs`:
LangRef bounds the restriction by the call, not by the thread that reads), and
that parameter's `captures` keeps `c` private (`CaptureAddress.barsRead`: the clause allows nothing
of the address and `c` is some of it). `c` is what the step reads of the address: nothing, whether
it is null (`address_is_null`, "Whether the address is null", `:1551`), or all of it (`address`).
The step answers the verdict of a breach, `capBreach`: what it reads may change what the function
does.
After the activation ends its clause is no longer known: a copy of the pointer that outlived the
call is judged by `StG.addrEnded`. -/
def StG.addrCaptureBarredAt (s : StG H) (c : CaptureAddress) (q : Ptr) : Bool :=
  q.tags.any fun
    | .arg a i _ => s.liveActs.any fun act =>
        act.id == a && act.params.any fun sh => sh.idx == i && sh.addr.barsRead c
    | _ => false

/-- **`q` is a copy of a pointer whose call has ended and whose parameter kept its provenance**:
a root `Root.arg a i k` whose activation `a` is not live (`StG.liveActs`: the running thread's, and
the other threads' on a heap that carries them; another thread's on the guessing heap is refused
anyway, `StG.addrUnseen`), with `k` other than `all`, so the parameter had a `captures` clause
without `provenance` (`captures(none)`, `captures(address…)`, `captures(read_provenance…)`). The copy
outlived the call (stored where the caller reads it, or returned) and the clause the activation had
is not kept once it is popped. LLVM 23.1.6 acts on such a copy: InstCombine folds the caller's
comparison of it with the `alloca` passed as if the call captured nothing (`foldAllocaCmp`,
`InstCombineCompares.cpp:834-900` at `llvmorg-23.1.6`; its tracker stops at any capture component of
a use, `:860-874`, so it acts under `captures(none)`; `Pairs/KnownGaps.lean`, `globCapture`). Reading
the copy's address answers `capBreach` (`StG.addrCaptureBarred`, `StG.cmpEnded`, `Ptr.barredBy`),
whatever the clause was: exact would need the clause recorded in the root, so a clause that let the
address go is refused too (`Pairs/Capture.lean`, `retSrc`). A parameter that let its provenance go
(`Keep.all`: no `captures`, or one with `provenance`) is not checked. Under `captures(provenance)`
its address stays private, but no pass of LLVM 23.1.6 is known to act on that (MemCpyOpt's stack
move gives up on any captured provenance, `MemCpyOptimizer.cpp:1619-1620`), and no witness shows it;
`captures(address_is_null, provenance)` keeps nothing private (`CaptureAddress.barsRead`). -/
def StG.addrEnded (s : StG H) (q : Ptr) : Bool :=
  q.tags.any fun
    | .arg a _ k => k != .all && !s.liveActs.any (·.id == a)
    | _ => false

omit [Who] in
/-- A pointer without roots is no copy of an ended call's pointer. -/
@[simp] theorem StG.addrEnded_nil (s : StG H) (b : BlockId) (off : BitVec 64) :
    s.addrEnded ⟨b, off, []⟩ = false := rfl

omit [Who] in
/-- **No root of `q` names an ended call that kept its provenance**: each `Root.arg` let the
provenance go, or names a live activation. -/
theorem StG.addrEnded_eq_false {s : StG H} {q : Ptr}
    (h : ∀ a i k, Root.arg a i k ∈ q.tags → k = .all ∨ s.liveActs.any (·.id == a) = true) :
    s.addrEnded q = false := by
  simp only [StG.addrEnded, List.any_eq_false]
  intro r hr
  cases r with
  | arg a i k =>
    rcases h a i k hr with hk | hl
    · simp [hk]
    · simp [hl]
  | inr => simp
  | env => simp
  | mask => simp

/-- **`q`'s whole address may not be made an integer**: a live activation forbids capturing it
(`StG.addrCaptureBarredAt` at `all`: the parameter's `captures` allows none of it, or only whether
it is null), or `q` is a copy of an ended call's pointer (`StG.addrEnded`). The steps that make
the address an integer consult it (`castVal`, `Bytes.castR`, `llvm.ptrmask`); a comparison may read
less (`StG.cmpCaptureBarred`, `StG.cmpEnded`). -/
def StG.addrCaptureBarred (s : StG H) (q : Ptr) : Bool :=
  s.addrCaptureBarredAt .all q || s.addrEnded q

omit [Who] in
/-- A pointer without roots is based on no parameter: nothing forbids capturing its address. -/
@[simp] theorem StG.addrCaptureBarred_nil (s : StG H) (b : BlockId) (off : BitVec 64) :
    s.addrCaptureBarred ⟨b, off, []⟩ = false := rfl

omit [Who] in
/-- A pointer without roots is based on no parameter: nothing of its address is kept private. -/
@[simp] theorem StG.addrCaptureBarredAt_nil (s : StG H) (c : CaptureAddress) (b : BlockId)
    (off : BitVec 64) : s.addrCaptureBarredAt c ⟨b, off, []⟩ = false := rfl

omit [Who] in
/-- A conversion to an integer is barred where reading the whole address is, or `q` is a copy of
an ended call's pointer (`StG.addrCaptureBarred`). -/
theorem StG.addrCaptureBarred_eq (s : StG H) (q : Ptr) :
    s.addrCaptureBarred q = (s.addrCaptureBarredAt .all q || s.addrEnded q) := rfl

omit [Who] in
/-- **Reading the whole address is barred exactly where a conversion to an integer is**, for a
pointer that is no copy of an ended call's pointer (`StG.addrEnded`); a conversion of such a copy
is barred too (`StG.addrCaptureBarred_eq`). Restated with `h` when `StG.addrEnded` was added: it
held without it before. -/
theorem StG.addrCaptureBarredAt_all (s : StG H) (q : Ptr) (h : s.addrEnded q = false) :
    s.addrCaptureBarredAt .all q = s.addrCaptureBarred q := by
  rw [StG.addrCaptureBarred_eq, h, Bool.or_false]

omit [Who] in
/-- Every clause allows capturing nothing. -/
theorem CaptureAddress.none_le (x : CaptureAddress) : CaptureAddress.none ≤ x := Or.inl rfl

omit [Who] in
/-- A step that reads nothing of the address is never barred. -/
@[simp] theorem StG.addrCaptureBarredAt_none (s : StG H) (q : Ptr) :
    s.addrCaptureBarredAt .none q = false := by
  simp only [StG.addrCaptureBarredAt, List.any_eq_false]
  intro r _
  cases r <;> simp

/-- **The (activation, parameter) pairs whose address a live activation keeps private**: the
parameters whose `captures` keeps a read of the whole address private (`CaptureAddress.barsRead`),
of the running activations the step sees (`StG.liveActs`; `StG.addrCaptureBarred` on a pointer with
one of them as a root), then those of the activations it does not see (`HeapReg.unseenBar`, as
`StG.addrUnseen` reads them): an integer load of a pointer's bytes is checked as a conversion of
the pointer is (`StG.ptrAddrRefused`); then the marker `(0, 0)` and the live activations, each as
`(a, 0)`, so that a copy of an ended call's pointer is refused as `StG.addrEnded` says. The memory
checks a load's integer reads of pointer bytes against them (`Fixed.loadAddrBarred`,
`Ptr.barredBy`), since it does not see the activations. -/
def StG.addrBarSet (s : StG H) : List (Nat × Nat) :=
  let own := s.liveActs.flatMap fun act =>
    (act.params.filter fun sh => sh.addr.barsRead .all).map fun sh => (act.id, sh.idx)
  let live := (0, 0) :: s.liveActs.map fun act => (act.id, 0)
  match HeapReg.unseenBar s.mem s.nextAct with
  | [] => own ++ live
  | us => own ++ us ++ live

omit [Who] in
/-- At `Mem`, the running thread's activations. -/
theorem StG.addrBarSet_mem (s : St) : s.addrBarSet =
    (s.acts.flatMap fun act =>
      (act.params.filter fun sh => sh.addr.barsRead .all).map fun sh => (act.id, sh.idx)) ++
    ((0, 0) :: s.acts.map fun act => (act.id, 0)) := rfl

/-- A byte of `bs` is a fragment of a pointer whose address a live activation forbids capturing
(`StG.addrCaptureBarred`). -/
def StG.bytesAddrBarred (s : StG H) (bs : List Byte) : Bool :=
  bs.any fun
    | .frag p _ _ => s.addrCaptureBarred p
    | _ => false

/-- **`q` carries the root of a parameter whose address an activation the running thread's step
does not see may keep private** (`HeapReg.unseenBar`, by `Ptr.barredBy`). Over the registry, an
ended call of another thread whose exit the reader's clock has not seen, whose clause the registry
keeps (`Reg.unseenGoneBar`): exactly the parameters whose `captures` keeps the address private.
Over the guessing heap in a module that spawns, any parameter of another thread's activation, whose
clause the thread part does not know: a step that reads any of `q`'s address then answers
`unsupported`, whatever `capBreach` gives, since answering defined would let a proof over that heap
(`Module.SafeThreads`) certify a run the exact check refuses. None at `Mem`
(`StG.addrUnseen_mem`). -/
def StG.addrUnseen (s : StG H) (q : Ptr) : Bool :=
  match HeapReg.unseenBar s.mem s.nextAct with
  | [] => false
  | us => q.barredBy us

omit [Who] in
@[simp] theorem StG.addrUnseen_mem (s : St) (q : Ptr) : s.addrUnseen q = false := rfl

/-- A byte of `bs` is a fragment of a pointer with the root of an activation the step does not see
(`StG.addrUnseen`). -/
def StG.bytesAddrUnseen (s : StG H) (bs : List Byte) : Bool :=
  bs.any fun
    | .frag p _ _ => s.addrUnseen p
    | _ => false

/-- The refusal of an address capture `addrCaptureBarred` forbids. -/
def addrCaptureMsg : String :=
  "the address of a pointer based on a parameter whose captures forbids capturing it (or that may \
    be, where the check cannot tell), made an integer while the call runs (a run cannot tell whether \
    the function's behaviour depends on it)"

/-- **The verdict of a step that reads, while the call runs, more of an address than a live
activation's `captures` allows** (`StG.addrCaptureBarredAt` and the checks built on it): the one
switch every exact refusal of an address capture goes through. LangRef counts any information about
the address as capturing it (`LangRef c46feed:3896-3899`, `:3956-3957`) but gives the capture no
consequence. LLVM 23.1.6's passes act on a broken restriction: they read only the call's `captures`,
never the callee's body (`CaptureTracking.cpp:302-310` at `llvmorg-23.1.6`), and choose placements
it allows, so InstCombine folds a comparison of an `alloca` with a pointer made from its read
address (`foldAllocaCmp`, `InstCombineCompares.cpp:834-900`), InstSimplify one of a `malloc` block
(`computePointerICmp`, `InstructionSimplify.cpp:2838-2877`), and MemCpyOpt merges two `alloca`s a
callee only compares (`MemCpyOptimizer.cpp:1621`, `:1731`; `corpus/llvm-readings/c62`-`c64`): a
real capture is not defined. But the address is captured only when the function's behaviour
depends on it (`:3956-3957`), and a run sees one placement, not whether another changes what
follows (`@my_memmove`, `:3974-3990`): the step answers `unsupported` (the rule's step 3: a run
cannot tell; docs: readings of LangRef, "How a reading is chosen"). llubi does not model captures
(`tools/llubi/lib/Value.h:180`, "TODO: modeling captures"). The memory's verdict for an integer load
(`capBreachOut`) is the same switch. `_exact` says whether the check that refused saw the
activation (`StG.addrCaptureBarredAt`) or over-approximates (`StG.addrUnseen`); a verdict that
tells the two apart reads `if exact then … else unsupported why`. Each step makes one test and one
call, so a refusal does not copy the step's continuation. -/
abbrev capBreach {α : Type} (_exact : Bool) (why : String) : MG H α := unsupported why

omit [Who] in
/-- The step's verdict and the memory's are the same switch (`capBreachOut`, which the memory's
integer loads throw): flipping one without the other fails here. -/
theorem capBreach_eq {α : Type} (exact : Bool) (why : String) :
    (capBreach exact why : MG H α) = throw (capBreachOut exact why) := rfl

/-- **The step that reads fragments `bs` as address bits is refused** (`capBreach`), exactly
(`StG.bytesAddrBarred`) or over-approximating (`StG.bytesAddrUnseen`). -/
def StG.bytesAddrRefused (s : StG H) (bs : List Byte) : Bool :=
  s.bytesAddrBarred bs || s.bytesAddrUnseen bs

/-- **A conversion of `p` to an integer is refused** (`capBreach`): `p`'s whole address kept
private exactly (`StG.addrCaptureBarred`), or over-approximating (`StG.addrUnseen`). -/
def StG.ptrAddrRefused (s : StG H) : PPtr → Bool
  | .val q => s.addrCaptureBarred q || s.addrUnseen q
  | _ => false

/-- The exact part of `StG.ptrAddrRefused`. -/
def StG.ptrAddrBarred (s : StG H) : PPtr → Bool
  | .val q => s.addrCaptureBarred q
  | _ => false

/-- **The running activation returns the address of a pointer based on one of its parameters
whose `captures` keeps the address private**: `v`, its result, carries the root of that parameter
(on a pointer, or on a pointer fragment of a byte value, in any lane or element). LangRef counts
the return value as a location through which a function captures a pointer based on its argument
("the pointer (both address and provenance) is captured through the return value",
`LangRef c46feed:3992-3999`), and `captures(none)` excludes every location
(`LangRef c46feed:1557-1560`, a `ret:` component being the only exception, which the front end
accepts only equal to the default's): the `ret` breaks the restriction, whatever the caller does
with the result. LLVM 23.1.6's passes rely on it: they read only the call's `captures`
(`CaptureTracking.cpp:302-310` at `llvmorg-23.1.6`), so InstCombine folds the caller's comparison of
the result with the `alloca` passed (`foldAllocaCmp`, `InstCombineCompares.cpp:834-900`) to false
while the run compares equal. A breach the optimiser exploits is UB (the rule's step 2; docs:
readings of LangRef, "How a reading is chosen"), not `capBreach`: unlike a comparison (`@my_memmove`,
`:3974-3990`), a returned pointer is the capture itself. `address_is_null` keeps nothing private
(`CaptureAddress.barsRead`). The clause read is the return's (`ParamShadow.retAddr`): a
`captures(…, ret: r)` lets the return carry what `r` allows. -/
def StG.retCaptured (s : StG H) (v : Val) : Bool :=
  match s.acts with
  | act :: _ => act.id != 0 && v.anyArg fun a i =>
      a == act.id && act.params.any fun sh => sh.idx == i && (sh.retAddr.getD sh.addr).barsRead .all
  | [] => false

/-- The UB of a `ret` that captures what its `captures` keeps private (`StG.retCaptured`). -/
def retCapturedWhy : String :=
  "return of a pointer based on a parameter whose captures keeps its address private: the return \
    captures it (LangRef c46feed:3992-3999)"

/-! ### Values of a byte type (`LangRef c46feed:4745-4782`) -/

/-- **A byte as an integer reads it** (`Fixed.resolveByte`, as an integer load reads memory,
`Mem.loadBytes`): a pointer fragment gives the byte of its pointer's address, read through the
heap's record request `fixedOf`, without exposing the pointer (`LangRef c46feed:13697-13698`: "their
provenance stripped without being exposed"); poison when the address is not determined (a pointer
stored at another space, into an `unnamed_addr` constant or function, a label address, or carrying
an `inrange` window). Data bytes are unchanged. -/
def Byte.resolveR : Byte → MG H Byte
  | .frag p i as => do
    let k ← LHeap.access ‹Who› (.fixedOf p.blk)
    return Fixed.resolveByte (fun _ => k) (.frag p i as)
  | b => pure b

/-- `Byte.resolveR` on each byte, in order. -/
def Bytes.resolveR (bs : List Byte) : MG H (List Byte) := bs.mapM Byte.resolveR

/-- **A fragment of `bs` whose address the model does not give**: its byte in `rs`, the bytes
`Bytes.resolveR bs` returns, is poison (`Fixed.resolveByte`'s poison cases: a pointer into an
`unnamed_addr` constant or function, a label address, a pointer with an `inrange` window, a block
that does not exist, a pointer stored at a space other than 0). LangRef gives those bits a value
(`LangRef c46feed:13689-13698`), which the semantics does not know. -/
def Bytes.lostIn (bs rs : List Byte) : Bool :=
  (bs.zip rs).any fun (b, r) => (b matches .frag ..) && r == Byte.poison

/-- **A value of type `t` from the bits `bs` of a byte value, by `bitcast`'s rules for a value of the
byte type** (`LangRef c46feed:13675-13698`):
* to a byte type, the bits unchanged;
* to `iN` or a floating-point type, poison if a bit is poison, otherwise the value of the bits,
  pointer fragments read as their address bits (`Bytes.resolveR`);
* to `ptr addrspace(as)`, poison if a bit is poison; the pointer `p` when `bs` are `p`'s 8
  fragments at space `as`, in order; otherwise a pointer without provenance at the address the
  bits give.
`unsupported` when a fragment's address is not one the model gives (`Bytes.lostIn`), and for other
types (vectors); refused when an integer, floating-point or provenance-free pointer read of a
fragment captures an address a live activation forbids capturing (`StG.addrCaptureBarred`,
`capBreach`; `StG.addrUnseen`). Vectors of bytes are not in the fragment. -/
def Bytes.castR (t : Ty) (bs : List Byte) : MG H Val :=
  match t with
  | .byte _ => return .byte bs
  | .int w => do
    if bs.all Byte.defined then
      let s ← get
      if s.bytesAddrRefused bs then capBreach (s.bytesAddrBarred bs) addrCaptureMsg
      let rs ← Bytes.resolveR bs
      if Bytes.lostIn bs rs then
        unsupported "pointer bits whose address the semantics does not give, read as an integer"
      else return .int w (PVal.decode w rs)
    else return .int w .poison
  | .fp f => do
    if bs.all Byte.defined then
      let s ← get
      if s.bytesAddrRefused bs then capBreach (s.bytesAddrBarred bs) addrCaptureMsg
      let rs ← Bytes.resolveR bs
      if Bytes.lostIn bs rs then
        unsupported "pointer bits whose address the semantics does not give, read as a float"
      else return .int f.width (PVal.decode f.width rs)
    else return .int f.width .poison
  | .ptr as => do
    if bs.all Byte.defined then
      match PPtr.decode bs as with
      | .val p => return .ptr (.val p)
      | _ =>
        -- A pointer without provenance at the bits' address (`LangRef c46feed:13689-13690`): the
        -- fragments give their pointer's address bits, as the integer arm reads them.
        let s ← get
        if s.bytesAddrRefused bs then capBreach (s.bytesAddrBarred bs) addrCaptureMsg
        let rs ← Bytes.resolveR bs
        if Bytes.lostIn bs rs then
          unsupported "pointer bits whose address the semantics does not give, read as a pointer"
        else match Bytes.raw rs with
          | some (a, 0) => return .ptr (.noprov (BitVec.ofNat 64 a))
          | _ => return .ptr .poison
    else return .ptr .poison
  | _ => unsupported "a value of a byte type read at a vector or aggregate type"

/-- `bitcast` between types other than byte types: pointers to pointers unchanged; between
non-pointer types of equal bit width (`LangRef c46feed:13661-13663`) the bits are reinterpreted
little-endian (lane 0 lowest). A result lane is poison iff it overlaps the bits of a poison source
lane (LLVM's poison is per bit; a lane with a poison bit is poison). -/
def bitcastLanesVal (src dst : Ty) (v : Val) : MG H Val :=
  match src, dst with
  | .ptr _, .ptr _ | .vec _ (.ptr _), .vec _ (.ptr _) => pure v
  | s, d => do
    let some (_, a) := s.bitLanes | throwIllFormed "bitcast: source type"
    let some (k, b) := d.bitLanes | throwIllFormed "bitcast: destination type"
    let lanes ← v.bitLanes a
    let n := (lanes.zipIdx.map fun (x, i) =>
      (match x with | .val x => x.toNat | .poison => 0) * 2 ^ (a * i)).sum
    let poisoned (j : Nat) : Bool := lanes.zipIdx.any fun (x, i) =>
      (x matches .poison) && a * i < b * (j + 1) && b * j < a * (i + 1)
    let out : List (PVal b) := (List.range k).map fun j =>
      if poisoned j then .poison else .val (BitVec.ofNat b (n / 2 ^ (b * j)))
    match d with
    | .vec .. => return .vec (out.map (.int b))
    | _ => match out with
      | [x] => return .int b x
      | _ => throwIllFormed "bitcast: lane count"

/-- `bitcast` (`LangRef c46feed:13635-13702`). From a byte type, `Bytes.castR`; to one, the bytes a
`store` of the value writes ("as if the `value` had been stored to memory and read back",
`LangRef c46feed:13663-13664`): a pointer's fragments, a poison value's poison bits. Between a byte
type and a vector type, `unsupported`. Between other types, `bitcastLanesVal`. -/
def bitcastVal (src dst : Ty) (v : Val) : MG H Val :=
  match src, dst with
  | .byte _, .byte _ => pure v
  | .byte _, .vec .. | .vec .., .byte _ =>
    unsupported "bitcast between a byte type and a vector type"
  | .byte _, d => do Bytes.castR d (← v.asBytes)
  | s, .byte _ => return .byte (encode s v)
  | s, d => bitcastLanesVal s d v

/-- The source of an `addrspacecast`, under its `nonnull` flag: the null value of the source's
space, the null block at offset 0 or the address 0 without provenance, is poison
(`LangRef c46feed:13769-13771`); every other pointer is unchanged, and so is every pointer without
the flag. On a vector it applies lane by lane, as the instance's other poison-generating flags of
conversions do (`CastOp.ok`). -/
def castNonnull (nonnull : Bool) : PPtr → PPtr
  | .val q => if nonnull && q.blk == 0 && q.off == 0 then .poison else .val q
  | .noprov a r s st => if nonnull && a == 0 then .poison else .noprov a r s st
  | .poison => .poison

end

/-- Without the flag, the source is unchanged. -/
@[simp] theorem castNonnull_false (p : PPtr) : castNonnull false p = p := by
  cases p <;> simp [castNonnull]

section
variable [Who]

/-- A conversion `op fl` from `src` to `dst`, scalar or lane-wise (`Inst.cast` and constant
`cast`). -/
def castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) : MG H Val :=
  match op with
  | .bitcast => bitcastVal src dst v
  | .ptrtoint | .ptrtoaddr =>
    -- `ptrtoint` captures the provenance (`LangRef c46feed:13518`), `ptrtoaddr` only the address
    -- (`:13563`): unknown code given the integer may access the block, so it escapes (only
    -- environment frames read the flag; docs: calls, "Escape: what the environment can reach").
    let expose (p : PPtr) : MG H Unit := do
      -- An `unnamed_addr` constant or function has no determined address (LangRef).
      if let .val q := p then
        let k ← LHeap.access ‹Who› (.fixedOf q.blk)
        if Fixed.unnamedOf k then
          unsupported "ptrtoint/ptrtoaddr of an unnamed_addr constant or function"
        -- A label address has defined behaviour only under `indirectbr` and compared with null;
        -- its bits may pass through `ptrtoint` and arithmetic "as long as the bits are not
        -- inspected" (`LangRef c46feed:5620-5627`), so inspecting them is UB. The semantics does
        -- not follow the bits to what inspects them: the conversion is `unsupported` (docs:
        -- readings of LangRef, "Inspecting a label address").
        if Fixed.labelOf k then
          unsupported "ptrtoint/ptrtoaddr of a label address: LangRef makes inspecting its bits \
            UB, and the semantics does not follow them"
      -- A live activation's parameter may forbid capturing the address (`StG.addrCaptureBarred`).
      let s ← get
      if s.ptrAddrRefused p then capBreach (s.ptrAddrBarred p) addrCaptureMsg
      match op, p with
      | .ptrtoint, .val q => exposeR q
      | _, _ => pure ()
    match dst with
    | .vec _ (.int b) => do
      let ps ← (← v.asVec).mapM Val.asPtr
      for p in ps do expose p
      return .vec ((← ps.mapM (PPtr.toIntR b)).map (.int b))
    | .int b => do
      let p ← v.asPtr
      expose p
      return .int b (← p.toIntR b)
    | _ => throwIllFormed "ptrtoint: destination type"
  | .inttoptr =>
    -- The result records the blocks exposed by now (`PPtr.stampR`): an exposure after the cast
    -- does not count at its use (`StG.exposedRes`; docs: pointers, "Resolving a pointer made from
    -- an integer").
    match src with
    | .vec _ (.int a) => do
      return .vec ((← (← v.asIntLanes a).mapM fun x => x.toPtr.stampR).map Val.ptr)
    | .int a => do return .ptr (← (← v.asInt a).toPtr.stampR)
    | _ => throwIllFormed "inttoptr: source type"
  | .trunc | .zext | .sext =>
    match src, dst with
    | .int a, .int b | .vec _ (.int a), .vec _ (.int b) => Val.cast op fl a b v
    | _, _ => throwIllFormed "integer conversion: types"
  | .addrspacecast =>
    -- The null pointer of a space other than 0 may designate an object at address 0, which the
    -- null block cannot (`IR/Target.lean`); its cast would refer to that object (`LangRef
    -- c46feed:13752-13754`): `unsupported`. The cast step refuses the null pointer of space 0 too,
    -- an address without provenance and a block the destination does not reach
    -- (`Mem.castASRefusedF`), and a `nonnull` cast makes a null source poison before
    -- (`castNonnull`).
    let fromNull (p : PPtr) : MG H Unit :=
      match p with
      | .val q => if q.blk = 0 && src.ptrSpace != 0 then
          unsupported s!"addrspacecast of the null pointer of address space {src.ptrSpace}, where \
            an object may sit at address 0"
        else pure ()
      | _ => pure ()
    match dst with
    | .ptr d => do
      let p := castNonnull fl.nonnull (← v.asPtr)
      fromNull p
      return .ptr (← p.castR d)
    | .vec _ (.ptr d) => do
      let ps ← (← v.asVec).mapM Val.asPtr
      for p in ps do fromNull (castNonnull fl.nonnull p)
      return .vec ((← ps.mapM fun p => (castNonnull fl.nonnull p).castR d).map .ptr)
    | _ => throwIllFormed "addrspacecast: destination type"

/-- A `getelementptr` index: an integer of any width. -/
def Val.asIdx : Val → MG H ((w : Nat) × PVal w)
  | .int w x => pure ⟨w, x⟩
  | _ => throwIllFormed "gep: index is not an integer"

/-! ## Provenance through integers

(stage 1; docs: pointers, "Resolving a pointer made from an integer") -/

/-- **What one contributor of an `inttoptr` stands for**: the pointer whose block it contributes
(a pointer with provenance; an address without provenance contributes its own resolved
contributor, transitively), and whether that block is all it contributes (`false` for an address
without a resolved contributor, which may stand for any block, and for poison). -/
def ctrOf : Val → Option Ptr × Bool
  | .ptr (.val q) => (some q, true)
  | .ptr (.noprov _ r s _) => (r, r.isSome && s)
  | _ => (none, false)

/-- **The resolved contributor of an `inttoptr` result at address `a`** (`provRes`), from its
contributors `cs` (`ctrOf`) and the fixed fields `ks` of their pointers' blocks: the one whose
block's closed range `[base, base + size]` holds `a`, when every contributor holding it is that
pointer into that block (two blocks holding it, as an end and an abutting start, leave it
unresolved); `sole` when the slice is whole and every contributor is that block alone. The address
0 resolves nothing (it is the null pointer's). -/
def provPick (a : BitVec 64) (whole : Bool) (cs : List (Option Ptr × Bool))
    (ks : List (Ptr × Option Fixed)) (st : Option I2PStamp) : PPtr :=
  let holds := ks.filterMap fun (q, k?) => match k? with
    | some k =>
      if q.blk != 0 && decide (k.addr.toNat ≤ a.toNat) &&
          decide (a.toNat ≤ k.addr.toNat + k.size) then some q
      else none
    | none => none
  match holds with
  | [] => .noprov a none false st
  | q :: _ =>
    if a != 0 && holds.all (· == q) then
      .noprov a (some q) (whole && cs.all fun c => c.2 && c.1.any (·.blk == q.blk)) st
    else .noprov a none false st

/-- **A contributor of an `inttoptr` result's slice, read at the cast** (`provRes`): its pointer
and whether that is its block alone (`ctrOf`), read without failing from the environment `ρ` and
the address table `as`: a local by level (out of scope: nothing); a global's, a function's or a
declaration's address; nothing for any other constant. A constant expression is not evaluated
again at the cast, so a root it carries (an `inrange` window) is never dropped: it gives no block,
and the slice is then not whole. -/
def ctrIn (as : Addrs) (ρ : Env) : Opd → Option Ptr × Bool
  | .loc lvl => (ρ[lvl]?.map ctrOf).getD (none, false)
  | .const (.global g _) => (as.globals[g]?, as.globals[g]?.isSome)
  | .const (.func f) => (as.funcs[f]?, as.funcs[f]?.isSome)
  | .const (.extern d) => (as.decls[d]?, as.decls[d]?.isSome)
  | .const _ => (none, false)

section
variable [Who]

/-- **An `inttoptr` result's resolved contributor** (stage 1; `PPtr.noprov`'s `res`
and `sole`; docs: pointers, "Resolving a pointer made from an integer"): the slice `sl` of the
instruction (`Inst.i2pSlice`) names the pointer operands of the `ptrtoint`s its integer came from;
their pointers read without failing (`ctrIn`: a local's value in `ρ`, the same the `ptrtoint`
converted, the environment being dominator-scoped, `IR/Syntax/Slice.lean`; a global's, a function's
or a declaration's address) and their blocks' fixed fields (the record request `fixedOf`) give
`provPick`. Any other value, and an empty slice, is unchanged: so every instruction but an
`inttoptr` with a slice runs as before. -/
def provRes (ρ : Env) (sl : I2PSlice) (v : Val) : MG H Val :=
  match sl.ctr, v with
  | [], v => pure v
  | o :: os, .ptr (.noprov a none false st) => do
    let as ← getAddrs
    let cs := (o :: os).map (ctrIn as ρ)
    let qs := cs.filterMap (·.1)
    let ks ← qs.mapM fun q => LHeap.access ‹Who› (.fixedOf q.blk)
    return .ptr (provPick a sl.whole cs (qs.zip ks) st)
  | _ :: _, v => pure v

end

/-! ## Constants -/

/-- The pointer at an entity's address, `illFormed` if the module has no such entity (the
checker rules it out). -/
def addrOf (what : String) : Option Ptr → MG H Val
  | some p => pure (.ptr (.val p))
  | none => throwIllFormed s!"constant: no address for {what}"

mutual
/-- The value of a constant (docs: types and values, "Values and their types"). `undef` is read as
poison, which lies below all of its values, a named deviation (docs: readings of LangRef, "undef
read as poison"). -/
def Const.eval : Const → MG H Val
  | .int w k => pure (.int w (.val k))
  | .poison t | .undef t => pure (Val.poisonOf t)
  | .null _ => pure (.ptr (.val Ptr.null))
  | .zero t => pure (Val.zeroOf t)
  | .global g _ => do addrOf "global" (← getAddrs).globals[g]?
  | .func f => do addrOf "function" (← getAddrs).funcs[f]?
  | .extern d => do addrOf "declaration" (← getAddrs).decls[d]?
  | .blockaddr f l => do
    addrOf "blockaddress" (((← getAddrs).blocks.find? (·.1 == (f, l))).map (·.2))
  | .vec _ cs => do return .vec (← Const.evalList cs)
  | .arr _ cs | .struct _ cs => do return .agg (← Const.evalList cs)
  | .bin op fl w a b => do Val.binOp op fl w (← a.eval) (← b.eval)
  | .cast op fl src dst c => do
    -- A constant `inttoptr` resolves its contributor from its constant tree (docs: pointers,
    -- "Resolving a pointer made from an integer").
    provRes #[] (c.i2pSliceCast op) (← castVal op fl src dst (← c.eval))
  | .gep fl t base idxs => do
    let b ← (← base.eval).asPtr
    let is ← (← Const.evalList idxs).mapM Val.asIdx
    let r ← LLVM2Lean.IR.gep fl t b is base.ty.ptrSpace
    match fl.inrange, r with
    | some (lo, hi), .val q =>
      -- `inrange(S, E)` (LangRef `getelementptr`, `LangRef c46feed:13020-13029`): accesses through
      -- any pointer derived from the result must stay in `[result + S, result + E)`; the window
      -- travels with every derived pointer as a root (`Root.inr`, checked by `checkEffect`).
      modify fun s => { s with tagged := true }
      let st : Int := ((q.off.toNat : Int) + lo) % 2 ^ 64
      return .ptr (.val { q with tags := .inr st (st + (hi - lo)) :: q.tags })
    | _, r => return .ptr r
/-- The values of a list of constants. -/
def Const.evalList : List Const → MG H (List Val)
  | [] => pure []
  | c :: cs => do return (← c.eval) :: (← Const.evalList cs)
end

/-! ## Operands -/

/-- The value of an operand in the environment `ρ` (docs: reading a module, "Dominator-scoped
environments"): a local is read by level, out of scope is ill-formed (ruled out by the checker); a
constant is evaluated. -/
def Opd.eval (ρ : Env) : Opd → MG H Val
  | .loc lvl => match ρ[lvl]? with
    | some v => pure v
    | none => throwIllFormed "operand: level out of scope"
  | .const c => c.eval

end

section
variable {w : Who}

@[simp] theorem Opd.eval_loc {ρ : Env} {lvl : Nat} {v : Val} (h : ρ[lvl]? = some v) :
    ((Opd.loc lvl).eval ρ : MG H Val) = pure v := by
  simp [Opd.eval, h]

@[simp] theorem Opd.eval_const (ρ : Env) (c : Const) : ((Opd.const c).eval ρ : MG H Val) = c.eval := rfl

@[simp] theorem Const.eval_int (w : Nat) (k : BitVec w) :
    ((Const.int w k).eval : MG H Val) = pure (.int w (.val k)) := by simp [Const.eval]

@[simp] theorem Const.eval_poison (t : Ty) : ((Const.poison t).eval : MG H Val) = pure (Val.poisonOf t) := by
  simp [Const.eval]

@[simp] theorem Const.eval_undef (t : Ty) : ((Const.undef t).eval : MG H Val) = pure (Val.poisonOf t) := by
  simp [Const.eval]

@[simp] theorem Const.eval_null (as : AddrSpace) :
    ((Const.null as).eval : MG H Val) = pure (.ptr (.val Ptr.null)) := by
  simp [Const.eval]

@[simp] theorem Const.eval_zero (t : Ty) : ((Const.zero t).eval : MG H Val) = pure (Val.zeroOf t) := by
  simp [Const.eval]

end

section
variable [Who]

/-- The values of a list of operands, left to right. -/
def Opd.evalList (ρ : Env) (os : List Opd) : MG H (List Val) := os.mapM (Opd.eval ρ)

end

/-- An empty slice leaves the value unchanged. -/
@[simp] theorem provRes_nil {w : Who} (ρ : Env) (v : Val) :
    (provRes ρ {} v : MG H Val) = pure v := rfl

end LLVM2Lean.IR

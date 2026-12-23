import LLVM2Lean.IR.Sem.Libc.Base

/-!
# `<string.h>`'s built-ins: `memcpy`, `memmove`, `memset`, `strlen`

(docs: library functions, "Built-in C library functions")

`Libc.execString` runs the bulk memory functions on the areas `cArea` checks (C17 7.24.1p2 with
7.1.4: every pointer valid, even for a zero length) and `strlen` on the string `cStr` reads.
`Libc.exec` (`IR/Sem/Libc.lean`) dispatches to it; the rules are listed in that file's module
documentation.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {H : Type} [LHeap H] [Who]

namespace Libc

/-- A pointer argument of libc `memcpy`/`memmove`/`memset` designating `n` bytes, accessed by
`acc`. C17 (Clang's default) makes it UB unless the pointer is valid **even when `n = 0`**
(7.24.1p2 with 7.1.4): null, poison, freed, dead or out-of-bounds pointers, and a destination in
read-only memory, are UB, and so is an access the active functions' `memory(...)` forbids
(`checkEffect`, when `n ≠ 0`), at length 0 too where the memory answers `unsupported` for an access
of no byte (`Mem.checkRecC`); a pointer without provenance is `unsupported` at a nonzero address
(`Mem.noprovAccess`). A dead object is UB for reads too (C17 6.2.4p2), although `Mem.check` lets a
read of one through (LangRef makes it poison for the intrinsics), and so is a block a `tail` call
hides (a torn-down frame). The LLVM
intrinsics keep LangRef's rule (a zero length is a no-op whatever the pointers, `Mem.memcpy`);
C2y's relaxation for `n = 0` is not followed. The pointer, and for a read the offsets of the bytes
it reads as poison (`checkRead`, `Mem.maskCopied`) and its unmarked `initializes` bytes (also in
the mask; the caller passes them to `poisonInits`, which writes nothing). -/
def cArea (p : Val) (n : Nat) (acc : Mem.Access) : MG H (Ptr × List Nat × Option InitPz) := do
  let q ← liftExcept (Mem.deref (← p.asPtr) n 1)
  let fx ← LHeap.access ‹Who› (.fixedOf q.blk)
  let l ← LHeap.access ‹Who› (.liveOf q.blk)
  -- A block a `tail` call hides belongs to a torn-down frame: outside its lifetime, as a dead one.
  -- A dead object's read is UB here whatever its addresses hold now (C17 6.2.4p2), so the reuse
  -- rule, a load's `unsupported` (`Mem.reused`), is set aside to keep that UB first.
  let l : Mem.Liveness :=
    if l.hidden ∧ l.live ≠ .freed then ⟨.dead, false, false, false⟩ else { l with reused := false }
  let k ← liftExcept (Mem.checkRecC fx l q n 1 acc)
  if k.2.live == .dead then
    ub "library call: the object's lifetime has ended (C17 6.2.4p2)"
  -- An access under the active functions' `memory(...)` (docs: library functions, "Attributes on
  -- built-in library functions"), the built-in's own (merged) limits included (`envStep`).
  let (ur, pz) ← if n = 0 then pure ([], none)
    else if acc == .write then do discard <| checkEffect (.val q) n true; pure ([], none)
    else checkRead (.val q) n
  return (q, ur, pz)

/-- **The `captures` bar on a library read**: the `n` bytes at `p`, read by the built-in as
integers, loaded again as `[n x i8]` with the pairs a live `captures` keeps private
(`StG.addrBarSet`). The load is refused (`addrBarredRead`) when a byte is a fragment of a pointer
whose address such a `captures` keeps private (`Fixed.loadAddrBarred`), as an integer load of it
is; it reads what the built-in's read read, which passed every other check. A separate step after
the built-in's reads, so that their UB comes first; nothing for no byte. -/
def barCheck (p : PPtr) (n : Nat) : MG H Unit :=
  if n = 0 then pure () else do
    let bar := (← get).addrBarSet
    let _ ← LHeap.access ‹Who› (.load {} (.arr n (.int 8)) p 1 [] none bar)
    pure ()

/-- Run the `<string.h>` built-in `f` on the arguments `prelude` checked. -/
def execString (cfg : SemCfg) (f : Fn) (args : List Val) : MG H Res := do
  match f, args with
  | .memcpy, [dst, src, n] => do
    let n ← natArg 64 n
    -- The source is read before the destination is written (as `Intrinsic.exec`): its unmarked
    -- `initializes` bytes are poison.
    -- Decided UB of either operand before the other's refusal (a pointer without provenance,
    -- `Mem.noprovAccess`): the other operand's checks run first.
    (match Mem.deref (← dst.asPtr) n 1, Mem.deref (← src.asPtr) n 1 with
      | .error (.ub _), _ => discard <| cArea dst n .write
      | .error (.unsupported _), _ => discard <| cArea src n .read
      | .ok _, .error (.unsupported _) => discard <| cArea dst n .write
      | _, _ => pure () : MG H Unit)
    let (s, ur, pz) ← cArea src n .read
    let (d, _) ← cArea dst n .write
    if 0 < n ∧ d.blk = s.blk ∧ d.off.toNat < s.off.toNat + n ∧ s.off.toNat < d.off.toNat + n then
      ub "memcpy: the source and destination overlap (C17 7.24.2.1p2)"
    -- Over the cap, a read only a right `none` forbids is UB before the refusal (`poisonInits`,
    -- after the copy otherwise).
    if cfg.bulkLimit.any (· < n) then poisonInits pz
    bulkGuard cfg "memcpy" n
    LHeap.access ‹Who› (.copy False (.val d) (.val s) n)
    poisonInits pz
    unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied (.val d) (.val s) ur)
    return .ret dst
  | .memmove, [dst, src, n] => do
    let n ← natArg 64 n
    -- memmove reads the whole source before writing (C17 7.24.2.2p2, "as if" through a temporary):
    -- the source is checked first.
    -- Decided UB of either operand before the other's refusal (a pointer without provenance,
    -- `Mem.noprovAccess`): the other operand's checks run first.
    (match Mem.deref (← dst.asPtr) n 1, Mem.deref (← src.asPtr) n 1 with
      | .error (.ub _), _ => discard <| cArea dst n .write
      | .error (.unsupported _), _ => discard <| cArea src n .read
      | .ok _, .error (.unsupported _) => discard <| cArea dst n .write
      | _, _ => pure () : MG H Unit)
    let (s, ur, pz) ← cArea src n .read
    let (d, _) ← cArea dst n .write
    -- Over the cap, a read only a right `none` forbids is UB before the refusal (as `memcpy`).
    if cfg.bulkLimit.any (· < n) then poisonInits (InitPz.outside pz (.val d) n)
    bulkGuard cfg "memmove" n
    LHeap.access ‹Who› (.copy True (.val d) (.val s) n)
    poisonInits (InitPz.outside pz (.val d) n)
    unless ur.isEmpty do LHeap.access ‹Who› (.maskCopied (.val d) (.val s) ur)
    return .ret dst
  | .memset, [dst, c, n] => do
    let b := BitVec.ofNat 8 (← natArg 32 c)
    let n ← natArg 64 n
    let (d, _, _) ← cArea dst n .write
    bulkGuard cfg "memset" n
    LHeap.access ‹Who› (.memset (.val d) (.val b) n); return .ret dst
  | .strlen, [s] => do
    let p ← s.asPtr
    let bs ← cStr p
    -- The NUL scan reads the bytes as integers: the `captures` bar, after the read's UB.
    barCheck p (bs.length + 1)
    return .ret (.int 64 (.val (BitVec.ofNat 64 bs.length)))
  | _, _ => throwIllFormed "library call: arguments do not match the prototype"

end Libc

end LLVM2Lean.IR

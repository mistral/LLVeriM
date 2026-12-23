import LLVM2Lean.IR.Memory.Mem

/-!
# C strings in memory

`Mem.readCStr`, the read of a NUL-terminated string that the built-ins make (`strlen`, `puts`,
`printf`'s format and `%s`, `IR/Sem/Libc.lean`), as a function of the memory. It is here, beside
the memory's other reads, so that the memory instance can run it as one operation (`Op.cStr`,
`IR/Memory/Model/Instance.lean`): its length is found while reading, so it is not one `load`.
-/

namespace LLVM2Lean.IR
open FVM

namespace Mem

/-- Whether byte `o` of block `b` is provably uninitialised: never written, in a live block. A
written poison byte, or a byte of a dead stack object, is only known to be poison. -/
def uninitAt (mem : Mem) (b : BlockId) (o : Nat) : Bool :=
  !mem.contents.contains (b, o) && ((mem.meta? b).map (·.live == .alive)).getD false

/-- The bytes of the NUL-terminated string at `p`, at most `max` of them (`printf`'s `%.Ns`), read
by one `i8` load per byte (llubi `readStringFromMemory`; `loadU`, so an unspecified byte or an
address byte the model does not give is `unsupported` where it is read): UB on an invalid access,
or on a poison byte. A string runs at most to the end of its block, where the next load is out of bounds. The
pointer must be valid for one byte even when `max = some 0`: the argument must point to an array
(C11 7.21.6.1p8 `s`, 7.1.4), which a null, dangling or freed pointer does not. A poison byte is
tagged `uninit` only when it is provably uninitialised (`uninitAt`, allowlist rule 1). -/
def readCStr (mem : Mem) (p : PPtr) (max : Option Nat := none) : Except Outcome (List UInt8) := do
  let q ← Mem.deref p 1 1
  -- A library function's argument must designate an object in its lifetime (C17 6.2.4p2, 7.1.4):
  -- a block a `tail` call hides belongs to a torn-down frame (UB, where `Mem.check` would refuse a
  -- load from it, `Mem.hiddenRead`), and `Mem.check` lets a read of a dead object through.
  if mem.hiddenAt q.blk then Mem.ub "C string: the object's lifetime has ended (C17 6.2.4p2)"
  let k ← mem.check q 1 1 .read
  if k.live = .dead then Mem.ub "C string: the object's lifetime has ended (C17 6.2.4p2)"
  let bound := ((mem.meta? q.blk).map (·.size)).getD 0 + 1
  go q (max.getD bound) bound 0 #[]
where
  go (q : Ptr) (left : Nat) : Nat → Nat → Array UInt8 → Except Outcome (List UInt8)
    | 0, _, _ => Mem.ub "C string: no NUL terminator within its object"
    | fuel + 1, i, acc =>
      if left ≤ i then .ok acc.toList else do
      let q' := { q with off := q.off + BitVec.ofNat 64 i }
      match ← mem.loadU (.int 8) (.val q') 1 with
      | .int 8 (.val b) =>
        if b = 0 then .ok acc.toList else go q left fuel (i + 1) (acc.push b.toNat.toUInt8)
      | _ =>
        if uninitAt mem q'.blk q'.off.toNat then
          Mem.ub "C string: a byte is uninitialised (uninit)"
        else Mem.ub "C string: a byte is poison"

end Mem

end LLVM2Lean.IR

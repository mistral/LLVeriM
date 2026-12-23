import LLVM2Lean.IR.Own.Sys.Seek

/-!
# Tests of the POSIX contracts without a descriptor, and of `read`, `lseek` and `fstat`

* **`_exit`'s status**: the low byte of the argument, unless the signal state already records
  one (`exitStatus`).
* **`clock_gettime`'s record** is 16 bytes, and the clocks its contract covers (the wall clock
  `CLOCK_REALTIME`) are answered and may go back; id 10 is invalid.
* **`getrandom`'s flags**: `0` and `GRND_NONBLOCK` are valid; `GRND_RANDOM` with `GRND_INSECURE`
  is not, so `EINVAL`.
* **`getppid`'s section**: the environment's answer becomes the parent's id
  (`run_runSection_getppid`).
* **A free descriptor**: the table's rows of `read`, `lseek` and `fstat` start with the lookup of
  the descriptor, so the contract of a call on a free slot applies to each
  (`ltripleO_call_lookup_free`).
* **A found descriptor**: the lookup of a slot that names a description goes on with the phase
  after it (`run_lookup_found`); for `read` on an outside stream, the operation.
* **The position lock of `lseek`**: a directory or a shared description takes it
  (`seekLocked`), and its release advances the lock word's version (`unlockCell`).
* **Clocks that never go back**: `CLOCK_MONOTONIC` is answered and keeps its last reading
  (`clockCell`).
* **The buffer of a `read`**: an owned destination is its first cells and the others
  (`ownOut_split_rest`); a `read` that moves no byte leaves all of them (`ownOut_split_none`); a
  `read` gets at most the count asked (`readBytes`).
-/

namespace LLVM2Lean.IR.Own.Tests.SysCalls

open LLVM2Lean FVM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open scoped FVM.Memory.Product

/-- `_exit(300)` ends the process with status 44, the low byte of 300. -/
example (g : OS.ProcessSignals) : exitStatus { g with exit := none } 300 = 44 := rfl

/-- A status already recorded wins over `_exit`'s argument. -/
example (g : OS.ProcessSignals) : exitStatus { g with exit := some 3 } 300 = 3 := rfl

/-- `_exit(300)` records 44 in a signal state that recorded none. -/
example (g : OS.ProcessSignals) :
    (exitSignals { g with exit := none } 300).exit = some 44 := rfl

/-- A reading of 1.5 s is a 16-byte `__kernel_timespec`. -/
example : (bvBytes (OS.Linux.Time.timespecBytes 1500000000)).length = 16 :=
  length_timespecBytes _

/-- `CLOCK_REALTIME` (0) is answered and may go back: `ltripleO_call_clock_gettime` covers it. -/
example : OS.Linux.Time.answered (0 : Nat) = true ∧ OS.Linux.Time.monotone 0 = false := by
  decide

/-- Clock id 10 is invalid: `ltripleO_call_clock_gettime_einval` covers it. -/
example : OS.Linux.Time.invalid (10 : Nat) = true := by decide

/-- Flags `0` and `GRND_NONBLOCK` (1) are valid; `GRND_RANDOM | GRND_INSECURE` (6) is not. -/
example : OS.Linux.Random.valid 0 = true ∧ OS.Linux.Random.valid 1 = true ∧
    OS.Linux.Random.valid 6 = false := by decide

section
variable [Who]

/-- `getppid`'s section from a state whose environment counter is `k`, at an oracle that answers
`7` there: the parent's id is `7`, in the result and in the OS state. -/
example (cfg : SemCfg) (s : St) (o : Orc) (h : o.get .env (HasTicks.tick s .env) = 7)
    (hsrc : cfg.osSource = .oracle) :
    (Sys.runSection cfg .getppid : M Sys.Ret).run o s =
      .ret [] (.ok (.done (.value 7)), (HasTicks.bump s .env).setOs { s.os with ppid := 7 }) := by
  rw [run_runSection_getppid cfg o s hsrc, h]

end

/-! ## `read`, `lseek`, `fstat` -/

section
variable [Who]

/-- `lseek(3, 0, SEEK_SET)` on a table whose slot 3 is free: `-1` at `off_t`, `errno` set to
`EBADF`. -/
example {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl} {tys : List Ty} {site : FnAttrs}
    {s₀ : St} (hc : PosixCall m d dc .lseek [.int 32 (.val 3#32), .int 64 (.val 0#64),
      .int 32 (.val 0#32)] tys site s₀) {b : BlockId} (hE : ErrnoAt s₀ b)
    (hw : ((envOf d dc [.int 32 (.val 3#32), .int 64 (.val 0#64), .int 32 (.val 0#32)] tys
        site).attrs.mem.errnomem.excludes .write ||
      (pushEnv (envOf d dc [.int 32 (.val 3#32), .int 64 (.val 0#64), .int 32 (.val 0#32)] tys
        site) s₀).acts.any (·.errnomem.excludes .write)) = false)
    (hN : Libc.errnoUnaliased (pushEnv (envOf d dc [.int 32 (.val 3#32), .int 64 (.val 0#64),
      .int 32 (.val 0#32)] tys site) s₀) b = true) (x : BitVec 32)
    (hsrc : cfg.osSource = .oracle) :
    LTriple stOsL (Module.call cfg m ⟨.decl d, [.int 32 (.val 3#32), .int 64 (.val 0#64),
        .int 32 (.val 0#32)], tys, site⟩)
      (fun _ s _ r => s = s₀ ∧ (fdTable Perm.half [] ∗ (ownErrno b x).inl) r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofInt 64 (-1)))) ∧ PosixKept s₀ s) ∧
        (fdTable Perm.half [] ∗ (ownErrno b (errnoAfter (some 9) x)).inl) r)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleO_call_lseek_free hc rfl (by decide) rfl hE hw hN x hsrc

/-- `fstat(3, buf)`, slot 3 naming description 7: the lookup goes on with the phase after it, the
state unchanged. -/
example (cfg : SemCfg) (buf : Val) (o : Orc) (s : St)
    (h : s.os.slots.getD 3 .free = .open 7 false) (hsh : s.os.counterAt .tableSharers ≤ 1) :
    (Sys.runSection cfg (.descriptor (.lookup 3 (.fstat buf))) : M Sys.Ret).run o s =
      .ret [] (.ok (.next (.descriptor (OS.Linux.Descriptor.found
        OS.Linux.DescriptorCall.operation s.os 7 false (.fstat buf)))), s) :=
  run_lookup_found h hsh

/-- `read(fd, q, 5)` on an outside stream without an offset, open for reading: the plan asks the
environment for at most 5 bytes of stream 1. -/
example (e : OS.Description) (hm : e.mode = .read) (ht : e.target = .stream 1)
    (ho : e.offset = none) :
    OS.Linux.ReadWrite.readPlan 5 (some e) = .ask (.input 1 5) :=
  readPlan_stream (by rw [hm]; rfl) ht ho (by decide) (by decide)

end

/-- A `read` of at most 5 bytes gets at most 5, whatever the environment answers. -/
example (c : Nat) (ns : List Nat) : (readBytes 5 c ns).length ≤ 5 :=
  Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)

/-- Sixteen owned cells are their first four beside the twelve others, and an empty byte string
beside all sixteen. -/
example (q : Ptr) (f : BlockId × Nat → Option Byte) :
    ownOut q 16 f = (ownOut q 4 f ∗ outRest q 16 4 f : LProp) ∧
      ownOut q 16 f = (ownBytes q Perm.full [] ∗ outRest q 16 0 f : LProp) :=
  ⟨ownOut_split_rest (by decide) f, ownOut_split_none q 16 f⟩


/-! ## `fstat` and `lseek` on a description -/

/-- The record `fstat` copies out is the 144 bytes of `struct stat`, whatever the metadata. -/
example (st : OS.Stat) : (statBytes (.file 0) st).length = 144 := by
  rw [length_bvBytes, length_recordOf]

-- The table reads the offset in two's complement: `-5` is `-5`.
#guard OS.Linux.signed64 (BitVec.ofInt 64 (-5)).toNat == -5

-- `SEEK_SET`, `SEEK_CUR` and `SEEK_END` move from the start, the offset and the size.
#guard seekTarget 10 100 (-3) 0 == -3 && seekTarget 10 100 (-3) 1 == 7 &&
  seekTarget 10 100 (-3) 2 == 97

-- Without an offset, an origin past `SEEK_HOLE` fails with `EINVAL`, any other with `ESPIPE`.
#guard seekErr 5 == 22 && seekErr 4 == 29 && seekErr 0 == 29

/-- A move gives the cell its new offset; no move leaves the cell. -/
example (cd : OS.Contents PosixExt) (e : OS.Description) : seekCell cd e none = cd := rfl

/-- A directory takes the position lock, whatever its reference count. -/
example (e : OS.Description) (y : Nat) : seekLocked { e with target := .directory y } 1 = true :=
  rfl

/-- A regular file that two descriptors share takes it; one that counts one reference does
not. -/
example (e : OS.Description) (y : Nat) :
    seekLocked { e with target := .file y } 2 = true ∧
      seekLocked { e with target := .file y } 1 = false :=
  ⟨rfl, rfl⟩

/-- The lock's release advances its word's version in the cell by one; without the lock, the
cell is unchanged. -/
example (dd : Nat) (c : OS.Contents PosixExt) :
    (unlockCell dd true c).versions (.offsetLock dd) = c.versions (.offsetLock dd) + 1 ∧
      unlockCell dd false c = c := by
  simp [unlockCell]

/-! ## Clocks that never go back -/

/-- `CLOCK_MONOTONIC` (1) is answered and never goes back: `ltripleO_call_clock_gettime_first`
and `ltripleO_call_clock_gettime_next` cover it. -/
example : OS.Linux.Time.answered 1 = true ∧ OS.Linux.Time.monotone 1 = true := by decide

/-- A clock's cell holds its last reading, and no version or counter. -/
example (n : Nat) (w : OS.Word) :
    (clockCell n).object = .clock n ∧ (clockCell n).versions w = 0 := ⟨rfl, rfl⟩

end LLVM2Lean.IR.Own.Tests.SysCalls

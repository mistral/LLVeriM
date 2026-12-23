import LLVM2Lean.Tests.IR.Sem.Inst
import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.Tests.IR.Sem.EndToEnd

/-!
# Tests for address-observing code in the semantics

(docs: pointers, "Block addresses as internal choices")

`ptrtoint`, pointer `icmp` and `!align` read the addresses the oracle chose at allocation: runs at
the zero oracle (bump allocation) and at chosen oracles. A same-block difference does not depend on
the oracle; a cross-block order does. Whole program: `corpus/stage2/ll/ptr_arith.O*.ll` (llubi
23.1.6 returns 38 for each).
-/

namespace LLVM2Lean.Tests.IR.Sem.Addr
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
open LLVM2Lean.Tests.IR.Sem.Inst (last? i64)

/-- An oracle whose `i`-th internal answer is `f i`. -/
def orc (f : Nat → Nat) : Orc := ⟨f, fun _ => 0⟩

/-! ## Pointer difference in one array is the byte distance, under every layout -/

/-- `p = alloca [10 x i32]; q = gep inbounds i32, p, 7; ptrtoint q - ptrtoint p`. -/
def diff : List Inst :=
  [.alloca (.arr 10 (.int 32)) 64 (i64 1) 0,
   .gep { inbounds := true } (.int 32) (.loc 0) [(64, i64 7)],
   .cast .ptrtoint {} .ptr (.int 64) (.loc 0),
   .cast .ptrtoint {} .ptr (.int 64) (.loc 1),
   .bin .sub {} 64 (.loc 3) (.loc 2)]

#guard last? diff = some (.int 64 (.val 28))
#guard last? diff (orc fun _ => 4096) = some (.int 64 (.val 28))
#guard last? diff (orc fun _ => 2 ^ 64 - 64) = some (.int 64 (.val 28))
-- The address itself is the oracle's answer (16 at the zero oracle: bump allocation, 16-aligned).
#guard last? (diff.take 3) = some (.int 64 (.val 16))
#guard last? (diff.take 3) (orc fun _ => 4096) = some (.int 64 (.val 4096))
-- `ptrtoaddr` gives the same bits; `ptrtoint` to `i32` truncates.
#guard last? (diff.take 2 ++ [.cast .ptrtoaddr {} .ptr (.int 64) (.loc 1)]) (orc fun _ => 4096) =
  some (.int 64 (.val 4124))
#guard last? (diff.take 2 ++ [.cast .ptrtoint {} .ptr (.int 32) (.loc 1)])
  (orc fun _ => 2 ^ 32 + 4096) = some (.int 32 (.val 4124))

/-! ## Pointer `icmp` compares addresses -/

/-- Two `i32` allocas and `icmp ult` on them. -/
def two : List Inst :=
  [.alloca (.int 32) 64 (i64 1) 0, .alloca (.int 32) 64 (i64 1) 0,
   .icmp .ult false .ptr (.loc 0) (.loc 1)]

-- Cross-block order is the oracle's: both outcomes happen.
#guard last? two = some (.int 1 (.val 1))
#guard last? two (orc fun i => if i = 0 then 64 else 16) = some (.int 1 (.val 0))
-- Same-block order does not depend on it.
#guard last? (diff.take 2 ++ [.icmp .ult false .ptr (.loc 0) (.loc 1)]) = some (.int 1 (.val 1))
#guard last? (diff.take 2 ++ [.icmp .ult false .ptr (.loc 0) (.loc 1)]) (orc fun _ => 4096) =
  some (.int 1 (.val 1))
-- A pointer with provenance whose address wraps to 0 equals null.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .gep {} (.int 8) (.loc 0) [(64, i64 (-64))],
  .icmp .eq false .ptr (.loc 1) (.const .null)] (orc fun _ => 64) = some (.int 1 (.val 1))
-- `inttoptr (ptrtoint p)` has p's address but no provenance: equal, and an access through it
-- would resolve to p's block, whose address the `ptrtoint` exposed (ledger row R36); outside a
-- module whose every definition is `optnone` that answer into a stack block is refused
-- (`StG.exposureStands`), so the load is `unsupported` (`Tests/IR/Sem/Prov.lean` runs the
-- `optnone` form).
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .cast .ptrtoint {} .ptr (.int 64) (.loc 0),
  .cast .inttoptr {} (.int 64) .ptr (.loc 1), .icmp .eq false .ptr (.loc 0) (.loc 2)] =
  some (.int 1 (.val 1))
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .cast .ptrtoint {} .ptr (.int 64) (.loc 0), .cast .inttoptr {} (.int 64) .ptr (.loc 1),
  .load (.int 32) (.loc 2) 0 false {}] = none
-- Poison stays poison.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .icmp .eq false .ptr (.loc 0) (.const (.poison .ptr))] =
  some (.int 1 .poison)

/-! ## `!nonnull` and `!align` test the address

`!align n` tests the address the run gives the pointer (`Mem.alignedRun`: the placement of the
blocks is a nondeterministic choice of the run, the data layout being the module's; docs: readings
of LangRef, "Alignment decided on the run's address"). -/

/-- A pointer slot at 8 and an `i32` of alignment `al` (`0`: its ABI alignment, 4) placed at `c`:
store the latter in the former, reload it under `!align 8`. -/
def alignAt (c : Nat) (al : Nat := 0) : Option Val :=
  last? [.alloca .ptr 64 (i64 1) 0, .alloca (.int 32) 64 (i64 1) al,
    .store .ptr (.loc 1) (.loc 0) 0 false,
    .load .ptr (.loc 0) 0 false { align := some 8, nonnull := true }] (orc fun i => if i = 0 then 8 else c)

-- A 4-aligned block placed at 24 is 8-aligned in this run: kept (it was poison when `!align` was
-- decided over every layout). Placed at 20 it is not: poison.
#guard alignAt 24 = some (.ptr (.val ⟨2, 0, []⟩))
#guard alignAt 20 = some (.ptr .poison)
-- An 8-aligned block is, wherever the oracle places it.
#guard alignAt 24 8 = some (.ptr (.val ⟨2, 0, []⟩))
#guard alignAt 40 8 = some (.ptr (.val ⟨2, 0, []⟩))

/-! ## A whole program: `ptr_arith` (llubi 23.1.6: 38) -/

def ptrArithO0 : String := include_str "../../../../corpus/stage2/ll/ptr_arith.O0.ll"
def ptrArithO1 : String := include_str "../../../../corpus/stage2/ll/ptr_arith.O1.ll"
def ptrArithO2 : String := include_str "../../../../corpus/stage2/ll/ptr_arith.O2.ll"

#guard EndToEnd.result (EndToEnd.runText ptrArithO0 "main") == "38"
#guard EndToEnd.result (EndToEnd.runText ptrArithO1 "main") == "38"
#guard EndToEnd.result (EndToEnd.runText ptrArithO2 "main") == "38"

end LLVM2Lean.Tests.IR.Sem.Addr

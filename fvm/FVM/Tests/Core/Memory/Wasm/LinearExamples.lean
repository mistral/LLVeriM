import FVM.Tests.Core.Memory.Wasm.LinearLaws

/-!
# Concrete runs of the Wasm linear-memory instance

Runs from an empty store with junk data (`7`), checked by `decide` (kernel evaluation), except
the footprint facts and `trap_transfers`, which are proved:

1. `alloc` creates a memory whose cells are zero and exist exactly below its length.
2. A little-endian `store` then `load` (and a narrower load inside the stored bytes).
3. Traps: a load crossing the end of the memory; a `fill` of zero bytes past the end (the length
   is read even when no cell is); an operation on an address with no memory is the only `ub`.
   `exhausted` never occurs (`no_exhausted`).
4. `grow`: success (old size answered, new length, created cells zero where the junk was, old
   cells kept); failure at the maximum and failure by the oracle's answer (state unchanged); the
   length record is in the write footprint only when the oracle says `ok`.
5. Overlapping `copy` within one memory, both directions (all the copied bytes are read in the
   pre-state, the bytes the specification's loop gets by running backward when the destination is
   above the source, `S3/4.3:599-610`; a forward loop alone would differ), and a copy between two
   memories.
6. The generic laws at work on the instance: `ReadDetMemModel.readDet_error` transfers a trap to
   any well-formed state with the same global part and the same length record for memory 0,
   whatever its bytes (`trap_transfers`).
-/

namespace FVM.Tests.Core.Memory.Wasm.Examples

open FVM.Memory FVM.Tests.Core.Memory.Wasm FVM.Tests.Core.Memory.Wasm.Store

/-- The state after a run (the same state on an error). -/
def after {β : Type} (o : WOp β) (m : Store) : Store :=
  match WOp.run o m with
  | .ok (_, m') => m'
  | .error _ => m

/-- The answer of a run, `none` on an error. -/
def ans {β : Type} (o : WOp β) (m : Store) : Option β :=
  match WOp.run o m with
  | .ok (v, _) => some v
  | .error _ => none

/-- The error of a run, `none` on success. -/
def err {β : Type} (o : WOp β) (m : Store) : Option WErr :=
  match WOp.run o m with
  | .ok _ => none
  | .error e => some e

theorem wf_after {β : Type} (o : WOp β) {m : Store} (h : WWf m) : WWf (after o m) := by
  unfold after
  cases hr : WOp.run o m with
  | error e => exact h
  | ok r => obtain ⟨v, m'⟩ := r; exact wasm_wf_run o m m' v h hr

/-- The empty store: no memory, junk data `7`. -/
def s0 : Store := ⟨[], fun _ => none, fun _ _ => 7⟩

theorem wf_s0 : WWf s0 := fun a => by simp [s0]

/-- A 32-bit memory type with a maximum of two pages. -/
def t2 : MemType := ⟨.i32, some 2⟩

/-- Memory 0: one page. -/
def s1 : Store := after (.alloc t2 1) s0
/-- Bytes `01 02 03 04` at offset 0. -/
def s2 : Store := after (.store 0 0 .b4 0x04030201#32) s1
/-- Memory 0 grown to two pages. -/
def s3 : Store := after (.grow 0 1 true) s2

/-! ## 1. Allocation -/

/-- `alloc` answers the next address and creates the memory's record and zero cells, exactly
below its length; the global part grows by one memory type. -/
example : ans (.alloc t2 1) s0 = some 0 ∧ s0.pages 0 = none ∧ s1.pages 0 = some 1 ∧
    s1.cell (0, 0) = some 0 ∧ s1.cell (0, 65535) = some 0 ∧ s1.cell (0, 65536) = none ∧
    s1.types = [t2] := by decide

/-! ## 2. Little-endian store and load -/

example : s2.cell (0, 0) = some 1 ∧ s2.cell (0, 3) = some 4 ∧ s2.cell (0, 4) = some 0 ∧
    (ans (.load 0 0 .b4) s2).map BitVec.toNat = some 0x04030201 ∧
    (ans (.load 0 1 .b2) s2).map BitVec.toNat = some 0x0302 ∧
    (ans (.load 0 0 .b8) s2).map BitVec.toNat = some 0x04030201 := by decide

/-! ## 3. Traps and the one `ub` -/

/-- A 4-byte load at 65534 crosses the end of the one-page memory: a trap; at 65532 it is in
bounds. A store that would trap writes nothing (the error carries no state). -/
example : err (.load 0 65534 .b4) s2 = some .trap ∧ err (.load 0 65532 .b4) s2 = none ∧
    err (.store 0 65535 .b2 0#16) s2 = some .trap := by decide

/-- A `fill` of zero bytes at the length succeeds, one past it traps: the bounds check reads the
length even when the range has no cell (so its footprint is the length record). -/
example : err (.fill 0 65536 0 9) s2 = none ∧ err (.fill 0 65537 0 9) s2 = some .trap ∧
    (WOp.fp (.fill 0 65536 0 9) s2).rrecs 0 := by
  refine ⟨by decide, by decide, ?_⟩
  have : s2.inb 0 65536 0 = false := by decide
  rw [fp_fill_not_inb this]; exact ⟨rfl, by decide⟩

/-- An address with no memory is the only `ub`. -/
example : err (.load 1 0 .b1) s2 = some .noMem ∧ WErr.kind .noMem = .ub ∧
    WErr.kind .trap = .trap := by decide

/-- No error is `exhausted`: a failed `grow` is an answer. -/
theorem no_exhausted (e : WErr) : e.kind ≠ .exhausted := by cases e <;> decide

/-! ## 4. `memory.grow` -/

/-- Success: the old size is answered, the length record moves to two pages, the created cells
are zero where the junk was, the old cells keep their values. -/
example : ans (.grow 0 1 true) s2 = some (some 1) ∧ s3.pages 0 = some 2 ∧
    s2.data 0 65536 = 7 ∧ s2.cell (0, 65536) = none ∧ s3.cell (0, 65536) = some 0 ∧
    s3.cell (0, 131071) = some 0 ∧ s3.cell (0, 131072) = none ∧ s3.cell (0, 0) = some 1 ∧
    ans (.size 0) s3 = some 2 := by decide

/-- Failure at the maximum (two pages) even when the oracle says `ok`, and failure by the
oracle's answer: `none` (the language pushes `-1`), the length unchanged. -/
example : ans (.grow 0 1 true) s3 = some none ∧ (after (.grow 0 1 true) s3).pages 0 = some 2 ∧
    ans (.grow 0 1 false) s2 = some none ∧ (after (.grow 0 1 false) s2).pages 0 = some 1 ∧
    ans (.grow 0 0 true) s3 = some (some 2) := by decide

/-- The length record is written only when the oracle says `ok`. -/
example : (WOp.fp (.grow 0 1 true) s2).wrecs 0 ∧ ¬ (WOp.fp (.grow 0 1 false) s2).wrecs 0 :=
  ⟨⟨rfl, rfl, by decide⟩, fun h => Bool.false_ne_true h.1⟩

/-! ## 5. `memory.copy` -/

/-- Forward overlap: `copy 0 1 0 0 3` on `01 02 03 04` gives `01 01 02 03` (a forward byte loop
would give `01 01 01 01`). -/
example : (after (.copy 0 1 0 0 3) s2).cell (0, 0) = some 1 ∧
    (after (.copy 0 1 0 0 3) s2).cell (0, 1) = some 1 ∧
    (after (.copy 0 1 0 0 3) s2).cell (0, 2) = some 2 ∧
    (after (.copy 0 1 0 0 3) s2).cell (0, 3) = some 3 := by decide

/-- Backward overlap: `copy 0 0 0 1 3` gives `02 03 04 04`. -/
example : (after (.copy 0 0 0 1 3) s2).cell (0, 0) = some 2 ∧
    (after (.copy 0 0 0 1 3) s2).cell (0, 1) = some 3 ∧
    (after (.copy 0 0 0 1 3) s2).cell (0, 2) = some 4 ∧
    (after (.copy 0 0 0 1 3) s2).cell (0, 3) = some 4 := by decide

/-- Two memories: a second one allocated, then four bytes copied into it; a copy whose source
range crosses the end traps. -/
def s5 : Store := after (.copy 1 8 0 0 4) (after (.alloc t2 1) s2)

example : s5.types.length = 2 ∧ s5.cell (1, 8) = some 1 ∧ s5.cell (1, 11) = some 4 ∧
    s5.cell (1, 12) = some 0 ∧ s5.cell (0, 0) = some 1 ∧
    err (.copy 1 0 0 65535 2) s5 = some .trap := by decide

/-! ## 6. The generic laws on the instance -/

theorem wf_s2 : WWf s2 := wf_after _ (wf_after _ wf_s0)

/-- **A trap transfers** (`ReadDetMemModel.readDet_error` on this instance): any well-formed
state with the same global part and the same length record for memory 0 traps on the same
out-of-bounds load, whatever its bytes. -/
theorem trap_transfers (m : Store) (hwf : WWf m) (hg : s2.types = m.types)
    (hp : m.pages 0 = some 1) : WOp.run (.load 0 65534 .b4) m = .error .trap := by
  have hi : s2.inb 0 65534 Width.b4.bytes = false := by decide
  refine ReadDetMemModel.readDet_error (μ := Store) (WOp.load 0 65534 .b4) s2 m wf_s2 hwf hg
    ?_ ?_ WErr.trap rfl
  · intro l hl
    have : (WOp.fp (.load 0 65534 .b4) s2).reads l := hl
    rw [fp_load_not_inb hi] at this; exact this.elim
  · intro b hb
    have : (WOp.fp (.load 0 65534 .b4) s2).rrecs b := hb
    rw [fp_load_not_inb hi] at this
    show s2.pages b = m.pages b
    rw [show b = 0 from this.1, hp]; decide

end FVM.Tests.Core.Memory.Wasm.Examples

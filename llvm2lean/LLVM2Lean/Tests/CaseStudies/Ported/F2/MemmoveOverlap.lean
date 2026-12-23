import LLVM2Lean.Tests.CaseStudies.F2.MemmoveOverlap
import LLVM2Lean.Kit.MemOps.Copy
import Std.Tactic.Do

/-!
# F2 `memmove_overlap`, ported to `LLVMKit.MemOps`

The original module (`LLVM2Lean/Tests/CaseStudies/F2/MemmoveOverlap.lean`, card
`bench/cases/f2/memmove_overlap.yaml`) proves the memory step `shift`'s `llvm.memmove` rests on;
`shift_safe` is proved in `LLVM2Lean/Tests/CaseStudies/F2/Memmove.lean`. This port restates its
three theorems with the kit (`section PortCheck` checks that each has the original's type), then
proves what the original could not state without read-after-write lemmas: **the card's value
property at the memory level**. From `main`'s store of `578437695752307201` into its 8-byte `buf`
(bytes 1, …, 8), `shift(buf + 1, buf, 6)`'s `Mem.memmove` succeeds and leaves 1 1 2 3 4 5 6 8:
every `i8` load of `main`'s loop reads the card's byte (`shift_moves`), and
`∑ (i + 1) * buf[i] = 177` (`shifted_sum`).

`shift_safe` (`LLVM2Lean/Tests/CaseStudies/F2/Memmove.lean`) goes through the specification of
`llvm.memmove` over owned memory (`lspec_memmove_policed`, `IR/Own/MemIntrinsic.lean`). The memory
step under it is `LLVMKit.MemOps.memmove_ok` (success on a readable source and a writable
destination, whatever the overlap) and `load_memmove_eq_load_src` (what it leaves).
-/

open LLVM2Lean FVM LLVM2Lean.IR
open LLVMKit.MemOps (check_sub liveOf_of_check load_writeBytes_inside load_memmove_disjoint
  load_memmove_eq_load_src)

namespace CaseStudies.Ported.F2.MemmoveOverlap

open CaseStudies.F2.MemmoveOverlap (mvMod mvMod.f0)

/-! ## The original theorems, through the kit -/

/-- **`llvm.memmove` on two accessible ranges succeeds, whatever their overlap**
(`LLVMKit.MemOps.memmove_ok`, which also names the result). -/
theorem memmove_ok {m : Mem} {d s : Ptr} {n : Nat} {ks kd : _}
    (hs : m.check s n 1 .read = .ok ks) (hd : m.check d n 1 .write = .ok kd) :
    ∃ m', m.memmove (.val d) (.val s) n = .ok m' :=
  ⟨_, LLVMKit.MemOps.memmove_ok hs hd⟩

/-- **`llvm.memcpy` on overlapping ranges of one block is UB** (`Mem.memcpy_overlap_ub`; the access
checks are not needed). -/
theorem memcpy_overlap_error {m : Mem} {d s : Ptr} {n : Nat} {ks kd : _}
    (_hs : m.check s n 1 .read = .ok ks) (_hd : m.check d n 1 .write = .ok kd) (hn : n ≠ 0)
    (hb : d.blk = s.blk) (ho : d.off ≠ s.off) (h1 : d.off.toNat < s.off.toNat + n)
    (h2 : s.off.toNat < d.off.toNat + n) :
    ∃ e, m.memcpy (.val d) (.val s) n = .error e :=
  let ⟨_, h⟩ := Mem.memcpy_overlap_ub (m := m) hn hb ho h1 h2
  ⟨_, h⟩

/-- **`main`'s call `shift(buf + 1, buf, 6)` moves between overlapping ranges**
of one block (pointer arithmetic, no memory: as the original). -/
theorem main_ranges_overlap (buf : Ptr) (h : buf.off.toNat + 7 < 2 ^ 63) :
    (buf.add 1).blk = buf.blk ∧ (buf.add 1).off ≠ buf.off ∧
      (buf.add 1).off.toNat < buf.off.toNat + 6 ∧ buf.off.toNat < (buf.add 1).off.toNat + 6 := by
  have hoff : (buf.add 1).off.toNat = buf.off.toNat + 1 := Ptr.add_off_toNat buf (by omega)
  refine ⟨rfl, fun he => ?_, by omega, by omega⟩
  have := congrArg BitVec.toNat he
  omega

/-! ## The card's value property, at the memory level -/

/-- The value `main` stores in `buf` (`store i64 578437695752307201`): bytes 1, …, 8, little
endian. -/
abbrev bufInit : Val := .int 64 (.val 578437695752307201#64)

/-- `buf`'s bytes after `shift(buf + 1, buf, 6)`: the card's `1 1 2 3 4 5 6 8`. -/
def shifted : List Nat := [1, 1, 2, 3, 4, 5, 6, 8]

/-- **The card's value**: `main`'s loop sums `(i + 1) * buf[i]` over the shifted buffer, 177 (every
term is small and positive, so `sext`, `mul nsw` and `add nsw` compute it exactly). -/
theorem shifted_sum : ((List.range 8).map fun i => (i + 1) * shifted.getD i 0).sum = 177 := by
  decide

/-- **An `i8` load of `buf + j` after `main`'s store** reads byte `j` of the stored value. -/
theorem load_stored {m m₁ : Mem} {buf : Ptr} (hoff : buf.off.toNat + 8 ≤ 2 ^ 64)
    (h₁ : m.store (.int 64) (.val buf) bufInit 8 = .ok m₁) {j : Nat} (hj : j < 8) :
    m₁.load (.int 8) (.val (buf.add j)) 1 =
      .ok (decode (.int 8)
        (m.loadBytes (.int 8) (((encode (.int 64) bufInit).drop j).take 1))) := by
  obtain ⟨q, k, hq, -, -, hk, hm⟩ := Mem.store_eq_ok h₁
  have hqb : q = buf := (PPtr.val.inj hq).symm
  rw [hqb] at hk hm
  subst hm
  have hadd : (buf.add j).off.toNat = buf.off.toNat + j := Ptr.add_off_toNat buf (by omega)
  have hr := Mem.check_read_of_write hk
  rw [load_writeBytes_inside (b := buf.blk) (o := buf.off.toNat) (bs := encode (.int 64) bufInit)
      (t := .int 8) (q := buf.add j) (a := 1) rfl
      (check_sub hr.1 rfl (by show (buf.add j).off.toNat + 1 ≤ buf.off.toNat + 8; omega))
      (by rw [hr.2]; simp) rfl (by omega)
      (by rw [length_encode]; show (buf.add j).off.toNat + 1 ≤ buf.off.toNat + 8; omega),
    hadd, Nat.add_sub_cancel_left]
  rfl

/-- **`shift(buf + 1, buf, 6)` on `main`'s buffer**: after `main`'s store of `578437695752307201`
into `buf` (any memory where that store succeeds, so `buf` is writable for 8 bytes), the
`Mem.memmove` of `shift`'s `llvm.memmove` succeeds, and each `i8` load of `main`'s loop then reads
the card's byte: 1 1 2 3 4 5 6 8. `hoff` keeps `buf + 7` from wrapping. -/
theorem shift_moves {m m₁ : Mem} {buf : Ptr} (hoff : buf.off.toNat + 8 ≤ 2 ^ 64)
    (h₁ : m.store (.int 64) (.val buf) bufInit 8 = .ok m₁) :
    ∃ m₂, m₁.memmove (.val (buf.add 1)) (.val buf) 6 = .ok m₂ ∧
      ∀ i, i < 8 → m₂.load (.int 8) (.val (buf.add i)) 1 =
        .ok (.int 8 (.val (BitVec.ofNat 8 (shifted.getD i 0)))) := by
  obtain ⟨q, k, hq, -, -, hk, hm⟩ := Mem.store_eq_ok h₁
  have hqb : q = buf := (PPtr.val.inj hq).symm
  rw [hqb] at hk hm
  have hk₁ : m₁.check buf 8 8 .write = .ok k := by rw [hm, Mem.check_writeBytes]; exact hk
  have hadd : ∀ j, j < 8 → (buf.add j).off.toNat = buf.off.toNat + j := fun j hj =>
    Ptr.add_off_toNat buf (by omega)
  have hr₁ := Mem.check_read_of_write hk₁
  have hs : m₁.check buf 6 1 .read = .ok k := check_sub hr₁.1 rfl (by omega)
  have hd : m₁.check (buf.add 1) 6 1 .write = .ok k :=
    check_sub hk₁ rfl (by rw [hadd 1 (by omega)]; omega)
  obtain ⟨m₂, hmv⟩ : ∃ m₂, m₁.memmove (.val (buf.add 1)) (.val buf) 6 = .ok m₂ :=
    ⟨_, LLVMKit.MemOps.memmove_ok hs hd⟩
  refine ⟨m₂, hmv, fun i hi => ?_⟩
  have hl : m₁.liveOf buf.blk ≠ .dead := by rw [liveOf_of_check hk₁, hr₁.2]; simp
  have hc : ∀ j, j < 8 → m₁.check (buf.add j) (Ty.int 8).storeSize 1 .read = .ok k := fun j hj =>
    check_sub hr₁.1 rfl (by show (buf.add j).off.toNat + 1 ≤ _; rw [hadd j hj]; omega)
  -- Bytes 0 and 7 are outside the destination; byte `i` of the destination is old byte `i - 1`.
  have key : m₂.load (.int 8) (.val (buf.add i)) 1 =
      m₁.load (.int 8) (.val (buf.add (if i = 0 ∨ i = 7 then i else i - 1))) 1 := by
    by_cases h07 : i = 0 ∨ i = 7
    · rw [ite_eq_left h07]
      refine load_memmove_disjoint hmv (Or.inr ?_)
      rcases h07 with rfl | rfl
      · left; show (buf.add 0).off.toNat + 1 ≤ _; rw [hadd 0 (by omega), hadd 1 (by omega)]; omega
      · right; rw [hadd 1 (by omega), hadd 7 (by omega)]; omega
    · rw [ite_eq_right h07]
      exact load_memmove_eq_load_src hmv rfl hl (hc i hi) rfl
        (by rw [hadd 1 (by omega), hadd i hi]; omega)
        (by show (buf.add i).off.toNat + 1 ≤ _; rw [hadd 1 (by omega), hadd i hi]; omega)
        (hc (i - 1) (by omega)) rfl
        (by rw [hadd (i - 1) (by omega), hadd i hi, hadd 1 (by omega)]; omega)
  rw [key, load_stored hoff h₁ (by split <;> omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals rfl

section PortCheck
example : type_of% @CaseStudies.F2.MemmoveOverlap.memmove_ok = type_of% @memmove_ok := rfl
example : type_of% @CaseStudies.F2.MemmoveOverlap.memcpy_overlap_error =
    type_of% @memcpy_overlap_error := rfl
example : type_of% @CaseStudies.F2.MemmoveOverlap.main_ranges_overlap =
    type_of% @main_ranges_overlap := rfl
end PortCheck

end CaseStudies.Ported.F2.MemmoveOverlap

import Equiv.Whole.UBFreeOracleIndepAMemJ

/-!
# Oracle independence (A): `memcpy`'s address-overlap test under `Placed`

For `IntrCaseH`'s `memcpy` arm.
(B)'s `addrOverlap_false` takes `MemInv` (every non-null block alive). (A)'s `MemJ4` gives only
`Mem.Placed`, and a block may be dead. These are the same facts under `Placed` alone:

* one block: the base cancels, so the test fails once `memcpy`'s same-block test has failed;
* two blocks: the destination is alive (the write check). An alive source is disjoint from it
  (`Placed.disjoint`). A dead source passed the read check, so it is not `reused`: it is disjoint
  from every occupied range, the destination's among them (`range_mem_occupied`).

`addrOverlapF_false_placed` is the same fact on the fixed fields (`copyOverlapUB`'s test).

This file adds no statement. Status: 0 sorry.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

/-- The source passed the read check and the destination the write check: their address ranges
are disjoint when they are distinct blocks. -/
theorem disjoint_of_checks {m : Mem} (hp : m.Placed) {d s : Ptr} {n : Nat} {kd ks : BlockMeta}
    (hd : m.check d n 1 .write = .ok kd) (hs : m.check s n 1 .read = .ok ks)
    (hb : d.blk ≠ s.blk) : Layout.Disjoint ks.addr.toNat ks.size kd.range := by
  obtain ⟨-, hdk, -, -, hdw, -, -⟩ := Mem.check_eq_ok_iff.mp hd
  obtain ⟨-, hsk, hsf, -, -, -, -, -, hsr⟩ := Mem.check_eq_ok_iff.mp hs
  have hdl : kd.live = .alive := (hdw rfl).1
  cases hsl : ks.live with
  | alive => exact hp.disjoint s.blk d.blk ks kd (Ne.symm hb) hsk hdk hsl hdl
  | freed => exact absurd hsl hsf
  | dead =>
    have hr := hsr rfl
    have hocc := Mem.range_mem_occupied hdk hdl
    simp only [Mem.reused, hsl, beq_self_eq_true, Bool.true_and, List.any_eq_false] at hr
    have h1 := hr _ hocc
    simpa using h1

/-- **`memcpy`'s address-overlap test is false under `Placed`**, once its same-block test has
failed. -/
theorem addrOverlap_false_placed {m : Mem} (hp : m.Placed) {d s : Ptr} {len : Nat}
    {kd ks : BlockMeta}
    (hd : m.check d len 1 .write = .ok kd) (hs : m.check s len 1 .read = .ok ks)
    (hn : ¬(d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len)) :
    ¬ Mem.addrOverlap ks kd d s len := by
  obtain ⟨-, hdk, -, -, -, hdb, -⟩ := Mem.check_eq_ok_iff.mp hd
  obtain ⟨-, hsk, -, -, -, hsb, -⟩ := Mem.check_eq_ok_iff.mp hs
  by_cases hb : d.blk = s.blk
  · rw [hb, hsk, Option.some.injEq] at hdk
    subst hdk
    intro ho
    apply hn
    simp only [Mem.addrOverlap] at ho
    refine ⟨hb, fun he => ?_, by omega, by omega⟩
    rw [he] at ho; omega
  · have hdis := disjoint_of_checks hp hd hs hb
    simp only [Mem.addrOverlap, Layout.Disjoint, Layout.Range.stop, BlockMeta.range] at *
    omega

/-- `addrOverlap_false_placed` on the fixed fields (`copyOverlapUB`'s `Mem.addrOverlapF`). -/
theorem addrOverlapF_false_placed {m : Mem} (hp : m.Placed) {d s : Ptr} {len : Nat}
    {kd ks : BlockMeta}
    (hd : m.check d len 1 .write = .ok kd) (hs : m.check s len 1 .read = .ok ks)
    (hn : ¬(d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len)) :
    ¬ Mem.addrOverlapF ks.fixed kd.fixed d s len := by
  have h := addrOverlap_false_placed hp hd hs hn
  simpa [Mem.addrOverlap, Mem.addrOverlapF] using h

end Equiv.Whole.UBFreeOracleIndepAStepMem

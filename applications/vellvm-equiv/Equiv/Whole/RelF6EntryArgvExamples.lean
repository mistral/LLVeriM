import Equiv.Whole.RelF6Entry
import Equiv.Ops.MemInvInitMainExamples

/-!
# `AddrAgree` over all allocations fails at the `argc` entry (rule 6)

Rule-6 witness: `build_main_args`
(`mainSetupL`) places `argv`'s array at an oracle-chosen block whose address need not be Vellvm's.
Vellvm's array sits at `8` (`Z.ofInt 8`, allocation id `1`). So `MemF6.addr` quantified over
every allocation is false at the real `argc` entry. On the corpus program `mainargsM`, under the
oracle `oArgv` (`initAns6`'s `argv` answers), every `μ0` that relates Vellvm's `argv` pointer to
LLVM2Lean's breaks `AddrAgree` (`not_memF6addrAll_argc_entry`), i.e. the unexcluded form of
`MemF6`'s `addr` field. This is why `MemF6.addr` excludes `ArgvAid`, and why
`RelF6Entry.addrLive_entry_excl` proves `AddrAgree` only outside an excluded set `A`.
-/
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Bridge

namespace Equiv.Whole.RelF6EntryArgvExamples

/-- An oracle whose `argv` answers are `initAns6`'s: the array at `argvLow + 2^33`. -/
def oArgv : Orc :=
  Orc.ofList [4096, 0, Equiv.Whole.F6.argvLow, Equiv.Whole.F6.argvLow + 2 ^ 33] []

/-- `argv`'s array pointer at `mainSetupL`'s end has offset `0`, in a block at `argvLow + 2^33`. -/
def argvAt (o : Orc) : Bool :=
  letI : Who := Who.main
  match ((Equiv.Sim.L.mainSetupL Equiv.Whole.ExamplesRunF1.mainargsM 0 "todo" : M CallTarget).run o St.init) with
  | .ret _ (.ok ct, s) => match ct.args with
    | [_, .ptr (.val pl)] => pl.off == 0 && (match s.mem.meta? pl.blk with
        | some k => k.addr.toNat == Equiv.Whole.F6.argvLow + 2 ^ 33 | none => false)
    | _ => false
  | _ => false

theorem argvAt_oArgv : argvAt oArgv = true := by decide +kernel

/-- **`MemF6.addr` over all allocations is false at the `argc` entry**: `AddrAgree` fails for
every `μ0` relating Vellvm's `argv` array (`8`, aid `1`) to LLVM2Lean's (`argvLow + 2^33`,
offset `0`). Stated on `AddrAgree` itself, so it stays true after `MemF6.addr` excludes `ArgvAid`. -/
theorem not_memF6addrAll_argc_entry :
    ∃ pl s1, (letI : Who := Who.main;
      (Equiv.Sim.L.mainSetupL Equiv.Whole.ExamplesRunF1.mainargsM 0 "todo" : M CallTarget).run oArgv St.init) =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      ∀ μ0 : MemMap, PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) → ¬ AddrAgree μ0.ι s1.mem := by
  letI : Who := Who.main
  obtain ⟨pl, s1, hrun, -⟩ := Equiv.Sim.L.mainSetupL_argc1 (m := Equiv.Whole.ExamplesRunF1.mainargsM) 0 "todo"
    (by rw [Equiv.Ops.MemInvInitMain.len_todo]; decide) (by decide +kernel) (by decide +kernel) oArgv
  refine ⟨pl, s1, hrun, fun μ0 hpr hA => ?_⟩
  have h := argvAt_oArgv
  unfold argvAt at h
  rw [hrun] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hoff, hk⟩ := h
  split at hk
  · rename_i k hk'
    cases hpr with
    | alloc a aid b base hb =>
      have h1 := hA _ _ _ _ hb hk'
      rw [h1] at hk
      have h8 : (Z.ofInt 8).toInt = 8 := rfl
      rw [h8] at hoff
      have h0 : BitVec.ofInt 64 (8 - base.toInt) = 0 := hoff
      have h2 : BitVec.ofInt 64 base.toInt = BitVec.ofInt 64 8 := by
        have e : BitVec.ofInt 64 8 = BitVec.ofInt 64 (8 - base.toInt) + BitVec.ofInt 64 base.toInt := by
          rw [← BitVec.ofInt_add]; congr 1; omega
        rw [e, h0]; exact (BitVec.zero_add _).symm
      rw [h2] at hk
      revert hk; decide
  · cases hk

end Equiv.Whole.RelF6EntryArgvExamples

import LLVM2Lean.Tests.CaseStudies.F4.FactRecIR
import LLVM2Lean.Tests.CaseStudies.Ported.F4.FactRec
import LLVM2Lean.IR.Progress.AliasMd

/-!
# F4 `fact_rec`: the stack bound of a recursive factorial (`-O0`)

```c
__attribute__((noinline)) unsigned fact(unsigned n) {
  if (n <= 1) return 1;
  return n * fact(n - 1);
}
int main(void) { return (int)(fact(5u) + (fact(12u) == 479001600u) + fact(0u)); }  /* 122 */
```

`bench/cases/f4/ll/fact_rec.O0.ll` (`-O0`, then `mem2reg`: no `alloca`), card
`bench/cases/f4/fact_rec.yaml`, proof `fact_stack`. The
modules `factMod` and `frameMod` and the definitions of the statements are in
`LLVM2Lean/Tests/CaseStudies/F4/FactRecIR.lean`. The contract is proved over owned memory, by strong induction on
the argument (`LLVM2Lean/Tests/CaseStudies/Ported/F4/FactRec.lean`), and read back here for a caller state whose
memory is well formed (`Mem.Wf`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory BenchProofs.B2 BenchProofs.B1

namespace CaseStudies.F4.FactRec

section
variable {w : Who}

/-- The port's `n!` is the card's. -/
theorem factBV_port (x : BitVec 32) : CaseStudies.Ported.F4.FactRec.factBV x = factBV x := by
  have h : ∀ n, CaseStudies.Ported.F4.FactRec.factN n = factN n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp only [CaseStudies.Ported.F4.FactRec.factN, factN, ih]
  simp only [CaseStudies.Ported.F4.FactRec.factBV, factBV, h]

/-- **`fact` under a stack budget** (total correctness at `-O0`): under any configuration with
budget `b` (any cost model), from a state with room for `depth x` frames of `fact` and a well-formed
memory, `fact(x)` returns `x! mod 2^32`, keeps the caller's state and its stack usage, and ends in no
outcome (`ET`: no UB, no `stackOverflow`, no divergence). -/
theorem fact_spec (cfg : SemCfg) (b : Nat) (hcfg : cfg.budget = some b) (x : BitVec 32)
    (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ Pre cfg b x s⦄
      Module.call cfg factMod (factCall x tys {})
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (factBV x))) ∧ Rel s₀ s; ET⦄ :=
  ⟨fun o s h hp => Memory.wp_mono
    (fun _ _ _ _ ⟨hr, hk⟩ => ⟨by simp only [hr, factBV_port], hk, hk.used⟩) (fun _ _ _ h => h)
    ((CaseStudies.Ported.F4.FactRec.fact_spec cfg b hcfg (x, tys) s₀ hw).le_wp o s h hp)⟩

/-- **`fact_stack`** (card `fact_rec`, stack bound at `-O0`): `fact(x)` is safe within any budget
`b` that holds the caller's stack usage plus `depth x` frames, under any cost model, from a
caller state whose memory is well formed. -/
theorem fact_stack (cfg : SemCfg) (b : Nat) (x : BitVec 32) (tys : List Ty) (s₀ : St)
    (hw : s₀.mem.Wf) (ha : activeOK factMod s₀)
    (hb : s₀.mem.used + depth x * cfg.cost.push 0 ≤ b) :
    SafeCallWithinAt cfg b factMod (factCall x tys {}) s₀ :=
  CaseStudies.Ported.F4.FactRec.fact_stack cfg b x tys s₀ hw ha hb

/-! ## Instances, witness, sharpness -/

/-- **IR costs** (`FrameCost.ir`, the default, LangRef's claim: only `alloca`s and `byval` copies
cost): `fact` charges no stack, so `fact(x)` is safe within the caller's own usage (`SafeCallWithin`,
with the module's alias table `factMod.aa`, which has no statement). -/
theorem fact_stack_ir (x : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf)
    (ha : activeOK factMod s₀) :
    SafeCallWithin s₀.mem.used factMod factMod.aa (factCall x tys {}) s₀ :=
  .of_strip (by rfl) (fact_stack {} _ x tys s₀ hw ha (by simp [FrameCost.push, FrameCost.ir]))

/-- **x86 frame costs** (`FrameCost.x86 su extra`, a backend claim whose frame sizes are a stated
hypothesis, docs: termination and progress, "IR stack bounds and the machine stack"): `depth x`
frames of `su 0 + 8 + extra 0` bytes. -/
theorem fact_stack_x86 (su extra : Nat → Nat) (x : BitVec 32) (tys : List Ty) (s₀ : St)
    (hw : s₀.mem.Wf) (ha : activeOK factMod s₀) :
    SafeCallWithinAt { cost := FrameCost.x86 su extra }
      (s₀.mem.used + depth x * (su 0 + 8 + extra 0)) factMod (factCall x tys {}) s₀ :=
  fact_stack _ _ x tys s₀ hw ha (by simp [FrameCost.push, FrameCost.x86])

/-- **Witness**: the hypotheses hold of the empty state (no active function, no
stack used), so `fact(12)` is safe within 0 bytes at IR level ... -/
theorem fact12_ir_empty : SafeCallWithin 0 factMod factMod.aa (factCall 12#32 [] {}) stEmpty :=
  fact_stack_ir 12#32 [] stEmpty Mem.Wf.empty (by simp [activeOK, stEmpty])

/-- ... and within `12 × 16` bytes with 16-byte frames. -/
theorem fact12_x86_empty :
    SafeCallWithinAt { cost := FrameCost.x86 (fun _ => 8) (fun _ => 0) } 192 factMod
      (factCall 12#32 [] {}) stEmpty :=
  fact_stack_x86 (fun _ => 8) (fun _ => 0) 12#32 [] stEmpty Mem.Wf.empty
    (by simp [activeOK, stEmpty])

/-- **The bound is exact for frames**: with 16-byte frames, `fact(2)` needs two frames, and
under 31 bytes its second frame push overflows (at the zero oracle). -/
theorem fact2_x86_not_within :
    ¬ SafeCallWithinAt { cost := FrameCost.x86 (fun _ => 8) (fun _ => 0) } 31 factMod
      (factCall 2#32 [] {}) stEmpty := by
  intro h; apply h.2 Orc.zero; apply Exists.intro; apply Exists.intro
  repeat (first | exact .ret _ _ _ rfl | apply TStep.Halts.next _ _ _ _ _ rfl)

end

/-! ## The mutant `fact_rec_frame` (card `bench/cases/f4/fact_rec_frame.yaml`)

Each activation of `fact` (`f1` of `frameMod`) keeps a 64-byte `alloca` live across its recursive
call. `fact_stack_ir`'s bound (the caller's usage, 0 from the empty state) fails at once: the first
activation's `alloca` overflows a budget of 0 bytes. -/

section
variable {w : Who}

/-- **The mutant breaks the bound**: under IR costs and the budget `fact_stack_ir` gives
`fact_rec` from the empty state (0 bytes), `fact(1)` of the mutant overflows at its `alloca`. -/
theorem frame_not_within {T : AATable} :
    ¬ SafeCallWithin 0 frameMod T ⟨.fn 1, [.int 32 (.val 1#32)], [], {}⟩ stEmpty := by
  refine SafeCallWithin.not_of_not_strip ?_
  intro h; apply h.2 Orc.zero; apply Exists.intro; apply Exists.intro
  repeat (first | exact .ret _ _ _ rfl | apply TStep.Halts.next _ _ _ _ _ rfl)

end

end CaseStudies.F4.FactRec

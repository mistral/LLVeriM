import LLVM2Lean.Tests.CaseStudies.F4.AckermannIR
import LLVM2Lean.Tests.CaseStudies.Ported.F4.Ackermann
import LLVM2Lean.IR.Progress.AliasMd

/-!
# F4 `ackermann`: termination by a lexicographic measure (`-O1`)

```c
__attribute__((noinline)) unsigned ack(unsigned m, unsigned n) {
  if (m == 0) return n + 1;
  if (n == 0) return ack(m - 1, 1);
  return ack(m - 1, ack(m, n - 1));
}
int main(void) { return (int)(ack(2u, 3u) + ack(3u, 3u)); }  /* 9 + 61 = 70 */
```

`bench/cases/f4/ll/ackermann.O1.ll`, card `bench/cases/f4/ackermann.yaml`, proof `ack_total`. The
module `ackMod` and the definitions of the statements are in `LLVM2Lean/Tests/CaseStudies/F4/AckermannIR.lean`. The
statements are proved over owned memory, by well-founded induction on the lexicographic measure
`(m, n)` (`LLVM2Lean/Tests/CaseStudies/Ported/F4/Ackermann.lean`), and read back here for a caller state whose
memory is well formed (`Mem.Wf`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory BenchProofs.B2 BenchProofs.B1

namespace CaseStudies.F4.Ackermann

section
variable {w : Who}

-- `ackBV` is well-founded, so irreducible: unsealed to match the port's copy.
unseal ackBV CaseStudies.Ported.F4.Ackermann.ackBV in
/-- **`ack_total`** (card `ackermann`, termination at `-O1`): for all `m n`, from any caller state
whose active functions are the module's and whose memory is well formed, `ack(m, n)` returns
`ackBV m n`, keeps the caller's state, and ends in no outcome and no divergence (`ET`, total
correctness), by the lexicographic measure `(m, n)` on calls and `m` on the loop. -/
theorem ack_total (a b : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ activeOK ackMod s⦄
      Module.call {} ackMod ⟨.fn 0, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ :=
  CaseStudies.Ported.F4.Ackermann.ack_total a b tys s₀ hw

/-- **`ack(m, n)` is safe** (`SafeCall`, with the module's alias table `ackMod.aa`, which has no
statement) from such a state, whose memory is well formed. -/
theorem ack_safe (a b : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf)
    (ha : activeOK ackMod s₀) : SafeCall ackMod ackMod.aa ⟨.fn 0, args a b, tys, {}⟩ s₀ := by
  refine .of_strip (by rfl) ?_
  apply safeCallAt_of_wp_total
  intro o
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim)
    ((ack_total a b tys s₀ hw).le_wp o s₀ [] ⟨rfl, ha⟩)

/-- **Witness**: the empty state meets the precondition. -/
theorem ack_safe_empty (a b : BitVec 32) :
    SafeCall ackMod ackMod.aa ⟨.fn 0, args a b, [], {}⟩ stEmpty :=
  ack_safe a b [] stEmpty Mem.Wf.empty (by simp [activeOK, stEmpty])

end

end CaseStudies.F4.Ackermann

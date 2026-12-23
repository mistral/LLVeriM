import LLVM2Lean.Tests.CaseStudies.F2.Matmul2dIR
import LLVM2Lean.Tests.CaseStudies.Ported.F2.Matmul2d

/-!
# F2 `matmul_2d` (probe): `at(a, i, j)` reads `a[i][j]` inside the object, past the row (`-O2nv`)

```c
__attribute__((noinline)) int at(int (*a)[3], int i, int j) { return a[i][j]; }
/* main: ... + 10 * at(a, 0, 3): a[0][3] is a[1][0] in the IR, UB in C (row bound) */
```

`bench/cases/f2/ll/matmul_2d.O2nv.ll`, card `bench/cases/f2/matmul_2d.yaml`, target `at_safe`. The
module `matMod` and the arguments `args` are in `LLVM2Lean/Tests/CaseStudies/F2/Matmul2dIR.lean`. `at` is
`matMod.f1`, one block: `sext` both indices, `getelementptr inbounds [12 x i8]` by `i`, then
`getelementptr inbounds [4 x i8]` by `j`, a `load i32`. `%a` is `nofree noundef readonly
captures(none)`, the function `mustprogress nofree noinline norecurse nosync nounwind willreturn
memory(argmem: read)`.

**The IR-level fact under test**: each `inbounds` step only has to stay inside the allocated object
(LangRef c46feed:12997-13010), so `a[0][3]` is element 3 of the 6 `int`s, not UB. `at_spec` states
it for every array of `int`s with `3 i + j` inside it, both indices non-negative, from a caller state
whose memory is well formed. The statements are proved over owned memory, with signed indices
(`LLVM2Lean/Tests/CaseStudies/Ported/F2/Matmul2d.lean`: `at_spec_signed`, which also covers a negative `j`), and read
back here.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F2.Matmul2d

section
variable {w : Who}

/-- **`at` reads `a[i][j]` as element `3 i + j` of the object** (total correctness at `-O2nv`,
relative to the caller's state `s₀`): in every module `mdl` whose function `g` is this `at`, from
any caller state where `at` is not active and whose activations let a read through `a` pass
(`StG.CallerPasses`; `a` may carry roots), with `a` pointing to the `int`s `xs`, holding no fragment
of a parameter-based pointer (`NoArgFrag`: an integer load of one is refused under
`captures(none)`), a well-formed memory, and non-negative `i`, `j` with `3 i + j < |xs|` (so
`a[0][3]`, past the row, when
`|xs| = 6`): the call returns `xs[3 i + j]` and keeps the caller's state (`St.KeptR`); no run has UB
or diverges. From `at_spec_signed`. -/
theorem at_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (xs : List (BitVec 32)) (i j : BitVec 32) (hi : i.msb = false) (hj : j.msb = false)
    (hk : 3 * i.toNat + j.toNat < xs.length) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.CallerPasses a false ∧ IntArr s.mem 32 4 4 a xs ∧
      Own.NoArgFrag (Own.storedBytes s.mem a (xs.length * 4)) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args a i j, tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (xs[3 * i.toNat + j.toNat]'hk))) ∧ St.KeptR s₀ s;
      ET⦄ := by
  have hi' := BitVec.toInt_eq_toNat_of_msb hi
  have hj' := BitVec.toInt_eq_toNat_of_msb hj
  have e : (3 * i.toInt + j.toInt).toNat = 3 * i.toNat + j.toNat := by omega
  have T := CaseStudies.Ported.F2.Matmul2d.at_spec_signed (w := w) mdl g hg a xs i j (by omega)
    (by omega) (by omega) (by omega) tys s₀
  simp only [e] at T
  exact T

/-- **`at_safe`** (the card's target, the facade; docs: termination and progress, "The safety
claims"): for `a` pointing to 6 readable `int`s in a well-formed memory and `0 ≤ i`, `0 ≤ j`,
`3 i + j < 6`, the call of `at` has no UB at any oracle (`mustprogress` and `willreturn` included),
never ends `unsupported` or `illFormed`, and never exits or traps; by `at_spec` and
`safeCallAt_of_wp_total`. Stated as `SafeCallStrip`, the claim for the binary built without the
module's alias metadata (`strip`): `at`'s text carries `!tbaa`, and the claim with it (`SafeCall`)
waits for the alias judgement's proof rules. -/
theorem at_safe (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some matMod.f1) (a : Ptr)
    (xs : List (BitVec 32)) (h6 : xs.length = 6) (i j : BitVec 32) (hi : i.msb = false)
    (hj : j.msb = false) (hk : 3 * i.toNat + j.toNat < 6) (tys : List Ty) (s₀ : St)
    (hna : g ∉ s₀.active) (hc : s₀.CallerPasses a false) (harr : IntArr s₀.mem 32 4 4 a xs)
    (hf : Own.NoArgFrag (Own.storedBytes s₀.mem a (xs.length * 4))) (hw : s₀.mem.Wf) :
    SafeCallStrip mdl ⟨.fn g, args a i j, tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  have := (at_spec (w := w) mdl g hg a xs i j hi hj (by omega) tys s₀).le_wp o s₀ []
    ⟨rfl, hna, hc, harr, hf, hw⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

/-- **Witness**, the index side: `main`'s call `at(a, 0, 3)` meets `at_safe`'s index
hypotheses (the array side is `main`'s constant `@__const.main.a`, 6 `int`s; the recorded run
returns 128). -/
theorem main_call_indices : (0#32).msb = false ∧ (3#32).msb = false ∧
    3 * (0#32).toNat + (3#32).toNat < 6 := by decide

/-- **Mutant `matmul_2d_past`** (`at(a, 1, 3)`, offset 24 of the 24-byte object): its indices fail
`at_safe`'s hypothesis, so the theorem cannot be instantiated at its call. -/
theorem past_call_indices : ¬ (3 * (1#32).toNat + (3#32).toNat < 6) := by decide

end

end CaseStudies.F2.Matmul2d

import LLVM2Lean.Tests.CaseStudies.F6.NanCompareIR
import LLVM2Lean.Tests.CaseStudies.Ported.F6.NanCompare

/-!
# F6 `nan_compare`: insertion sort by `<` over NaNs (target `isort_nan_spec`, `-O1`)

```c
__attribute__((noinline)) void isort(double *v, int n) {
  for (int i = 1; i < n; ++i) {
    double x = v[i];
    int j = i - 1;
    while (j >= 0 && x < v[j]) { v[j + 1] = v[j]; --j; }
    v[j + 1] = x;
  }
}
```

`bench/cases/f6/ll/nan_compare.O1.ll`, card `bench/cases/f6/nan_compare.yaml`. Functions: 0
`@make_nan`, 1 `@preds`, 2 `@isort`, 3 `@main`. The module `ncMod`, the list-level loop `isortL`
and the definitions of the statements are in `LLVM2Lean/Tests/CaseStudies/F6/NanCompareIR.lean`.

**Statements.** `isortL_nan`: for every NaN `a`, `b` (any payload and sign), `isortL {3, 1, a,
2, 0.5, b} = {1, 3, a, 0.5, 2, b}`; every comparison with a NaN is false (`FCmpPred.bits_nan_left`,
`_right`, `LangRef c46feed:13925-13964`). `isort_nan_spec`, the card's target at the IR level:
`isort` on that array, writable doubles in a well-formed memory, leaves `isortL` of it there and
writes nothing else, with no UB and no divergence. Both are proved in
`LLVM2Lean/Tests/CaseStudies/Ported/F6/NanCompare.lean`, `isort` over owned memory, and read back here.
-/

open Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVMKit.Arrays

namespace CaseStudies.F6.NanCompare

/-- **`isort_nan_spec`, list level**: for every NaN `a` and `b` (any payload, any sign), insertion
sort by `fcmp olt` of `{3, 1, a, 2, 0.5, b}` gives `{1, 3, a, 0.5, 2, b}`: every comparison with a
NaN is false (`FCmpPred.bits_nan_left`, `_right`), so each NaN stops the element it meets. -/
theorem isortL_nan (a b : BitVec 64) (ha : FP.isNaN .double a = true)
    (hb : FP.isNaN .double b = true) :
    isortL [d3, d1, a, d2, dh, b] = [d1, d3, a, dh, d2, b] :=
  CaseStudies.Ported.F6.NanCompare.isortL_eq ▸ CaseStudies.Ported.F6.NanCompare.isortL_nan a b ha hb

section
variable {w : Who}

/-- **`isort_nan_spec`** (the card's target): in every module whose function `g` is this `isort`,
from a caller state where it is not active, whose activations let reads and writes through `v`
pass and whose memory is well formed, with `v` pointing to the writable doubles
`{3, 1, a, 2, 0.5, b}`, `a` and `b` any NaNs, their bytes holding no fragment of a parameter-based
pointer (`NoArgFrag`: an integer load of one is refused under `captures(none)`): the call leaves
`{1, 3, a, 0.5, 2, b}` there and writes nothing else; no run has UB or diverges. -/
theorem isort_nan_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ncMod.f2) (v : Ptr)
    (a b : BitVec 64) (ha : FP.isNaN .double a = true) (hb : FP.isNaN .double b = true)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses v false ∧ s.CallerPasses v true) ∧
      IntArrW s.mem 64 8 8 v [d3, d1, a, d2, dh, b] ∧ Own.NoArgFrag (Own.storedBytes s.mem v 48) ∧
      s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val v), .int 32 (.val 6#32)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (arrWSet v 6 8) s₀ s ∧
      IntArrW s.mem 64 8 8 v [d1, d3, a, dh, d2, b]; ET⦄ :=
  CaseStudies.Ported.F6.NanCompare.isort_nan_spec mdl g hg v a b ha hb tys s₀

end

end CaseStudies.F6.NanCompare

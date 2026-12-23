import LLVM2Lean.Tests.CaseStudies.F6.NewtonSqrtIR
import LLVM2Lean.Tests.CaseStudies.Ported.F6.NewtonSqrt

/-!
# F6 `newton_sqrt`: Newton's iteration on doubles, bit for bit (target `newton_spec`, `-O1`)

```c
__attribute__((noinline)) double newton_sqrt(double a) {
  if (a <= 0.0) return 0.0;
  double x = a > 1.0 ? a : 1.0;
  for (int i = 0; i < 64; ++i) {
    double next = 0.5 * (x + a / x);
    if (next == x) break;
    x = next;
  }
  return x;
}
```

`bench/cases/f6/ll/newton_sqrt.O1.ll`, card `bench/cases/f6/newton_sqrt.yaml`. Functions: 0
`@newton_sqrt`, 1 `@main`. The module `nsMod`, the loop on the bits `newton` and the definitions of
the statements are in `LLVM2Lean/Tests/CaseStudies/F6/NewtonSqrtIR.lean`.

**Statement.** `newton a` runs the loop on the bits with the value layer's operations
(`FBinOp.bits` at LLVM2Lean's NaN default): `some r` when no operation yields a NaN, `none` otherwise
(a NaN result is a set of candidates, `FP.Res.nan`, LangRef c46feed:4373-4388). `newton_call`: when
`newton a = some r`, the call returns `r`, at every oracle (each operation has one candidate), keeps
the caller's state, and has no UB and no divergence. `newton_spec` (the card's): at `2.0` the call
returns `0x3FF6A09E667F3BCC`, `1.4142135623730949` (`newton_two`, by evaluation in the kernel). The
call is proved over owned memory (`LLVM2Lean/Tests/CaseStudies/Ported/F6/NewtonSqrt.lean`) and read back here for a
caller state whose memory is well formed (`Mem.Wf`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B2 BenchProofs.B1

namespace CaseStudies.F6.NewtonSqrt

/-- **`newton_spec`'s value** (card): `newton 2.0 = 1.4142135623730949`, by evaluation. -/
theorem newton_two : newton 0x4000000000000000#64 = some 0x3FF6A09E667F3BCC#64 := by
  decide +kernel

section
variable {w : Who}

/-- **`newton_sqrt` at `-O1`, bit for bit**: in any module whose function `g` is this
`newton_sqrt`, from any caller state where it is not active and whose memory is well formed, when
the loop on the bits gives `r` (no NaN on the way), the call returns `r` at every oracle, keeps the
caller's state, and has no UB, no `unsupported` outcome and no divergence. -/
theorem newton_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some nsMod.f0)
    (a r : BitVec 64) (h : newton a = some r) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args a, tys, {}⟩
    ⦃Post r s₀; ET⦄ :=
  ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.F6.NewtonSqrt.newton_call mdl g hg a r
    (CaseStudies.Ported.F6.NewtonSqrt.newton_eq ▸ h) tys s₀).le_wp o s hi ⟨hs, hg', hs ▸ hw⟩⟩

/-- **`newton_spec`** (the card's target): `newton_sqrt(2.0)` returns `1.4142135623730949`
(`0x3FF6A09E667F3BCC`, one ulp below the correctly rounded `√2`), totally, at every oracle, from a
caller state whose memory is well formed. -/
theorem newton_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some nsMod.f0)
    (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args 0x4000000000000000#64, tys, {}⟩
    ⦃Post 0x3FF6A09E667F3BCC#64 s₀; ET⦄ :=
  newton_call mdl g hg _ _ newton_two tys s₀ hw

/-- **Witness**: `nsMod`'s own `newton_sqrt` is function 0, and the empty state has
nothing active and a well-formed memory, so `newton_spec`'s hypotheses and precondition hold
there. -/
theorem newton_pre_empty :
    nsMod.funcs[0]? = some nsMod.f0 ∧ 0 ∉ stEmpty.active ∧ stEmpty.mem.Wf :=
  ⟨rfl, by simp [stEmpty], Mem.Wf.empty⟩

end

end CaseStudies.F6.NewtonSqrt

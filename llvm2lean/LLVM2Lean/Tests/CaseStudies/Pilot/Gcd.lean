import LLVM2Lean.Tests.CaseStudies.Pilot.GcdIR
import LLVM2Lean.Tests.CaseStudies.Ported.Pilot.Gcd
import LLVM2Lean.IR.Progress.AliasMd

/-!
# Pilot `gcd` (family F1): Euclid's algorithm on `unsigned`

```c
__attribute__((noinline)) unsigned gcd(unsigned a, unsigned b) {
  while (b != 0) { unsigned t = a % b; a = b; b = t; }
  return a;
}
int main(void) { return (int)(gcd(1071u, 462u) + gcd(0u, 5u) + gcd(7u, 0u)); }  /* 33 */
```

`bench/cases/pilot/ll/gcd.O1.ll`, card `bench/cases/pilot/gcd.yaml`. The module `gcdMod` and the
definitions of the statements are in `LLVM2Lean/Tests/CaseStudies/Pilot/GcdIR.lean`. The contracts of `gcd` and
`main` are proved over owned memory (`LLVM2Lean/Tests/CaseStudies/Ported/Pilot/Gcd.lean`) and read back here for a
caller state whose memory is well formed (`Mem.Wf`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory BenchProofs.B2 BenchProofs.B1

namespace CaseStudies.Pilot.Gcd

section
variable {w : Who}

/-- **`gcd`, total correctness at `-O1`**: in any module whose function `g` is this `gcd`, from any
caller state where `gcd` is not active and whose memory is well formed, the call returns
`Nat.gcd a b` (at width 32), keeps the caller's state (`St.Kept`), and has no UB, no `unsupported`
outcome and no divergence (`ET`). -/
theorem gcd_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active⦄
      Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
    ⦃Post a b s₀; ET⦄ :=
  ⟨fun o s hi ⟨hs, hg'⟩ => (CaseStudies.Ported.Pilot.Gcd.gcd_spec mdl g hg a b tys s₀).le_wp
    o s hi ⟨hs, hg', hs ▸ hw⟩⟩

/-- `gcd_spec` as a continuation-style call rule: the caller continues at the result, its facts
kept through `St.Kept`, from a well-formed memory. -/
theorem gcd_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ s.mem.Wf) ⊓ fun o s _ => ∀ s' h', St.Kept s s' →
        Q (.ret (.int 32 (.val (gcdBV a b)))) o s' h')
      Q (EU, DivPost.total) :=
  CaseStudies.Ported.Pilot.Gcd.gcd_call mdl g hg a b tys Q EU

/-- **`main` returns 33** (total correctness at `-O1`): from any state where neither `main` nor
`gcd` is active and whose memory is well formed, by `gcd`'s contract at its three calls. -/
theorem main_spec (s₀ : St) (hw : s₀.mem.Wf) :
    ⦃fun _ s _ => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active⦄
      Module.call {} gcdMod ⟨.fn 1, [], [], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s; ET⦄ :=
  ⟨fun o s hi ⟨hs, h1, h0⟩ => (CaseStudies.Ported.Pilot.Gcd.main_spec s₀).le_wp o s hi
    ⟨hs, h1, h0, hs ▸ hw⟩⟩

/-- **`main` is safe** (`SafeCall`, the facade with the module's alias table
`gcdMod.aa`, which has no statement; docs: termination and progress, "The safety claims"): from a
state with no active function and a well-formed memory, at every oracle the run of `main` has no UB
(`mustprogress` and `willreturn` violations included), never ends `unsupported` or `illFormed`, and
never exits or traps; by `main_spec` and `safeCallAt_of_wp_total`. -/
theorem main_safe (s₀ : St) (hs : s₀.active = []) (hw : s₀.mem.Wf) :
    SafeCall gcdMod gcdMod.aa ⟨.fn 1, [], [], {}⟩ s₀ :=
  CaseStudies.Ported.Pilot.Gcd.main_safe s₀ hs hw

/-- **Witness**: the hypotheses can hold. The empty state has no active function and a
well-formed memory, so `main_safe` applies to it; there `gcd_spec`'s precondition holds for
`gcdMod`'s own `gcd`. -/
theorem main_safe_empty : SafeCall gcdMod gcdMod.aa ⟨.fn 1, [], [], {}⟩ stEmpty :=
  main_safe stEmpty rfl Mem.Wf.empty

theorem gcd_pre_empty : stEmpty = stEmpty ∧ 0 ∉ stEmpty.active ∧
    gcdMod.funcs[0]? = some gcdMod.f0 ∧ stEmpty.mem.Wf :=
  ⟨rfl, by simp [stEmpty], rfl, Mem.Wf.empty⟩

end

end CaseStudies.Pilot.Gcd

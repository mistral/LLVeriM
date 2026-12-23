import Equiv.Whole.WildPairsF6

/-!
# The pairing clause is kept by a push

`WildPairsF6.EnvRel6` adds `WildPairs6` to `EnvRel` at `wild := true`. A step that writes a local
(`EnvRel.push`) or a `void` slot (`EnvRel.push_none`) keeps it, provided at `true` the written pair
meets `WildPairV`. A smaller scope (a mask, or any sub-scope of the same length) keeps it too.
The mask itself is `EnvRel6.mask` (RelF6), and F6a's (L0)/(L4) give the clause at `false`
(`RelF6.wildPairs6_of_false`).

* `WildPairs6.push`/`push_none`/`sub`;
* `EnvRel6.push` (premise `wild = true → WildPairV v w`), `EnvRel6.push_none`, `EnvRel6.sub`,
  `EnvRel6.of_false` (`EnvRel` and the clause give `EnvRel6` at any `wild`), `EnvRel6.weaken`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Sim.Instr (EnvRel)
open LLVM2Lean.IR (Env Ctx Val PPtr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)

set_option autoImplicit false

namespace Equiv.Whole.WildPairsF6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A smaller scope** (every named slot of `sc'` is `sc`'s): the pairing is kept. -/
theorem WildPairs6.sub {sc sc' : Equiv.Corr.Scope} {l : local_env} {ρ : Env}
    (hs : ∀ (lvl : Nat) (x : local_id), sc'[lvl]? = some (some x) → sc[lvl]? = some (some x))
    (h : WildPairs6 sc l ρ) : WildPairs6 sc' l ρ :=
  fun lvl x dv w hx => h lvl x dv w (hs lvl x hx)

/-- **A fresh local `x` written with a paired value** extends the pairing (`EnvRel.push`). -/
theorem WildPairs6.push {sc : Equiv.Corr.Scope} {l : local_env} {ρ : Env} {x : local_id}
    {v : dvalue} {w : Val} (hlen : sc.length = ρ.size) (h : WildPairs6 sc l ρ)
    (hx : x ∉ sc.filterMap id) (hv : WildPairV v w) :
    WildPairs6 (sc ++ [some x]) (Maps.add x v l) (ρ.push w) := by
  intro lvl y dv w' hy hl hρ
  by_cases hlt : lvl < sc.length
  · rw [List.getElem?_append_left hlt] at hy
    have hxy : x ≠ y := by
      rintro rfl; exact hx (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hy, rfl⟩)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy] at hl
    rw [Array.getElem?_push] at hρ
    simp only [show lvl ≠ ρ.size by omega, ite_false] at hρ
    exact h lvl y dv w' hy hl hρ
  · rw [List.getElem?_append_right (by omega)] at hy
    have hlv : lvl = sc.length := by
      rcases Nat.lt_or_ge (lvl - sc.length) 1 with h1 | h1
      · omega
      · rw [List.getElem?_eq_none (by simpa using h1)] at hy; cases hy
    subst hlv
    simp at hy; subst hy
    rw [Equiv.Sim.RMLaw.lookup_add_eq] at hl
    rw [Array.getElem?_push] at hρ
    simp only [hlen, ite_true, Option.some.injEq] at hρ
    cases hl; cases hρ; exact hv

/-- **A slot `none`** (a `void` call's) constrains nothing (`EnvRel.push_none`). -/
theorem WildPairs6.push_none {sc : Equiv.Corr.Scope} {l : local_env} {ρ : Env} {w : Val}
    (hlen : sc.length = ρ.size) (h : WildPairs6 sc l ρ) :
    WildPairs6 (sc ++ [none]) l (ρ.push w) := by
  intro lvl y dv w' hy hl hρ
  by_cases hlt : lvl < sc.length
  · rw [List.getElem?_append_left hlt] at hy
    rw [Array.getElem?_push] at hρ
    simp only [show lvl ≠ ρ.size by omega, ite_false] at hρ
    exact h lvl y dv w' hy hl hρ
  · rw [List.getElem?_append_right (by omega)] at hy
    rcases Nat.lt_or_ge (lvl - sc.length) 1 with h1 | h1
    · have : lvl - sc.length = 0 := by omega
      rw [this] at hy; simp at hy
    · rw [List.getElem?_eq_none (by simpa using h1)] at hy; cases hy

/-- `EnvRel` and the clause give `EnvRel6` at any `wild`. -/
theorem EnvRel6.of_false {wild : Bool} {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} (h : EnvRel ι sc Γ l ρ) (hp : WildPairs6 sc l ρ) :
    EnvRel6 wild ι sc Γ l ρ := by
  cases wild
  · exact h
  · exact ⟨h, hp⟩

/-- `EnvRel6 false` with the clause is `EnvRel6 true` (`true_iff`, read backwards). -/
theorem EnvRel6.weaken {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    (h : EnvRel6 false ι sc Γ l ρ) (hp : WildPairs6 sc l ρ) : EnvRel6 true ι sc Γ l ρ :=
  ⟨h, hp⟩

/-- **`EnvRel.push` at any `wild`**: at `true` the written pair must meet `WildPairV`. -/
theorem EnvRel6.push {wild : Bool} {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {x : local_id} {t : LLVM2Lean.IR.Ty} {dt : dtyp} {v : dvalue} {w : Val}
    (hE : EnvRel6 wild ι sc Γ l ρ) (hx : x ∉ sc.filterMap id) (ht : TyRel dt t)
    (hv : ValRel ι dt v w) (hp : wild = true → WildPairV v w) :
    EnvRel6 wild ι (sc ++ [some x]) (Γ.push t) (Maps.add x v l) (ρ.push w) := by
  cases wild
  · exact Equiv.Sim.Instr.EnvRel.push hE hx ht hv
  · exact ⟨Equiv.Sim.Instr.EnvRel.push hE.1 hx ht hv, hE.2.push hE.1.1 hx (hp rfl)⟩

/-- **`EnvRel.push_none` at any `wild`**. -/
theorem EnvRel6.push_none {wild : Bool} {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {t : LLVM2Lean.IR.Ty} {w : Val} (hE : EnvRel6 wild ι sc Γ l ρ) :
    EnvRel6 wild ι (sc ++ [none]) (Γ.push t) l (ρ.push w) := by
  cases wild
  · exact Equiv.Sim.Instr.EnvRel.push_none hE
  · exact ⟨Equiv.Sim.Instr.EnvRel.push_none hE.1, hE.2.push_none hE.1.1⟩

/-- **`EnvRel6` on a smaller scope of the same length** (a mask is one). -/
theorem EnvRel6.sub {wild : Bool} {ι : PtrMap} {sc sc' : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} (hlen : sc'.length = sc.length)
    (hs : ∀ (lvl : Nat) (x : local_id), sc'[lvl]? = some (some x) → sc[lvl]? = some (some x))
    (hE : EnvRel6 wild ι sc Γ l ρ) : EnvRel6 wild ι sc' Γ l ρ := by
  have hE' : EnvRel ι sc Γ l ρ → EnvRel ι sc' Γ l ρ := fun ⟨h1, h2, h3⟩ =>
    ⟨by rw [hlen, h1], h2, fun lvl x hx => h3 lvl x (hs lvl x hx)⟩
  cases wild
  · exact hE' hE
  · exact ⟨hE' hE.1, hE.2.sub hs⟩

end Equiv.Whole.WildPairsF6

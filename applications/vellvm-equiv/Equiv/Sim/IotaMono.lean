import Equiv.Whole.RelEntry

/-!
# The relations are monotone in the pointer map

A step may extend the pointer map `ι` (an `alloca`, `MemMap.Le`). Everything related
at `ι` must stay related at the extension `ι'`. This file proves that for the value relation and
for the relations built on it:

* `PtrRel.mono`, `ValRel.mono` (with `ValRelFields.mono`, `ValRelElts.mono`);
* `ResultRel.mono`, `ResultRel.Strict.mono`;
* `EnvRel.mono` (`Sim/Instr.lean`), `ArgsRel.mono` (`Whole/RelEntry.lean`);
* `valRel_mono`, `envRel_mono`, `argsRel_mono`: the statements of `RelF3`,
  with the same names and signatures.

`Corr.OpdRel m sc dt e o` has no `ι` parameter (it relates syntax), so it needs no lemma.

`PtrLe ι ι'` (every allocation keeps its block and base) is the `ι` field of `MemMap.Le`
(`MemMap.Le.ptrLe`). The monotonicity is not trivial: `PtrRel.alloc` reads `ι`, and nothing else
in these relations does. The mutation `not_mono_rev` shows that the converse direction fails.
-/

open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.ParamsV (ParamsV)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Bridge

open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues

/-- **`ι'` extends `ι`**: every allocation `ι` maps keeps its block and base in `ι'`. -/
def PtrLe (ι ι' : PtrMap) : Prop := ∀ aid e, ι.blockOf aid = some e → ι'.blockOf aid = some e

theorem PtrLe.refl (ι : PtrMap) : PtrLe ι ι := fun _ _ h => h

theorem PtrLe.trans {ι₁ ι₂ ι₃ : PtrMap} (h₁ : PtrLe ι₁ ι₂) (h₂ : PtrLe ι₂ ι₃) : PtrLe ι₁ ι₃ :=
  fun aid e h => h₂ aid e (h₁ aid e h)

/-- The pointer-map part of an extension of `MemMap`s. -/
theorem MemMap.Le.ptrLe {μ μ' : MemMap} (h : μ.Le μ') : PtrLe μ.ι μ'.ι := h.ι

theorem PtrRel.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {p : VPtr} {q : LLVM2Lean.IR.PPtr}
    (hp : PtrRel ι p q) : PtrRel ι' p q := by
  cases hp with
  | alloc a aid b base hb => exact .alloc a aid b base (h _ _ hb)
  | nullBlock a => exact .nullBlock a
  | noprovNil a r s st => exact .noprovNil a r s st
  | noprovWild a r s st => exact .noprovWild a r s st
  | nullBlockWild a => exact .nullBlockWild a

mutual
theorem ValRel.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {v : dvalue}
    {w : LLVM2Lean.IR.Val} : ValRel ι dt v w → ValRel ι' dt v w
  | .int sz x => .int sz x
  | .float f => .float f
  | .double f => .double f
  | .ptr p q hp => .ptr p q (hp.mono h)
  | .none => .none
  | .poison dt t ht => .poison dt t ht
  | .struct packed dts vs ws hf => .struct packed dts vs ws (ValRelFields.mono h hf)
  | .arr n dt t vs ws ht hl he => .arr n dt t vs ws ht hl (ValRelElts.mono h he)
  | .vec n dt t vs ws ht hl he => .vec n dt t vs ws ht hl (ValRelElts.mono h he)

theorem ValRelFields.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dts : List dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val} : ValRelFields ι dts vs ws → ValRelFields ι' dts vs ws
  | .nil => .nil
  | .cons hv hr => .cons (ValRel.mono h hv) (ValRelFields.mono h hr)

theorem ValRelElts.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {vs : List dvalue}
    {ws : List LLVM2Lean.IR.Val} : ValRelElts ι dt vs ws → ValRelElts ι' dt vs ws
  | .nil dt => .nil dt
  | .cons hv hr => .cons (ValRel.mono h hv) (ValRelElts.mono h hr)
end

end Equiv.Bridge

namespace Equiv.Ops

open Equiv.Bridge (PtrMap PtrLe ValRel VPtr)
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU

theorem ResultRel.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {r : EOU dvalue}
    {x : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Val} : ResultRel ι dt r x → ResultRel ι' dt r x
  | .ub s why => .ub s why
  | .oom s => .oom s
  | .val v w hv => .val v w (hv.mono h)
  | .noClaimV s x => .noClaimV s x
  | .noClaimL r e he => .noClaimL r e he

theorem ResultRel.Strict.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {r : EOU dvalue}
    {x : Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Val} : ResultRel.Strict ι dt r x → ResultRel.Strict ι' dt r x
  | .ub s why => .ub s why
  | .oom s => .oom s
  | .val v w hv => .val v w (hv.mono h)

end Equiv.Ops

namespace Equiv.Sim.IotaMono

open Equiv.Bridge (PtrMap PtrLe ValRel VPtr)
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local Vellvm.Syntax.RawIdMaps
open Equiv.Sim.Instr LLVM2Lean.IR

/-- `EnvRel` at `ι` holds at every extension of `ι`. -/
theorem EnvRel.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} (he : EnvRel ι sc Γ l ρ) :
    EnvRel ι' sc Γ l ρ := by
  obtain ⟨h1, h2, h3⟩ := he
  refine ⟨h1, h2, fun lvl x hx => ?_⟩
  obtain ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv⟩ := h3 lvl x hx
  exact ⟨dv, w, t, hl, hρ, hΓ, dt, ht, hv.mono h⟩

/-- `ArgsRel` at `ι` holds at every extension of `ι`. -/
theorem ArgsRel.mono {ι ι' : PtrMap} (h : PtrLe ι ι') {args : List (dtyp × dvalue)}
    {tys : List LLVM2Lean.IR.Ty} {vs : List Val} (ha : Equiv.Whole.RelEntry.ArgsRel ι args tys vs) :
    Equiv.Whole.RelEntry.ArgsRel ι' args tys vs := by
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨h1, h2, fun j a t v hj ht hv => (h3 j a t v hj ht hv).imp_right (·.mono h)⟩

/-! ## `RelF3`'s statements, by name -/

theorem valRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {v : dvalue} {w : Val}
    (hv : ValRel ι dt v w) : ValRel ι' dt v w := hv.mono h

theorem envRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : rmap dvalue} {ρ : Env} (he : EnvRel ι sc Γ l ρ) : EnvRel ι' sc Γ l ρ := EnvRel.mono h he

theorem argsRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {args : List (dtyp × dvalue)}
    {tys : List Ty} {vs : List Val} (ha : Equiv.Whole.RelEntry.ArgsRel ι args tys vs) :
    Equiv.Whole.RelEntry.ArgsRel ι' args tys vs := ArgsRel.mono h ha

/-! ## Instance and mutation -/

/-- A map with one allocation, `aid 1 ↦ (block 3, base 16)`. -/
def ι1 : PtrMap := PtrMap.ofList [(1, 3, 16)]

/-- Its extension by a second allocation, `aid 2 ↦ (block 4, base 64)`, as an `alloca` makes. -/
def ι2 : PtrMap := PtrMap.ofList [(1, 3, 16), (2, 4, 64)]

theorem ι1_le_ι2 : PtrLe ι1 ι2 := by
  intro aid e h
  simp only [ι1, ι2, PtrMap.ofList, List.find?] at h ⊢
  by_cases h1 : (1 : N) == aid <;> simp_all

/-- The pointer into allocation 1 at offset 4. -/
def p1 : VPtr := ((20 : Z), some [(1 : N)])
def q1 : PPtr := .val ⟨3, BitVec.ofInt 64 ((20 : Z).toInt - (16 : Z).toInt), []⟩

theorem p1_rel_ι1 : ValRel ι1 (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer p1))
    (.ptr q1) := .ptr _ _ (.alloc _ _ _ _ rfl)

/-- **Instance**: a `{ptr, i32}` struct holding `p1`, related at `ι1`, stays related at `ι2`. -/
theorem instance_struct :
    ValRel ι2 (.DTYPE_Struct false [.DTYPE_Base .DTYPE_Pointer, .DTYPE_Base (.DTYPE_I 32)])
      (.DVALUE_Struct false [.DVALUE_Base (.DVALUE_Pointer p1), .DVALUE_Base (.DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 5))])
      (.agg [.ptr q1, .int 32 (.val (Equiv.Bridge.Int.toBV 32 (Vellvm.Numeric.Integers.repr 32 5)))]) :=
  valRel_mono ι1_le_ι2
    (.struct _ _ _ _ (.cons p1_rel_ι1 (.cons (.int 32 _) .nil)))

/-- **Mutation**: the converse fails. `ι1` does not extend `ι2`, and a pointer into allocation 2,
related at `ι2`, is not related at `ι1`. So `PtrLe`'s direction matters, and the lemmas are not
vacuous in it. -/
theorem not_mono_rev : ¬ PtrLe ι2 ι1 ∧
    ValRel ι2 (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer ((64 : Z), some [(2 : N)])))
      (.ptr (.val ⟨4, BitVec.ofInt 64 ((64 : Z).toInt - (64 : Z).toInt), []⟩)) ∧
    ¬ ValRel ι1 (.DTYPE_Base .DTYPE_Pointer) (.DVALUE_Base (.DVALUE_Pointer ((64 : Z), some [(2 : N)])))
      (.ptr (.val ⟨4, BitVec.ofInt 64 ((64 : Z).toInt - (64 : Z).toInt), []⟩)) := by
  refine ⟨fun h => ?_, .ptr _ _ (.alloc _ _ _ _ rfl), fun h => ?_⟩
  · have := h 2 (4, 64) rfl
    simp [ι1, PtrMap.ofList] at this
  · cases h with
    | ptr _ _ hp =>
      have := Equiv.Bridge.ptrRel?_complete hp
      simp [Equiv.Bridge.ptrRel?, ι1, PtrMap.ofList] at this
      exact absurd this (by decide)

end Equiv.Sim.IotaMono

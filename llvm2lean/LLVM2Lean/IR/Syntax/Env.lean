import LLVM2Lean.IR.Syntax.Ast
import LLVM2Lean.IR.Value.Dyn

/-!
# Dominator-scoped environments (docs: reading a module, "Dominator-scoped environments")

A block runs in an environment `ρ : Env`, a stack addressed by de Bruijn **levels**:

1. the values its dominator-tree ancestors defined (the `inherit`ed prefix, outermost first),
2. its own parameters (landing-pad payload, then phis),
3. its own instruction results, pushed as they are computed.

Pushing never shifts an existing level, so an operand `Opd.loc lvl` keeps its meaning while the
block runs. A jump keeps the target's inherited prefix and pushes the values it carries
(`Env.jump`); since all of them are read before the jump, phis are parallel by construction
(docs: reading a module, "Phis as block parameters").

The static mirror is a typing context `Γ : Ctx` (one `Ty` per level); `Env.Typed Γ ρ` says that
`ρ` has exactly the shape `Γ` declares. It is the invariant of the checker's soundness theorem
(docs: reading a module, "The checker is sound"): `IR.Syntax.Sound` proves that every checked edge
maps a typed environment to a typed one.
-/

namespace LLVM2Lean.IR
open FVM

/-- The dynamic environment of a block: one value per level. -/
abbrev Env := Array Val

/-- The static typing context of a block: one type per level. -/
abbrev Ctx := Array Ty

/-- Reading a prefix of an array: the normal form used for the inherited part of a scope. -/
theorem _root_.Array.getElem?_take_eq {α : Type _} (ρ : Array α) (k lvl : Nat) :
    (ρ.take k)[lvl]? = if lvl < k then ρ[lvl]? else none := by
  rw [Array.take_eq_extract, Array.getElem?_extract]
  by_cases h1 : lvl < k <;> by_cases h2 : lvl < ρ.size <;> simp [h1, h2] <;> try omega
  all_goals first | (rw [Array.getElem?_eq_none]; omega) | skip

namespace Env

/-! Lookup is `ρ[lvl]?`. `Env` is an `abbrev`, so the results of `Array` operations are `Env`s
and every `Array` lemma applies; the lemmas below state the normal forms in this vocabulary. -/

/-- Pushing never shifts a level: the normal form of a read after an instruction result. -/
@[simp] theorem getElem?_push (ρ : Env) (v : Val) (lvl : Nat) :
    (ρ.push v)[lvl]? = if lvl = ρ.size then some v else ρ[lvl]? :=
  Array.getElem?_push

theorem getElem?_push_lt {ρ : Env} {lvl : Nat} (v : Val) (h : lvl < ρ.size) :
    (ρ.push v)[lvl]? = ρ[lvl]? :=
  Array.getElem?_push_lt h ▸ (Array.getElem?_eq_getElem h).symm

theorem getElem?_push_size (ρ : Env) (v : Val) : (ρ.push v)[ρ.size]? = some v :=
  Array.getElem?_push_size

/-- The environment a jump enters: the first `inherit` levels of the source environment (the
target's dominator scope), then the values the edge pushes (landing-pad payload, phi values),
all read in the source scope before the jump. -/
def jump (ρ : Env) (inherit : Nat) (vs : List Val) : Env := ρ.take inherit ++ vs.toArray

@[simp] theorem size_jump (ρ : Env) (k : Nat) (vs : List Val) :
    (jump ρ k vs).size = min k ρ.size + vs.length := by
  simp [jump]

/-- A read after a jump: inherited levels read the source, the others the pushed values. -/
@[simp] theorem getElem?_jump (ρ : Env) (k : Nat) (vs : List Val) (lvl : Nat) :
    (jump ρ k vs)[lvl]? =
      if lvl < min k ρ.size then ρ[lvl]? else vs[lvl - min k ρ.size]? := by
  rw [jump, Array.getElem?_append, Array.getElem?_take_eq, Array.take_eq_extract,
    Array.size_extract, Nat.sub_zero]
  by_cases h : lvl < min k ρ.size
  · simp only [h, ↓reduceIte, show lvl < k by omega]
  · simp only [h, ↓reduceIte, List.getElem?_toArray]

/-- The jump environment as the manual describes it, the source's first `inherit` values with the
arguments pushed: `(ρ.take inherit).push v₁ … .push vₙ` (docs: reading a module,
"Dominator-scoped environments"). -/
theorem jump_eq_foldl (ρ : Env) (k : Nat) (vs : List Val) :
    jump ρ k vs = vs.foldl Array.push (ρ.take k) := by
  simp [jump]

/-- A source scope that extends the target's inherited prefix `ρ` is cut back to it: the back
edge of a loop keeps the loop-invariant prefix and replaces the rest (docs: reading a module,
"Dominator-scoped environments"). -/
@[simp] theorem jump_append (ρ σ : Env) (vs : List Val) :
    jump (ρ ++ σ) ρ.size vs = ρ ++ vs.toArray := by
  simp [jump]

/-- The jump from a target's immediate dominator, at the end of its scope, only appends. -/
theorem jump_size (ρ : Env) (vs : List Val) : jump ρ ρ.size vs = ρ ++ vs.toArray := by
  simp [jump]

end Env

/-! ## Typed environments

Value typing is the value layer's `Val.hasTy` (`IR.Value.Dyn`): FP values are their bits, a `void`
slot holds `Val.unit`. -/

namespace Env

/-- `ρ` has the shape `Γ` declares: one value per level, each of its declared type. -/
def Typed (Γ : Ctx) (ρ : Env) : Prop :=
  ρ.size = Γ.size ∧ ∀ (lvl : Nat) (v : Val) (t : Ty), ρ[lvl]? = some v → Γ[lvl]? = some t →
    v.hasTy t = true

theorem Typed.size {Γ : Ctx} {ρ : Env} (h : Typed Γ ρ) : ρ.size = Γ.size := h.1

theorem Typed.empty : Typed #[] #[] := ⟨rfl, by simp⟩

/-- A read of a level in scope succeeds, with a value of the declared type. -/
theorem Typed.getElem? {Γ : Ctx} {ρ : Env} {lvl : Nat} {t : Ty} (h : Typed Γ ρ)
    (ht : Γ[lvl]? = some t) : ∃ v, ρ[lvl]? = some v ∧ v.hasTy t = true := by
  have hl : lvl < ρ.size := by
    rw [h.size]; exact (Array.getElem?_eq_some_iff.mp ht).1
  exact ⟨ρ[lvl], Array.getElem?_eq_getElem hl, h.2 lvl _ t (Array.getElem?_eq_getElem hl) ht⟩

theorem Typed.append {Γ Δ : Ctx} {ρ σ : Env} (h : Typed Γ ρ) (h' : Typed Δ σ) :
    Typed (Γ ++ Δ) (ρ ++ σ) := by
  refine ⟨by simp [h.size, h'.size], fun lvl v t hv ht => ?_⟩
  rw [Array.getElem?_append, h.size] at hv
  rw [Array.getElem?_append] at ht
  by_cases hlt : lvl < Γ.size
  · simp only [hlt, ↓reduceIte] at hv ht; exact h.2 _ _ _ hv ht
  · simp only [hlt, ↓reduceIte] at hv ht; exact h'.2 _ _ _ hv ht

theorem Typed.push {Γ : Ctx} {ρ : Env} {v : Val} {t : Ty} (h : Typed Γ ρ)
    (hv : v.hasTy t = true) : Typed (Γ.push t) (ρ.push v) := by
  rw [← Array.append_singleton, ← Array.append_singleton]
  exact h.append ⟨rfl, fun lvl v' t' h1 h2 => by
    match lvl with
    | 0 => simp at h1 h2; subst h1 h2; exact hv
    | _ + 1 => simp at h1⟩

theorem Typed.take {Γ : Ctx} {ρ : Env} (h : Typed Γ ρ) (k : Nat) :
    Typed (Γ.take k) (ρ.take k) := by
  refine ⟨by simp [h.size], fun lvl v t hv ht => ?_⟩
  rw [Array.getElem?_take_eq] at hv ht
  by_cases hk : lvl < k
  · simp only [hk, ↓reduceIte] at hv ht; exact h.2 _ _ _ hv ht
  · simp only [hk, ↓reduceIte] at hv; cases hv

/-- **Jumps preserve typing**: a typed source environment, cut to the target's inherited
context, followed by values of the target's parameter types, is typed by the target's context. -/
theorem Typed.jump {Γ : Ctx} {ρ : Env} {k : Nat} {ps : List Ty} {vs : List Val}
    (h : Typed Γ ρ) (hvs : Typed ps.toArray vs.toArray) :
    Typed (Γ.take k ++ ps.toArray) (jump ρ k vs) :=
  (h.take k).append hvs

end Env

end LLVM2Lean.IR

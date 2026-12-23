import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Progress.Violation
import LLVM2Lean.IR.Progress.AliasMd

/-!
# Kit: start states, oracles and step-sequence glue for the F5 progress proofs

The machine steps of a Clang module are computed by the kernel (`rfl`) on a symbolic state, as in
`LLVM2Lean/Tests/IR/Progress/Puts.lean`, which needs two things of the state:

* **A literal block table.** `main(argc, argv)` checks `argv`'s `noundef` at entry
  (`checkAttrs`), which reads the pointer's address (`ValMd.applyLeaf`, `PPtr.addr?`): a block
  table that is a variable blocks it. `memAt` has six blocks of arbitrary metadata (the null block,
  the module's three functions and declarations, the two blocks of llubi's `argv`), every other
  field of the memory arbitrary.
* **A literal environment answer.** `putchar` writes through `Libc.writeOrFail`, whose branch is
  `o.env n % 2 = 0`, which the kernel does not reduce for a variable answer. `orc0 oi` answers `0`
  to every environment question (every write succeeds, llubi's `det`) and leaves the internal
  choices `oi` arbitrary. Every theorem of `LLVM2Lean/Tests/CaseStudies/F5` that crosses a `putchar` call is stated
  at these oracles; a statement at every oracle needs a `putchar` step lemma that rewrites the
  parity.
-/

namespace CaseStudies.Kit.Progress

open LLVM2Lean FVM LLVM2Lean.IR

/-- The oracles that answer `0` to every environment question (writes succeed) and `oi` to the
internal ones. -/
abbrev orc0 (oi : Oracle) : Orc := ⟨oi, fun _ => 0⟩

/-- A memory whose block table has six blocks. -/
abbrev memAt (b0 b1 b2 b3 b4 b5 : BlockMeta) (C : Mem.Contents)
    (F : List Frame) (u pk mk : Nat) : Mem :=
  { blocks := #[b0, b1, b2, b3, b4, b5], contents := C, frames := F, used := u, peak := pk,
    mark := mk }

/-- A start state: memory `Mm`, no active function and no activation; every other field
arbitrary. -/
abbrev stAt (Mm : Mem) (tk : Ticks) (A : Addrs) (eh : List Ptr) (ae : ExitState) (na : Nat)
    (tg : Bool) (hd : List (BlockId × List Root)) : St :=
  { mem := Mm, ticks := tk, addrs := A, eh := eh, active := [], acts := [], atexit := ae,
    nextAct := na, tagged := tg, envHeld := hd }

/-- The call of `main` (function `f`) as llubi makes it: `argc = 1`, `argv` a pointer into block
5. -/
abbrev mainCall (f : FnId) (off : BitVec 64) : CallTarget :=
  { code := .fn f, args := [.int 32 (.val 1), .ptr (.val ⟨5, off, []⟩)], argTys := [.int 32, .ptr] }

section
variable {E S R : Type} {st : TStep E S R}

/-- A configuration from which the run reaches a diverging one diverges. -/
theorem TStep.Star.diverges {x y : S} {t : List E} (h : TStep.Star st x t y)
    (hd : TStep.Diverges st y) : TStep.Diverges st x := by
  induction h with
  | refl => exact hd
  | next s s' s'' es t hs _ ih => exact TStep.Diverges.next (st := st) s s' es hs (ih hd)

/-- A silent divergence is a divergence. -/
theorem TStep.SilentForever.diverges {x : S} (h : TStep.SilentForever st x) : TStep.Diverges st x := by
  refine TStep.Diverges.coinduct st (fun s => TStep.SilentForever st s) ?_ x h
  intro s hs
  cases hs with
  | next _ s' h₁ h₂ => exact ⟨s', [], h₁, h₂⟩

/-- A run from `a`, whose step is known, stays at `a` or runs on from its successor. -/
theorem TStep.star_cases_step {a a' x : S} {es t : List E} (ha : st a = (es, .inl a'))
    (h : TStep.Star st a t x) : x = a ∨ ∃ t', TStep.Star st a' t' x := by
  cases h with
  | refl => exact .inl rfl
  | next _ s' _ es' t' hs h' => rw [ha] at hs; cases hs; exact .inr ⟨_, h'⟩

/-- A run from `x₀`, whose first `n` silent steps reach `y`, is on that prefix or runs on from
`y`. -/
theorem TStep.star_cases_silent {dep : S → Nat} : ∀ {n : Nat} {x₀ y x : S} {t : List E},
    TStep.silentAbove? st dep 0 n x₀ = some y → TStep.Star st x₀ t x →
      (∃ i < n, TStep.silentAbove? st dep 0 i x₀ = some x) ∨ ∃ t', TStep.Star st y t' x
  | 0, x₀, y, x, t, h, hs => by cases h; exact .inr ⟨t, hs⟩
  | n + 1, x₀, y, x, t, h, hs => by
    obtain ⟨x₁, h₁, -, h'⟩ := TStep.silentAbove?_succ.mp h
    rcases TStep.star_cases_step h₁ hs with rfl | ⟨t', hs'⟩
    · exact .inl ⟨0, by omega, rfl⟩
    · rcases TStep.star_cases_silent h' hs' with ⟨i, hi, hx⟩ | hr
      · exact .inl ⟨i + 1, by omega, TStep.silentAbove?_succ.mpr ⟨x₁, h₁, Nat.zero_le _, hx⟩⟩
      · exact .inr hr

theorem TStep.star_self_loop_aux {y : S} (hy : st y = ([], .inl y)) {a x : S} {t : List E}
    (h : TStep.Star st a t x) : a = y → x = y := by
  induction h with
  | refl => exact id
  | next s s' s'' es t hs _ ih => intro ha; subst ha; rw [hy] at hs; cases hs; exact ih rfl

/-- A silent self-loop is all its runs reach. -/
theorem TStep.star_self_loop {y x : S} {t : List E} (hy : st y = ([], .inl y))
    (h : TStep.Star st y t x) : x = y :=
  TStep.star_self_loop_aux hy h rfl

/-- `P` holds of the first `n` configurations of the silent run from `s` (as far as it is
silent), checked by evaluation. -/
def allAlong (st : TStep E S R) (P : S → Bool) : Nat → S → Bool
  | 0, _ => true
  | n + 1, s => P s && match st s with
    | ([], .inl s') => allAlong st P n s'
    | _ => true

theorem allAlong_spec {dep : S → Nat} {P : S → Bool} : ∀ {n i : Nat} {x₀ x : S},
    allAlong st P n x₀ = true → i < n → TStep.silentAbove? st dep 0 i x₀ = some x → P x = true
  | 0, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, x₀, x, h, _, hx => by
    cases hx; simp only [allAlong, Bool.and_eq_true] at h; exact h.1
  | n + 1, i + 1, x₀, x, h, hi, hx => by
    obtain ⟨x₁, h₁, -, h'⟩ := TStep.silentAbove?_succ.mp hx
    simp only [allAlong, h₁, Bool.and_eq_true] at h
    exact allAlong_spec h.2 (by omega) h'

end

end CaseStudies.Kit.Progress

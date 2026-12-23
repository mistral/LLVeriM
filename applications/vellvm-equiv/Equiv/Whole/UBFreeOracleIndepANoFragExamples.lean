import Equiv.Whole.UBFreeOracleIndepANoFrag
import Equiv.Sim.NoFrag4MemExamples

/-!
# Rule 6 for `NoFragAt`

Instances and a mutation of `UBFreeOracleIndepANoFrag.NoFragAt A mm`, i.e.
`NoFragReach` (`UBFreeOracleIndepAStepMemAcc.lean`), "no byte outside the argv blocks `A` is
a pointer fragment", on the real zero-oracle `mainSetupL` run of `argc_f4.ll`
(`NoFrag4MemExamples.sA`, `LocalsLive4Examples.argcRun`). At that state, blocks are: 1 `@g`
(4 bytes), 4 the `argv` string, 5 the `argv` array (`setup_memJ`'s `A` is these two blocks), and
every fragment byte is in block 5.

The statements are for every `A ∋ 5`, which includes the run's argv blocks.

* **Instances (reached)**: `noFragAt_sA` at `main`'s entry (`mainSetupL`'s state); then along the
  F4 steps of `NoFrag4MemExamples`: `noFragAt_malloc` (`%p = malloc(16)`, block 6),
  `noFragAt_memset` (`memset(%p, 0, 16)`), `noFragAt_memcpy` (`memcpy(%p, @g, 4)`) and
  `noFragAt_free` (`free(%p)`). The post-set-up memories are built by the `okOf`-checked operations
  of that file: a reached prefix (the set-up), then constructed F4 steps on it.
* **Mutation (the F4 store premise is needed)**: `not_noFragAt_storePtr`. From the `malloc` state,
  `store ptr @g, ptr %p` (a *pointer* value; `memTyL .ptr = false`, so the store is outside F4's
  `memTyL`/`store_noPtr`) succeeds and writes `@g`'s fragments into block 6. `NoFragAt A` held
  before and fails afterwards for every `A` that does not contain 6, e.g. `[4, 5]`.
  `@g`'s own block 1 cannot be the target: it has 4 bytes, so an 8-byte pointer store into it is UB
  (`storePtr_g_ub`). The malloc block is the smallest non-argv block on this run that holds a
  pointer.
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepANoFrag
open Equiv.Sim.NoFrag4MemExamples
open Equiv.Sim.LocalsLive4Examples (fragsIn fragsIn_sound)

set_option autoImplicit false

/-- `NoFragAt A mm` for any `A ∋ b` from a decided `fragsIn mm b`. -/
theorem noFragAt_of_fragsIn {mm : Mem} {b : BlockId} (h : fragsIn mm b = true) {A : List BlockId}
    (hb : b ∈ A) : NoFragAt A mm := by
  intro b' hb' o
  cases e : mm.byteAt b' o with
  | frag q j as => exact absurd (fragsIn_sound h e ▸ hb) hb'
  | _ => trivial

/-- **Instance** at `main`'s entry of the argc run. -/
theorem noFragAt_sA {A : List BlockId} (h5 : 5 ∈ A) : NoFragAt A sA.mem :=
  noFragAt_of_fragsIn (by decide +kernel) h5

/-- **Instance** after `%p = malloc(16)`. -/
theorem noFragAt_malloc {A : List BlockId} (h5 : 5 ∈ A) : NoFragAt A s1.mem :=
  noFragAt_of_fragsIn (by decide +kernel) h5

/-- **Instance** after `memset(%p, 0, 16)`. -/
theorem noFragAt_memset {A : List BlockId} (h5 : 5 ∈ A) : NoFragAt A s2.mem :=
  noFragAt_of_fragsIn (by decide +kernel) h5

/-- **Instance** after `memcpy(%p, @g, 4)`. -/
theorem noFragAt_memcpy {A : List BlockId} (h5 : 5 ∈ A) : NoFragAt A s3.mem :=
  noFragAt_of_fragsIn (by decide +kernel) h5

/-- **Instance** after `free(%p)`. -/
theorem noFragAt_free {A : List BlockId} (h5 : 5 ∈ A) : NoFragAt A m4 :=
  noFragAt_of_fragsIn (by decide +kernel) h5

/-! ## Mutation: a pointer store -/

/-- The store's type is outside F4's memory types. -/
theorem memTyL_ptr : Equiv.Corr.memTyL (.ptr) = false := rfl

/-- `@g` (block 1, 4 bytes) cannot take an 8-byte pointer: the store is UB. -/
theorem storePtr_g_ub : (match sA.mem.store (.ptr) (.val g1) (.ptr (.val g1)) 8 with
    | .error (.ub _) => true | _ => false) = true := by decide +kernel

/-- `store ptr @g, ptr %p, align 8` from the `malloc` state. -/
def m1p : Mem := okOf (s1.mem.store (.ptr) (.val q6) (.ptr (.val g1)) 8) Mem.empty

theorem storePtr_ok : s1.mem.store (.ptr) (.val q6) (.ptr (.val g1)) 8 = .ok m1p :=
  okOf_eq _ (by decide +kernel)

/-- **Mutation**: `NoFragAt A` holds before the pointer store and fails after it, for every `A`
with `5 ∈ A` and `6 ∉ A` (the run's argv blocks `[4, 5]` among them): byte 0 of block 6 is a
fragment of `@g`'s address. -/
theorem not_noFragAt_storePtr {A : List BlockId} (h5 : 5 ∈ A) (h6 : (6 : BlockId) ∉ A) :
    NoFragAt A s1.mem ∧ s1.mem.store (.ptr) (.val q6) (.ptr (.val g1)) 8 = .ok m1p ∧
      ¬ NoFragAt A m1p := by
  refine ⟨noFragAt_malloc h5, storePtr_ok, fun h => ?_⟩
  have hb : (match m1p.byteAt 6 0 with | .frag .. => true | _ => false) = true := by
    decide +kernel
  have := h 6 h6 0
  revert hb this
  cases m1p.byteAt 6 0 <;> simp [NotFrag]

/-- The mutation at the run's argv blocks. -/
example : ¬ NoFragAt [4, 5] m1p := (not_noFragAt_storePtr (by decide) (by decide)).2.2

end Equiv.Whole.UBFreeOracleIndepANoFragExamples

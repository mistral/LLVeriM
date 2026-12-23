import Equiv.Whole.UBFreeOracleIndepAStepMemAcc
import Equiv.Whole.UBFreeOracleIndepAReachResume

/-!
# `NoFragReach` by induction on `ReachL`

This gives `UBFreeOracleIndepAStepMem.NoFragReach`
(`UBFreeOracleIndepAStepMemAcc.lean`),
the premise of `memAccReach_of`: at every reached configuration of a run in `invOwn4_stmt`'s setting,
no byte outside the argv blocks `A` is a pointer fragment. `A` is fixed for the run by
`ArgvBlocks m f args A`. The Prop is imported, not restated.

The proof is the same induction on `ReachL` as `UBFreeOracleIndepAReach.invOwn4_of_reach`, with
`NoFragAt A` in place of `InvOwn4`: one statement per machine transition.

| machine state | operation | case statement |
|---|---|---|
| set-up | `mainSetupG m f args` from `St.init` | `NoFragStartCase` (proved: `ArgvBlocks`' `MemJ4.noFrag`) |
| `.call c st` | `init {} m c` | `NoFragInitCase` |
| `.exec (.fn fr) st` | `fnStep {} m fr` | `NoFragFnStepCase` |
| `.exec (.env e) st` | `envStep {} m e` | `NoFragEnvStepCase` |
| `.ret r (.fn fr :: st)` | `fnResume m fr r` | `NoFragFnResumeCase` |
| `.ret r (.env e :: st)` | `EnvFrame.resume e r` | `NoFragEnvResumeCase` |

Each case is stated at a reached configuration (so a proof of a case may use `WfReach`,
`invOwn4_stmt` or any other reach invariant) where `NoFragAt A` holds, and asks `NoFragAt A` of
the configuration the machine continues with.

* `noFragReach_of_cases`: the five step cases give `NoFragReach` (the start case is proved).
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFrag

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepB
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepAStepMem

set_option autoImplicit false

/-- **No pointer fragment outside `A`** in the memory `mm`: `MemJ4`'s `noFrag` field. -/
def NoFragAt (A : List BlockId) (mm : Mem) : Prop :=
  ∀ b, b ∉ A → ∀ k, NotFrag (mm.byteAt b k)

/-! ## The cases -/

/-- **The set-up**: `mainSetupG`'s memory has no fragment outside `A`. -/
def NoFragStartCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) → NoFragAt A s.mem

/-- **A call starts** (`init`). -/
def NoFragInitCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ c st s, ReachL m f args o (.call c st, s) → NoFragAt A s.mem →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        NoFragAt A s'.mem

/-- **A defined function's frame steps** (`fnStep`). -/
def NoFragFnStepCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → NoFragAt A s.mem →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        NoFragAt A s'.mem

/-- **An environment frame steps** (`envStep`). -/
def NoFragEnvStepCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → NoFragAt A s.mem →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        NoFragAt A s'.mem

/-- **A result comes back to a defined function's frame** (`fnResume`). -/
def NoFragFnResumeCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) → NoFragAt A s.mem →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        NoFragAt A s'.mem

/-- **A result comes back to an environment frame** (`EnvFrame.resume`). -/
def NoFragEnvResumeCase : Prop :=
  ∀ m f args o (A : List BlockId), InSetting m f args o → ArgvBlocks m f args A →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) → NoFragAt A s.mem →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        NoFragAt A s'.mem

/-! ## The start case -/

/-- **The set-up case holds**: it is `ArgvBlocks`' `MemJ4.noFrag`. -/
theorem noFragStartCase : NoFragStartCase :=
  fun _ _ _ o _ _ hB l c s h => ((hB o l c s h).1).noFrag

/-! ## The assembly -/

/-- **`NoFragReach`, assembled**: the five step cases give it, by induction on `ReachL`. -/
theorem noFragReach_of_cases (hI : NoFragInitCase) (hF : NoFragFnStepCase)
    (hE : NoFragEnvStepCase) (hR : NoFragFnResumeCase) (hER : NoFragEnvResumeCase) :
    NoFragReach := by
  intro m f args o A hC hB x hx
  suffices h : NoFragAt A x.2.mem from h
  induction hx with
  | start h => exact noFragStartCase m f args o A hC hB _ _ _ h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, -⟩ := run_map_ok h
      exact hI m f args o A hC hB cc st s hx ih l fr s' h1
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      exact hF m f args o A hC hB fr st s hx ih l y s' h1
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      exact hE m f args o A hC hB e st s hx ih l y s' h1
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      exact hR m f args o A hC hB r fr st s hx ih l y s' h1
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      exact hER m f args o A hC hB r e st s hx ih l y s' h1

end Equiv.Whole.UBFreeOracleIndepANoFrag

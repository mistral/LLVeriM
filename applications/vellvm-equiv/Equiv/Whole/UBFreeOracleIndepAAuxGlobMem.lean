import Equiv.Whole.UBFreeOracleIndepAAuxGlob

/-!
# `GlobMemStep` from five per-primitive cases

`GlobMemStep` (`UBFreeOracleIndepAAuxGlob`) asks that one continuing `machineT` step, at a
configuration `ReachL` reaches with a well-formed memory, keep every block that is live and owned
by no frame (`MemGlobKeep`). A continuing step is one frame operation (`machineT_inl`,
`run_map_ok`), so the statement splits along the machine state's five continuing shapes, as
`UBFreeOracleIndepAReach.invOwn4_of_reach` splits `invOwn4_stmt`:

| machine state            | operation          | case Prop            |
|--------------------------|--------------------|----------------------|
| `.call c st`             | `init`             | `GlobInitCase`       |
| `.exec (.fn fr) st`      | `fnStep`           | `GlobFnStepCase`     |
| `.exec (.env e) st`      | `envStep`          | `GlobEnvStepCase`    |
| `.ret r (.fn fr :: st)`  | `fnResume`         | `GlobFnResumeCase`   |
| `.ret r (.env e :: st)`  | `EnvFrame.resume`  | `GlobEnvResumeCase`  |
| `.ret r []`              | halts              | (no continuing step) |

Each case Prop is the restriction of `GlobMemStep` to its shape, stated over the operation's
returned run (any result), with the same premises: `InSetting`, `ReachL` of the configuration and
`Mem.Wf` of its memory. `globMemStep_of` assembles them, and `globMemStep_iff_cases` shows the
split loses nothing: `execK`/`retK` always continue, so each case is a consequence of
`GlobMemStep` (`cases_of_globMemStep`, through `machineT_of_mstep`).

The per-memory-operation facts (`free`, `lifetime`, `alloca`, `malloc`, `pushFrame`, `popFrame`,
`endAll`, and the `MemKeeps` bridge) are in `UBFreeOracleIndepAAuxGlobLeaves`; lifting them through each
operation's run is the per-arm work that discharges the five cases.

**Status:** `globMemStep_of` and `globMemStep_iff_cases` are proved, with no `sorry`; the five case
Props are named hypotheses.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach

set_option autoImplicit false

/-! ## The cases -/

/-- **A call starts** (`init`) and keeps the globals' blocks. -/
def GlobInitCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ c st s, ReachL m f args o (.call c st, s) → s.mem.Wf →
      ∀ l fr s', (haveI : Who := Who.main; (init {} m c : M CallFrame)).run o s = .ret l (.ok fr, s') →
        MemGlobKeep s.mem s'.mem

/-- **A defined function's frame steps** (`fnStep`) and keeps the globals' blocks. -/
def GlobFnStepCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → s.mem.Wf →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        MemGlobKeep s.mem s'.mem

/-- **An environment frame steps** (`envStep`) and keeps the globals' blocks. -/
def GlobEnvStepCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ e st s, ReachL m f args o (.exec (.env e) st, s) → s.mem.Wf →
      ∀ l y s', (haveI : Who := Who.main; (envStep {} m e : M StepRes)).run o s = .ret l (.ok y, s') →
        MemGlobKeep s.mem s'.mem

/-- **A result comes back to a defined function's frame** (`fnResume`) and the globals' blocks are
kept. -/
def GlobFnResumeCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) → s.mem.Wf →
      ∀ l y s', (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        MemGlobKeep s.mem s'.mem

/-- **A result comes back to an environment frame** (`EnvFrame.resume`) and the globals' blocks are
kept. -/
def GlobEnvResumeCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r e st s, ReachL m f args o (.ret r (.env e :: st), s) → s.mem.Wf →
      ∀ l y s', (haveI : Who := Who.main; (EnvFrame.resume e r : M (CallFrame ⊕ Ret))).run o s =
          .ret l (.ok y, s') →
        MemGlobKeep s.mem s'.mem

/-! ## Assembly -/

/-- **`GlobMemStep` from the five cases**: a continuing step is the returned run of the frame
operation of its machine state (`machineT_inl`, `run_map_ok`); `.ret r []` halts. -/
theorem globMemStep_of (hI : GlobInitCase) (hF : GlobFnStepCase) (hE : GlobEnvStepCase)
    (hR : GlobFnResumeCase) (hER : GlobEnvResumeCase) : GlobMemStep := by
  intro m f args o hC x x' l hx hw hm
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h hw ⊢
  match c, hx, h with
  | .call cc st, hx, h =>
    obtain ⟨fr, h1, -⟩ := run_map_ok h
    exact hI m f args o hC cc st s hx hw l fr s' h1
  | .exec (.fn fr) st, hx, h =>
    obtain ⟨y, h1, -⟩ := run_map_ok h
    exact hF m f args o hC fr st s hx hw l y s' h1
  | .exec (.env e) st, hx, h =>
    obtain ⟨y, h1, -⟩ := run_map_ok h
    exact hE m f args o hC e st s hx hw l y s' h1
  | .ret r [], hx, h =>
    simp [mstep, SemM.run_pure] at h
  | .ret r (.fn fr :: st), hx, h =>
    obtain ⟨y, h1, -⟩ := run_map_ok h
    exact hR m f args o hC r fr st s hx hw l y s' h1
  | .ret r (.env e :: st), hx, h =>
    obtain ⟨y, h1, -⟩ := run_map_ok h
    exact hER m f args o hC r e st s hx hw l y s' h1

/-! ## The split loses nothing -/

/-- **The five cases are consequences of `GlobMemStep`**: the machine's transitions `execK` and
`retK` always continue (`.inl`), so every returned run of a frame operation is a continuing
`machineT` step (`machineT_of_mstep`, `run_map_of_ok`), and the split of `globMemStep_of` is
lossless. -/
theorem cases_of_globMemStep (h : GlobMemStep) :
    GlobInitCase ∧ GlobFnStepCase ∧ GlobEnvStepCase ∧ GlobFnResumeCase ∧ GlobEnvResumeCase := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m f args o hC c st s hx hw l fr s' h1
    exact h m f args o hC _ (.exec fr st, s') l hx hw (machineT_of_mstep (run_map_of_ok _ h1))
  · intro m f args o hC fr st s hx hw l y s' h1
    have h1' := run_map_of_ok (FVM.execK st) h1
    cases hk : FVM.execK (C := CallTarget) st y with
    | inl x' =>
      rw [hk] at h1'
      exact h m f args o hC _ (x', s') l hx hw (machineT_of_mstep (c := .exec (.fn fr) st) h1')
    | inr r => rcases y with _ | _ | ⟨_, _⟩ <;> simp [FVM.execK] at hk
  · intro m f args o hC e st s hx hw l y s' h1
    have h1' := run_map_of_ok (FVM.execK st) h1
    cases hk : FVM.execK (C := CallTarget) st y with
    | inl x' =>
      rw [hk] at h1'
      exact h m f args o hC _ (x', s') l hx hw (machineT_of_mstep (c := .exec (.env e) st) h1')
    | inr r => rcases y with _ | _ | ⟨_, _⟩ <;> simp [FVM.execK] at hk
  · intro m f args o hC r fr st s hx hw l y s' h1
    have h1' := run_map_of_ok (FVM.retK (C := CallTarget) st) h1
    cases hk : FVM.retK (C := CallTarget) st y with
    | inl x' =>
      rw [hk] at h1'
      exact h m f args o hC _ (x', s') l hx hw
        (machineT_of_mstep (c := .ret r (.fn fr :: st)) h1')
    | inr r' => rcases y with _ | _ <;> simp [FVM.retK] at hk
  · intro m f args o hC r e st s hx hw l y s' h1
    have h1' := run_map_of_ok (FVM.retK (C := CallTarget) st) h1
    cases hk : FVM.retK (C := CallTarget) st y with
    | inl x' =>
      rw [hk] at h1'
      exact h m f args o hC _ (x', s') l hx hw
        (machineT_of_mstep (c := .ret r (.env e :: st)) h1')
    | inr r' => rcases y with _ | _ <;> simp [FVM.retK] at hk

/-- `GlobMemStep` is exactly the five cases. -/
theorem globMemStep_iff_cases :
    GlobMemStep ↔
      GlobInitCase ∧ GlobFnStepCase ∧ GlobEnvStepCase ∧ GlobFnResumeCase ∧ GlobEnvResumeCase :=
  ⟨cases_of_globMemStep, fun ⟨hI, hF, hE, hR, hER⟩ => globMemStep_of hI hF hE hR hER⟩

end Equiv.Whole.UBFreeOracleIndepAAux

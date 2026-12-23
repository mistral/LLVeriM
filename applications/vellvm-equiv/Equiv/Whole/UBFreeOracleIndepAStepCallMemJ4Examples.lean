import Equiv.Whole.UBFreeOracleIndepAStepCallMemJ4

/-!
# `EnvArgsAvoidReach`'s argument clause

`EnvArgsAvoidReach` asks every argument of a reached environment frame to be `VAvoid A`, with no
`argv` exemption. With argv blocks `A = [3, 4]` (`argvSetupL`'s string and array blocks after a
module whose `initModule` made blocks 0 to 2):

* Instance: a `puts` frame whose argument is a pointer to a global's block 1 (a string constant)
  satisfies the clause (`args_ok`).
* Mutations: the same frame passed `argv` itself (a pointer to block 4) does not (`args_argv`), and
  neither does a pointer without provenance (`args_noprov`).
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepCallMemJ4Examples
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.UBFreeOracleIndepB
set_option autoImplicit false

/-- The argv blocks of the example. -/
def A : List BlockId := [3, 4]

/-- The argument clause of `EnvArgsAvoidReach` at an environment frame. -/
def ArgsAvoid (e : EnvFrame) : Prop := ∀ v ∈ e.args, VAvoid A v

/-- A `puts` frame (declaration 0) with argument `v`. -/
def putsWith (v : Val) : EnvFrame := { decl := 0, args := [v] }

theorem args_ok : ArgsAvoid (putsWith (.ptr (.val ⟨1, 0, []⟩))) := by
  intro v hv
  simp only [putsWith, List.mem_singleton] at hv
  subst hv
  exact .ptr _ (PAvoid.val (by decide))

theorem args_argv : ¬ ArgsAvoid (putsWith (.ptr (.val ⟨4, 0, []⟩))) := by
  intro h
  have := h _ (List.mem_singleton.mpr rfl)
  cases this with
  | ptr _ hp => exact hp.1 _ rfl (by decide)

theorem args_noprov : ¬ ArgsAvoid (putsWith (.ptr (.noprov 0 none false none))) := by
  intro h
  have := h _ (List.mem_singleton.mpr rfl)
  cases this with
  | ptr _ hp => exact hp.2 0 none false none rfl

end Equiv.Whole.UBFreeOracleIndepAStepCallMemJ4Examples

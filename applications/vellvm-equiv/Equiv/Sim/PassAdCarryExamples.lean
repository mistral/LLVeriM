import Equiv.Sim.InstrF6Ptr
import Equiv.Whole.RelF6CarryExamples

/-!
# Rule 6 for the `AdCarry`-generic pass rows

The pass rows (`store_core6`, `MemF6.store`/`storeW`/`memcpy`/`memmove`/`memset`/`memset_poison`,
their `_step6`s, `store_core6W`, `free_step6`, `keep_expose`) and the readers (`ptrtoint_step`,
`ptrtoint_step6`, `ptrtoint_step6W`) take `{Ad E New} [AdCarry Ad E New]`. Their default callers
elaborate unchanged, at `adCarry_default`. Here they are used at the relocation route's `AdAA R K`
(`adCarry_AA`, a local instance), on the states of `RelF6AdCarryExamples` and `RelF6CarryExamples`.

* Instance, pass row at `AdAA`: `keep_expose` keeps `MemF6 … (AdAA R K)` through a `ptrtoint`'s
  expose from F6's empty start (`keep_expose_AA`), and at the default instance as before
  (`keep_expose_default`).
* Instance, reader premise: `NotExemptVal (ArgvAid ∨ R)` holds of a pointer of allocation `4`
  (`notExempt_aid4`), and `addrAt_of_except` reads its address through `AdCarry.read` at the
  relocated state (`addrAt_aid4`).
* Mutations, reader premise: a pointer of the relocated allocation `3` is `NotArgvVal` but not
  `NotExemptVal (ArgvAid ∨ R)` (`notArgv_not_notExempt_aid3`), and the address agreement at it is
  false (`not_addrAt_aid3`: block `1` is at `24 + K`, not Vellvm's `24`). So the readers' old
  `NotArgvVal` premise would not suffice at `AdAA`; `NotExemptVal E` is the needed strengthening.
* At the default exemption `ArgvAid`, `NotExemptVal` is `NotArgvVal` definitionally (same body), so
  the readers' default callers keep their `hna` (`notExempt_argv_eq`).
-/

namespace Equiv.Sim.PassAdCarryExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.PtrIntAgree Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6 Equiv.Whole.RelF6.AddrExceptExamples
open Equiv.Sim.InstrF6Ptr (NotExemptVal NotArgvVal addrAt_of_except keep_expose)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open LLVM2Lean.IR (Mem BlockMeta St Module)

set_option autoImplicit false

attribute [local instance] adCarry_AA IPZ IPZTheory MemoryModelPrimitivesV

/-- The empty local environment: `LocalsLive4` holds there at any memory. -/
theorem localsLive4_nil (μ : MemMap) (m : Mem) :
    LocalsLive4 μ m none (Vellvm.Syntax.RawIdMaps.RM.empty : Vellvm.Semantics.Handlers.Local.local_env)
      #[] := by
  refine ⟨fun x v hv => ?_, fun w hw => by simp at hw⟩
  simp [Vellvm.Syntax.RawIdMaps.RM.empty, Maps.lookup] at hv
  simp [Vellvm.Syntax.RawIdMaps.RM.find] at hv

/-- The module without globals: `GlobalsLive4` holds there at any state. -/
theorem globalsLive4_nil (μ : MemMap) (genv : Vellvm.Semantics.Handlers.Global.global_env) (s : St) : GlobalsLive4 μ ({} : Module) genv s :=
  fun g gl hg => by simp at hg

/-- **Instance, pass row at `AdAA`**: `keep_expose` from F6's empty start, through an expose. -/
theorem keep_expose_AA (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false)
    (q : LLVM2Lean.IR.Ptr) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    MemF6 (MemMap.empty pad) initial_state (LLVM2Lean.IR.St.init.expose q).mem false (AdAA R K) :=
  (keep_expose (Ad := AdAA R K) (s := LLVM2Lean.IR.St.init) (m := ({} : Module)) (genv := genv)
    (pp := .val q) (Equiv.Whole.RelF6.CarryExamples.memF6AA_empty pad hpad)
    (localsLive4_nil _ _) (globalsLive4_nil _ _ _) (.inr ⟨q, rfl, rfl⟩)).1

/-- **Instance, default instance**: the same step at the default `Ad` (callers unchanged). -/
theorem keep_expose_default (pad : LLVM2Lean.IR.BlockId → Nat → Bool)
    (hpad : ∀ b o, pad b o = false) (q : LLVM2Lean.IR.Ptr) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    MemF6 (MemMap.empty pad) initial_state (LLVM2Lean.IR.St.init.expose q).mem :=
  (keep_expose (s := LLVM2Lean.IR.St.init) (m := ({} : Module)) (genv := genv) (pp := .val q)
    (Equiv.Whole.RelF6.Examples.memF6_empty pad hpad)
    (localsLive4_nil _ _) (globalsLive4_nil _ _ _) (.inr ⟨q, rfl, rfl⟩)).1

/-- At `E := ArgvAid`, `NotExemptVal` is `NotArgvVal` (definitionally; same body). -/
theorem notExempt_argv_eq (v : dvalue) : NotExemptVal ArgvAid v = NotArgvVal v := rfl

/-- A pointer of allocation `4` (not `argv`'s, not relocated). -/
def p4 : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [N.ofNat 4]))

/-- A pointer of the relocated allocation `3`, at its Vellvm base `24`. -/
def p3 : dvalue := DVALUE_Base (DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3]))

/-- **Instance, reader premise**: allocation `4` is outside `ArgvAid ∨ R`. -/
theorem notExempt_aid4 : NotExemptVal (fun a => ArgvAid a ∨ R a) p4 := by
  intro p aid hv hp
  cases hv; cases hp
  unfold ArgvAid R; decide

/-- **Instance, reader read**: `addrAt_of_except` through `AdCarry.read` at the relocated state. -/
theorem addrAt_aid4 : ∀ p, p4 = DVALUE_Base (DVALUE_Pointer p) → AddrAgreeAt μR.ι (heapAt (24 + K)) p :=
  addrAt_of_except (AdCarry.read Equiv.Whole.RelF6.AdCarryExamples.aa_ok) notExempt_aid4

/-- **Mutation, reader premise**: a pointer of the relocated allocation `3` is outside `argv`
(`NotArgvVal`, the readers' old premise) but inside the AA exemption. -/
theorem notArgv_not_notExempt_aid3 :
    NotArgvVal p3 ∧ ¬ NotExemptVal (fun a => ArgvAid a ∨ R a) p3 := by
  refine ⟨fun p aid hv hp => ?_, fun h => h _ (N.ofNat 3) rfl rfl (.inr rfl)⟩
  cases hv; cases hp; exact not_argv3

/-- **Mutation, reader read**: at the relocated state the address agreement fails at that pointer,
so a reader with only `NotArgvVal` could not conclude `AddrAgreeAt`. -/
theorem not_addrAt_aid3 : ¬ AddrAgreeAt μR.ι (heapAt (24 + K)) (Z.ofInt 24, some [N.ofNat 3]) :=
  fun h => by
    have := h (N.ofNat 3) 1 (Z.ofInt 24) _ rfl (by decide +kernel) rfl
    revert this; decide +kernel

end Equiv.Sim.PassAdCarryExamples

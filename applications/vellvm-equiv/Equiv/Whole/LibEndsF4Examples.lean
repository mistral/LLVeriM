import Equiv.Whole.GlueF4
import Equiv.Whole.RelF4
import Equiv.Whole.LibIOF4Examples
import Equiv.Ops.MemInvInitF4Examples

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Denotation
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Whole.GlueF4
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF1 (SegV SegL thenL)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-!
# `EndsF4.lib` satisfiable on real tables

`GlueF4.EndsF4.lib` has a real instance at a
`LibOk` oracle, and a mutation that is not a `.lib` end. The module and Vellvm's function table
are `entry_f4.ll`'s (`MemInvInitF4Examples.qP`/`mP`, declaration 0 is `putchar`). The segment is
constructed, `putchar(i32 65)` then UB; it is not a point of `@main`'s own run (which loads `@g`,
calls `putchar(i32 %v)` and returns 0), so this shows the `.lib` constructor is satisfiable on
real tables, not a whole-program run. This is not
rule 6 for `.lib` at a reached position.

1. **Instance.** `lib_A`: at every `LibOk` oracle and every LLVM2Lean state with kind-free
   actions, a segment that is Vellvm's call `putchar(i32 65)` followed by UB ends through
   `EndsF4.lib` with output `A` (`[65]`), and its tail is an `EndsF4.ub`. On LLVM2Lean's side the
   segment's run is the call of declaration 0 (`LibIOF4.V.putchar_call_bytes`) followed by UB. On
   Vellvm's side `putchar_denotation` comes from the function table (`RelF4.putchar_spec` under
   `LibCallLaw`). `entry_putchar` takes that table from `@main`'s real entry
   (`MainEntryF4.interpreter_main_entry_F4`). `lib_A_zero` closes everything at the zero oracle,
   from the state after `initModule mP` (`MemInvInitF4Examples.initModule_P_o0`); the kind-free
   check is evaluated by the kernel.
2. **Mutation.** At `orcW 1`, which is not `LibOk` (`LibIOF4Examples.not_libOk_orcW`), the write
   fails and LLVM2Lean emits the empty prefix `out 1 []` (`call_A_fail`, by kernel evaluation of
   the environment step; for one byte this is `puts_out_prefix`'s case). Then no `EndsF4`
   derivation, whatever the constructor, ends the same segment with the result
   `pre {out := [65]} (.ub …)` (`not_lib_A_fail`, via `EndsF4.sem`). The statement is for that
   result shape, the one `lib_A` gives, not for every `ResF4` that writes `A`.

`#print axioms lib_A_zero` and `not_lib_A_fail`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.LibEndsF4Examples

/-- Vellvm's function table at `@main`'s entry of `entry_f4.ll`: `putchar` is defined and null is not. -/
theorem entry_putchar : ∃ (F : FTab) (fv : dvalue),
    lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation ∧
    Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int
      Vellvm.Semantics.Interfaces.Pointer.null) F = none := by
  obtain ⟨F, _fv, _a, _s0, _h1, _h2, _h3, _h4, _h5, _h6, hnull, _h8, hlib, -⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_main_entry_F4 Equiv.Ops.MainEntryF4Examples.P _ _
      Equiv.Ops.MainEntryF4Examples.conv_P
      (by simp [mcfg_block_addresses, block_block_addresses, instr_block_addresses, exp_block_addresses,
        term_block_addresses, texps_block_addresses])
      (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun _ => (Equiv.Ops.MainEntryF4Examples.v7, Equiv.Ops.MainEntryF4Examples.bs7))
      (fun g hg => Equiv.Ops.MainEntryF4Examples.ginit_g g (List.mem_singleton.1 hg))
      (List.mem_singleton_self _) rfl
  have hm := List.mem_cons_of_mem
    (Name (string.ofString "puts"), Vellvm.Semantics.Libraries.puts_denotation)
    (List.mem_singleton_self (Name (string.ofString "putchar"), Vellvm.Semantics.Libraries.putchar_denotation))
  obtain ⟨fv, -, h2⟩ := hlib _ (List.mem_filter.2 ⟨by with_unfolding_all exact hm, by decide +kernel⟩)
  exact ⟨F, fv, h2, hnull⟩

local instance : Who := Who.main

/-- Vellvm's `putchar(i32 65)` call event. -/
def callA (fv : dvalue) : CallE (exc ⊕ dvalue) :=
  Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 65)))]

/-- Vellvm's byte for `putchar(i32 65)`. -/
abbrev bsA : List Vellvm.Semantics.VellvmIntegers.int8 := [Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 65))]

/-- Vellvm's result of `putchar(i32 65)`. -/
abbrev vA : dvalue := DVALUE_Base (DVALUE_I 8 (Integers.repr 8 (Integers.unsigned 32 (Integers.repr 32 65))))

/-- LLVM2Lean's `putchar(i32 65)`: declaration 0 of `entry_f4.ll`'s module. -/
abbrev tgtA : CallTarget := ⟨.decl 0, [.int 32 (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 65)))], [.int 32], {}⟩

/-- The segment after the call: UB (as `unreachable`). -/
def kVub (msg : string) : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun _ => raiseUB msg

def kLub (msg' : String) : (CallTarget → M Ret) → Ret → St →
    FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St) := fun _ _ s => .ret [] (.error (.ub msg'), s)

theorem bytes_A : Equiv.V.bytes bsA = [65] := by decide +kernel

open Equiv.Ops.MemInvInitF4Examples (mP qP)

/-- **Instance**: at a `LibOk` oracle, Vellvm's `putchar(i32 65)` then UB, against LLVM2Lean's call of
declaration 0 then UB, ends through `EndsF4.lib` writing `A`, with an `EndsF4.ub` tail. -/
theorem lib_A (F : FTab) (fv : dvalue)
    (hl : lookup_defn fv F = some Vellvm.Semantics.Libraries.putchar_denotation)
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int
      Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (o : Orc) (hok : LibOk mP "entry_f4.ll" o) (s1 : St) (hK : s1.acts.all (·.kindsFree) = true)
    (hos : s1.os.started = false)
    (μ : Equiv.Bridge.MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string) (msg' : String)
    (hseg : cv.seg = Vis (.inl1 (callA fv)) (kVub msg)) :
    ∃ s2, EndsF4 qP F mP o μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run o s1) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  obtain ⟨_w, s2, hc, -⟩ := LibIOF4.V.putchar_call_bytes mP "entry_f4.ll" 0 (mP.decls[0]!) (Integers.repr 32 65)
    [.int 32] {} o s1 hok rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hK (by decide +kernel) hos
  refine ⟨s2, ?_⟩
  rw [← bytes_A]
  refine EndsF4.lib (dt' := DTYPE_Base (DTYPE_I 32)) (cc := CC_Ccc) (fv := fv)
    (args := [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 65)))])
    (kV := kVub msg) (st1 := cv.st) (st2 := cv.st) (v := vA) (kL := kLub msg') (n := cl.fuel)
    (μ' := μ) (x' := x) ?_ (fun _ => rfl) hc (Equiv.Bridge.MemMap.Le.refl μ) (VSteps4.refl x) rfl
    (Equiv.Whole.RunHypF3.LogExt.refl _) ?_
  · intro T O r hctx hlaw k
    refine ⟨by rw [hseg, bind_vis]; exact .refl _, ?_⟩
    have hspec : CallOutSpec r.ctx (callA fv) cv.st bsA (.inr vA) cv.st := by
      rw [hctx]
      exact Equiv.Whole.RelF4.putchar_spec F fv hl hnull (DTYPE_Base (DTYPE_I 32))
        (DTYPE_Base (DTYPE_I 32)) CC_Ccc (Integers.repr 32 65) cv.st
    exact hlaw _ _ _ _ _ _ hspec
  · refine EndsF4.ub (fun r _ _ _ _ k => ?_) (fun _ => rfl)
    exact .of_eq (TauTo_raiseUB_bind r msg k _)

/-- **Closed instance**: everything from `entry_f4.ll`: Vellvm's function table at `@main`'s entry
(`entry_putchar`), the zero oracle, and LLVM2Lean's state after `initModule mP` (kernel-evaluated). -/
theorem lib_A_zero : ∃ (F : FTab) (fv : dvalue) (s1 : St),
    (IR.initModule mP : M Unit).run Orc.zero St.init = .ret [] (.ok (), s1) ∧
    ∀ (μ : Equiv.Bridge.MemMap) (x : VPos) (cv : SegV) (cl : SegL) (msg : string) (msg' : String),
    cv.seg = Vis (.inl1 (callA fv)) (kVub msg) → ∃ s2,
    EndsF4 qP F mP Orc.zero μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run Orc.zero s1) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  obtain ⟨F, fv, hl, hnull⟩ := entry_putchar
  obtain ⟨s1, hi⟩ := Equiv.Ops.MemInvInitF4Examples.initModule_P_o0
  have hK : s1.acts.all (·.kindsFree) = true := by
    have h : (match (IR.initModule mP : M Unit).run Orc.zero St.init with
        | .ret _ (_, s) => s.acts.all (·.kindsFree) | _ => false) = true := by decide +kernel
    rw [show Equiv.Ops.MemInvInitF4Examples.o0 = Orc.zero from rfl] at hi
    rw [hi] at h; exact h
  -- `initModule` makes no system call: the OS stays `St.init`'s `.init {}` (llvm2lean
  -- `IR/Sem/State.lean:481`), whose `started` is `false` (fvm `Libraries/OS/State.lean:267`)
  have hos : s1.os.started = false := by
    have h : (match (IR.initModule mP : M Unit).run Orc.zero St.init with
        | .ret _ (_, s) => !s.os.started | _ => false) = true := by decide +kernel
    rw [show Equiv.Ops.MemInvInitF4Examples.o0 = Orc.zero from rfl] at hi
    rw [hi] at h; simpa using h
  exact ⟨F, fv, s1, hi, fun μ x cv cl msg msg' hseg =>
    lib_A F fv hl hnull Orc.zero (libOk_zero _ _) s1 hK hos μ x cv cl msg msg' hseg⟩

/-! ## Mutations -/

/-- The state after `initModule mP` at `orcW 1`. -/
def s1W : St := match (IR.initModule mP : M Unit).run (LibIOF4Examples.orcW 1) St.init with
  | .ret _ (_, s) => s
  | .div _ => St.init

/-- The environment frame of `tgtA`'s call. -/
def eA : EnvFrame :=
  { decl := 0, args := tgtA.args, argTys := [.int 32], attrs := (mP.decls[0]!).attrs.meet {} }

/-- At `orcW 1` (not `LibOk`), LLVM2Lean's `putchar(i32 65)` fails its write: no byte. -/
theorem call_A_fail : ∃ w s2, (Module.call {} mP tgtA).run (LibIOF4Examples.orcW 1) s1W =
    .ret [Event.out 1 []] (.ok (.ret w), s2) := by
  have h : (match (envStep {} mP eA : M StepRes).run (LibIOF4Examples.orcW 1) s1W with
      | .ret [Event.out 1 []] (.ok (.inr (.inl (.ret _))), _) => true | _ => false) = true := by
    decide +kernel
  split at h
  · rename_i w s2 heq
    exact ⟨w, s2, LibIOF4.L.call_env_ret mP 0 _ _ _ _ _ _ _ _ _ rfl heq⟩
  · cases h

/-- **Mutation, `putchar`**: at `orcW 1` no `EndsF4` derivation, whatever the constructor, ends the
same segment with `lib_A`'s result shape `pre {out := [65]} (.ub …)`: LLVM2Lean's rest writes
nothing (`call_A_fail`). -/
theorem not_lib_A_fail (F : FTab) (μ : Equiv.Bridge.MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (msg : string) (msg' : String) (s2 : St) :
    ¬ EndsF4 qP F mP (LibIOF4Examples.orcW 1) μ x cv
      { cl with run := fun X => thenL ((Module.call {} mP tgtA).run (LibIOF4Examples.orcW 1) s1W) (kLub msg' X) }
      (ResF4.pre { out := [65] } (.ub msg msg' s2 {})) := by
  intro h
  obtain ⟨-, l, hl, hev⟩ := h.sem
  obtain ⟨w, s2', hc⟩ := call_A_fail
  simp only [Equiv.Whole.GlueF1.restL, hc, thenL, kLub, FVM.T.ret_bind] at hl
  simp only [FVM.T.prepend, FVM.T.ret_bind, Equiv.Whole.GlueF1.contL] at hl
  obtain ⟨rfl, -⟩ := hl
  revert hev; decide +kernel

end Equiv.Whole.LibEndsF4Examples

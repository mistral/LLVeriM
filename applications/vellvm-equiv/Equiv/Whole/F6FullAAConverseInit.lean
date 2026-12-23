import Equiv.Whole.F6FullAAMExamples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.NotBadPlaceInitGen

/-!
# `RunHypF6`'s initialisation premise on `alloca8_mis16.ll`

This is the `hInit` premise of
`RunHypTplF6.runHypF6_of_tpl` for `F6FullAAConverse.runHypF6_alloca8_mis16`: `alloca8_mis16.ll` has
no global, and `@main`'s address is below `lowBound`, so `BadPlaceInit` fails at every entry. The
proof is one application of `NotBadPlaceInitGen.notBadPlaceInit_gen`.

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6FullAAConverse
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.F6FullAAMExamples (a8P a8V a8M a8Df lower_a8 a8_facts modF4_a8)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

theorem lowBound_a8_init : Equiv.Ops.MemInvInitF4.lowBound (lower a8P) < 100 := by
  rw [lower_a8]; decide +kernel

set_option maxRecDepth 100000 in
/-- **`AddrAdmissible`'s initialisation arm on `alloca8_mis16.ll`**: no global, and `@main`'s
address is below `lowBound`. By `NotBadPlaceInitGen.notBadPlaceInit_gen`. -/
theorem notBadPlaceInit_a8 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower a8P) F s0 a) : ¬ BadPlaceInit (lower a8P) s0 :=
  Equiv.Whole.NotBadPlaceInitGen.notBadPlaceInit_gen modF4_a8 (by rw [lower_a8]; decide +kernel)
    (by rw [lower_a8]; decide +kernel) _ a8Df rfl
    (by rw [lower_a8, a8_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold a8Df a8V; rfl)
    (by have := lowBound_a8_init; unfold argvLow; omega)
    (Equiv.Whole.NotBadPlaceInitGen.globalsSized_nil (by rw [lower_a8, a8_facts.2.1])) F s0 a hP

end Equiv.Whole.F6FullAAConverse

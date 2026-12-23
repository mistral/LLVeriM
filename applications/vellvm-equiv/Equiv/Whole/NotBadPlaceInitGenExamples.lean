import Equiv.Whole.NotBadPlaceInitGen
import Equiv.Whole.AAIcmpNullTplF6
import Equiv.Whole.AAWitnessRetHeadOkInit
import Equiv.Whole.RunHypG7rtF6
import Equiv.Whole.RunHypG8retF6
import Equiv.Whole.RunHypG8cgF6
import Equiv.Differences.Vellvm.D0026

/-!
# Rule 6 for the generic `¬ BadPlaceInit`

Instances: the per-program copies are derived from
`NotBadPlaceInitGen.notBadPlaceInit_gen` (F4 entry, `ModF4`) or `notBadPlaceInit_gen6` (F6 entry,
pointer globals), each as one term whose type is the copy's. The copies and these instances are the
same derivation; these instances are the rule-6 record of the generic lemmas.

* `_so` (`sir_store_ok`), `_r1` (`ret1`), `_g7`, `_g8` (`g8_ret`), `_cs` (`g8_callee_store`),
  `_inw` (`icmp_null_wrap`), `_wr` (`witness_ret`): no globals, `globalsSized_nil`.
* `_cg` (`g8_callee_global`): one pointer global `@gp`, through `notBadPlaceInit_gen6`, with
  `RunHypG8cgF6.globalsSized_cg` (checked by the kernel there).

Mutation: D-0026-b's `@g = global i24 0` (`gI24`). LLVM2Lean's alloc size is 4 and Vellvm's store
size is 3, so `GlobalsSized` fails (`not_globalsSized_D0026_b`), and `BadPlaceInit` holds at every
entry state that binds `@g` to a pointer (`badPlaceInit_D0026_b`). `GlobalsSized` is the clause of
`BadPlaceInit` that the mutation trips. The mutation is outside `ModF4` (`i24` is not a byte type)
and outside InF6, so it does not show that `GlobalsSized` is independent of `ModF4`/`GlobInitPtr6`.
For in-fragment types the size half may be derivable (`globalsSized_of_modF4`).

Standard axioms only. No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.NotBadPlaceInitGenExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.NotBadPlaceInitGen
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

section copies
open Equiv.Whole.AAIcmpNullProgF6 Equiv.Whole.AAIcmpNullTplF6 in
/-- `AAIcmpNullTplF6.notBadPlaceInit_inw_pin` from the generic lemma. -/
theorem nbpi_inw (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower icmp_null_wrapP) F s0 a) : ¬ BadPlaceInit (lower icmp_null_wrapP) s0 :=
  notBadPlaceInit_gen modF4_icmp_null_wrap inw_hba inw_hni _ icmp_null_wrapDf rfl
    (by rw [inw_defs]; exact List.mem_singleton_self _) inw_main
    (by have := lowBound_inw; unfold argvLow; omega) (globalsSized_nil inw_globals) F s0 a hP

open Equiv.Whole.F6Mutations Equiv.Whole.F6Corpus in
set_option maxRecDepth 100000 in
/-- `F6RunHypInstClauses.notBadPlaceInit_so`, from the generic lemma. -/
theorem nbpi_so (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower sir_store_okP) F s0 a) : ¬ BadPlaceInit (lower sir_store_okP) s0 :=
  notBadPlaceInit_gen modF4_so (by rw [lower_sir_store_ok]; decide +kernel)
    (by rw [lower_sir_store_ok]; decide +kernel) _ soDf rfl
    (by rw [lower_sir_store_ok, so_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold soDf sir_store_okV; rfl)
    (by have := lowBound_so; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_sir_store_ok, so_facts.2.1])) F s0 a hP

open Equiv.Whole.ExamplesRunF1 Equiv.Whole.GlueF6FullRet1 Equiv.Ops.MemInvInitMainExamples in
set_option maxRecDepth 100000 in
/-- `GlueF6FullRet1.notBadPlaceInit_r1`, from the generic lemma. -/
theorem nbpi_r1 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower ret1P) F s0 a) : ¬ BadPlaceInit (lower ret1P) s0 :=
  notBadPlaceInit_gen modF4_r1 (by rw [lower_ret1]; decide +kernel)
    (by rw [lower_ret1]; decide +kernel) _ ret1Df rfl
    (by rw [lower_ret1, ret1_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ret1Df ret1V; rfl)
    (by have := lowBound_r1; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_ret1]; decide +kernel)) F s0 a hP

open Equiv.Whole.LdstReachedF6 Equiv.Whole.RunHypG7rtF6 in
set_option maxRecDepth 100000 in
/-- `RunHypG7rtF6.notBadPlaceInit_g7`, from the generic lemma. -/
theorem nbpi_g7 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g7P) F s0 a) : ¬ BadPlaceInit (lower g7P) s0 :=
  notBadPlaceInit_gen modF4_g7 (by rw [lower_g7]; decide +kernel)
    (by rw [lower_g7]; decide +kernel) _ g7Df rfl
    (by rw [lower_g7, g7_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7Df g7V; rfl)
    (by have := lowBound_g7; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_g7, g7_facts.2.1])) F s0 a hP

open Equiv.Whole.ReachTwoFrameF6 Equiv.Whole.RunHypG8retF6 in
set_option maxRecDepth 100000 in
/-- `RunHypG8retF6.notBadPlaceInit_g8`, from the generic lemma. -/
theorem nbpi_g8 (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g8retP) F s0 a) : ¬ BadPlaceInit (lower g8retP) s0 :=
  notBadPlaceInit_gen modF4_g8ret (by rw [lower_g8ret]; decide +kernel)
    (by rw [lower_g8ret]; decide +kernel) _ mainDf rfl
    (by rw [lower_g8ret, g8_facts.1]; simp)
    g8_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_g8; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_g8ret, g8_facts.2.1])) F s0 a hP

open Equiv.Whole.RunHypG8csF6 in
set_option maxRecDepth 100000 in
/-- `RunHypG8csF6.notBadPlaceInit_cs`, from the generic lemma. -/
theorem nbpi_cs (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower csP) F s0 a) : ¬ BadPlaceInit (lower csP) s0 :=
  notBadPlaceInit_gen modF4_cs (by rw [lower_cs]; decide +kernel)
    (by rw [lower_cs]; decide +kernel) _ csMainDf rfl
    (by rw [lower_cs, cs_facts.1]; simp)
    cs_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_cs; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_cs, cs_facts.2.1])) F s0 a hP

open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetHeadOkInit in
set_option maxRecDepth 100000 in
/-- `AAWitnessRetHeadOkInit.notBadPlaceInit_wr_pin`, from the generic lemma. -/
theorem nbpi_wr (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower witness_retP) F s0 a) : ¬ BadPlaceInit (lower witness_retP) s0 :=
  notBadPlaceInit_gen modF4_witness_ret (by rw [lower_witness_ret]; decide +kernel)
    (by rw [lower_witness_ret]; decide +kernel) _ witness_retDf rfl
    (by rw [lower_witness_ret, witness_ret_facts.1]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold witness_retDf witness_retV; rfl)
    (by have := lowBound_wr; unfold argvLow; omega)
    (globalsSized_nil (by rw [lower_witness_ret]; decide +kernel)) F s0 a hP

open Equiv.Whole.RunHypG8cgF6 in
set_option maxRecDepth 100000 in
/-- `RunHypG8cgF6.notBadPlaceInit_cg` (global arm included), from the F6-entry generic lemma. -/
theorem nbpi_cg (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower cgP) F s0 a) : ¬ BadPlaceInit (lower cgP) s0 :=
  notBadPlaceInit_gen6 (by rw [lower_cg]; decide +kernel) (by rw [lower_cg]; decide +kernel)
    (by rw [lower_cg]; decide +kernel)
    (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_cg corrP_cg)
    (by rw [lower_cg]; decide +kernel) (by rw [lower_cg]; decide +kernel) _ cgMainDf rfl
    (by rw [lower_cg, cg_facts.1]; simp) cg_facts.2.2.2.2.2.2.2.1
    (by have := lowBound_cg; unfold argvLow; omega) globalsSized_cg F s0 a hP

end copies

/-! ## Mutation: D-0026-b's `i24` global -/

section mutation
open Equiv.Differences.Vellvm.D0026

/-- D-0026-b's module, as Vellvm converts it. -/
def qB : mcfg dtyp :=
  Vellvm.Syntax.TypToDtyp.convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0026_b))

set_option maxRecDepth 100000 in
/-- **The per-global premise fails on `@g = global i24 0`**: alloc size 4, store size 3. -/
theorem not_globalsSized_D0026_b : ¬ GlobalsSized qB := by
  intro h
  have h1 := (h _ (by unfold qB; rw [conv_D0026_b]; exact List.mem_singleton_self _) (.int 24) rfl).1
  exact absurd h1 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- **…and `BadPlaceInit` holds** at every entry state that binds `@g` to a pointer (its first
disjunct, the D-0026 size mismatch): the clause `GlobalsSized` excludes. -/
theorem badPlaceInit_D0026_b (s0 : FusedS) (c : Z) (aid : N)
    (h : Maps.lookup (Name (string.ofString "g")) s0.2.2 = some (Equiv.Ops.vptr (c, some [aid]))) :
    BadPlaceInit qB s0 := by
  refine Or.inl ⟨[], _, [], .int 24, _, c, aid, by unfold qB; rw [conv_D0026_b]; rfl, rfl, h, rfl, Or.inl ?_⟩
  decide +kernel

end mutation

end Equiv.Whole.NotBadPlaceInitGenExamples

import Equiv.Whole.AARelocSinkF6
import Equiv.Whole.AARelocWitnessF6More

/-!
# `exact_udiv.ll` (arm 1, `ptrtoint` → `udiv exact`)

Vellvm's run of `exact_udiv.ll`, encoded in `AARelocWitnessF6More`: `exact.ll` with
`udiv exact i64 %a, 16` in place of `lshr exact i64 %a, 4`.

- `exact_udiv_reach_addrObs` (mutation, arm 1 `BadAddrObsHead`): `%a = ptrtoint ptr %q` is reached
  and reads the address of the second `malloc(8)` block, so the sink fires at every `S` that holds
  that block. As in `exact.ll`, the address never reaches the return value: `udiv exact %a, 16` is
  poison iff the base is not 16-aligned, and the branch is UB in Vellvm (base 8 mod 16) and `ret 1`
  in LLVM2Lean.

There is no separate control program: the variant with `udiv exact` on a non-pointer value is not
encoded. The negative side of this program is
`AARelocWitnessF6More.not_addrAdmissible_exact_udiv`, and the arm's control is the one for
`exact.ll` (`AASinkExamples.heap_gap_reach_noAddrObs`). No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocSinkF6More
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AASink
open Equiv.Whole.AASinkExamples (mLog mallocPos vstep6_malloc8 lookup_malloc8 lookup_malloc8_ne np8_malloc8
  p2i aId p2i_addrObs)
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm Equiv.Whole.AARelocWitnessF6More
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 10000 in
theorem exact_udiv_code : ∃ m1 m2 m3 c, exact_udivB0.blk_code =
    mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none := by
  refine ⟨_, _, _, _, rfl, ?_, ?_⟩ <;> with_unfolding_all rfl

set_option maxRecDepth 100000 in
/-- **Mutation** (arm 1 `BadAddrObsHead`, the `ptrtoint` → `udiv exact` class; `exact_udiv.ll`):
on Vellvm's run, `%a = ptrtoint ptr %q` is reached and reads the address of
the second `malloc(8)` block. The address never reaches the return value: `udiv exact %a, 16` is
poison iff the base is not 16-aligned, and the branch on `icmp eq (shl s 4), %a` is UB in Vellvm
(base 8 mod 16) and `ret 1` in LLVM2Lean. The sink fires at the `ptrtoint` itself, at every `S` that
holds the block. -/
theorem exact_udiv_reach_addrObs : ∃ F x aid, Reach6 exact_udivP F x ∧
    (∃ base, x.log aid = some (mLog base)) ∧ ∀ S : N → Prop, S aid → BadAddrObs S F x := by
  obtain ⟨hdf, hfind, hargs, -⟩ := exact_udiv_facts
  obtain ⟨m1, m2, m3, c, hcode, hm1, hm2⟩ := exact_udiv_code
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry exact_udivP exact_udivM exact_udivDf exact_udivB0
    modF4_exact_udiv (by rw [lower_exact_udiv]; decide +kernel) (by rw [lower_exact_udiv]; decide +kernel)
    (by rw [lower_exact_udiv]; decide +kernel) (by rw [lower_exact_udiv]; decide +kernel)
    (by rw [lower_exact_udiv, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold exact_udivDf exact_udivV; rfl) hargs hfind
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: p2i aId qId m3 :: c := by rw [hx, hcode]
  have st1 := vstep6_malloc8 (lower exact_udivP) F x pId m1 hm1 _ hxc
  let x1 := mallocPos x pId (mallocI8 qId m2 :: p2i aId qId m3 :: c)
  have st2 := vstep6_malloc8 (lower exact_udivP) F x1 qId m2 hm2 _ rfl
  let x2 := mallocPos x1 qId (p2i aId qId m3 :: c)
  refine ⟨F, x2, np8 x1.st, Reach6.steps hR (.step st1 (.step st2 (.refl _))), ⟨nk8 x1.st, ?_⟩, fun S hS =>
    p2i_addrObs F x2 aId qId m3 c rfl _ _ (lookup_malloc8 _ _) hS⟩
  show (if _ = _ then _ else _) = _
  simp only [↓reduceIte]

end Equiv.Whole.AARelocSinkF6More

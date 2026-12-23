import Equiv.Whole.F6Mutations
import Equiv.Whole.AARelocWitnessF6

/-!
# `AddrAdmissible`'s heap arm fails on the per-arm programs

`reach_bad_two_malloc8` is `F6Mutations.heap_gap_reach_bad` with the program abstracted: any
program whose `@main` entry block starts with `%p = malloc(8)` and `%q = malloc(8)` reaches a
`BadPlace` (one of the two blocks is not 16-aligned on Vellvm's run, D-0039). It is instantiated
on the programs of `AARelocWitnessF6` that start that way: `free0_q`, `free0_ctl`, `mut_puts`,
`mut_slot_intload`, `heap_low4`, `exact` and `icmp_adj`. So `equiv_F6F` is silent on each of them; they are the programs
the D-0039 variant's `NoRelocObs` arms must decide. (`ptrpun`, `f6d_1117`, `f6d_1366`, `cascade` and `exact_cascade` begin with
other instructions and are not instantiated here.) No `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.AARelocWitnessF6Adm
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.AARelocWitnessF6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option maxRecDepth 100000 in
/-- **Two leading `malloc(8)`s reach a `BadPlace`** (`F6Mutations.heap_gap_reach_bad`, generic). -/
theorem reach_bad_two_malloc8 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (m1 m2 : List (metadata dtyp)) (c : code dtyp)
    (hcode : b0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c) (hm1 : metadata_range m1 = none) :
    ∃ F x, Reach6 p F x ∧ BadPlace F x := by
  obtain ⟨F, x, hR, hx, -, -, -⟩ := reach6_main0_entry p m df b0 hM hba hni hal hv hmain hn hargs hb0
  have hxc : x.top.code = mallocI8 pId m1 :: mallocI8 qId m2 :: c := by rw [hx, hcode]
  by_cases h16 : (16 : Int) ∣ (nk8 x.st).toInt
  · have r1 : RunsTo F _ x.st () (malloc8St x.st pId) := malloc8_step F pId m1 hm1 x.top.va x.st
    have st1 : VStep6 (lower p) F x ⟨{ x.top with code := mallocI8 qId m2 :: c }, x.callers,
        malloc8St x.st pId, _⟩ :=
      ⟨.inr ⟨GlueF4.LibCallStep.intr x.top _ _ x.callers x.st _ x.log _ (string% "malloc") hxc rfl r1
        (logAfter_malloc8 F pId m1 x.st _ x.log (nk8 x.st) (np8 x.st) (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)),
        GlueF4.LibHeadOK.of_intr hxc rfl⟩, rfl⟩
    refine ⟨F, _, Reach6.steps hR (.step st1 (.refl _)), badPlace_malloc8 F _ qId m2 c rfl ?_⟩
    show ¬ (16 : Int) ∣ (nk8 (malloc8St x.st pId)).toInt
    rw [nk8_after]; omega
  · exact ⟨F, x, hR, badPlace_malloc8 F x pId m1 _ hxc h16⟩

def free0_qDf : definition dtyp (cfg dtyp) := free0_qV.m_definitions[0]!
def free0_qB0 : block dtyp := (blks (df_instrs free0_qDf))[0]!

set_option maxRecDepth 10000 in
theorem free0_q_facts : free0_qV.m_definitions = [free0_qDf] ∧
    RM.find (init (df_instrs free0_qDf)) (ocfg_map (blks (df_instrs free0_qDf))) = some free0_qB0 ∧
    df_args free0_qDf = [] ∧
    ∃ m1 m2 c, free0_qB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold free0_qDf free0_qV; rfl, rfl, by unfold free0_qDf free0_qV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_free0_q : Equiv.Ops.MemInvInitF4.ModF4 (lower free0_qP) free0_qM where
  globals := by rw [lower_free0_q]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_free0_q]; decide +kernel
  nodup := by rw [lower_free0_q]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`free0_q` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_free0_q : ¬ AddrAdmissible free0_qP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := free0_q_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 free0_qP free0_qM free0_qDf free0_qB0 modF4_free0_q
    (by rw [lower_free0_q]; decide +kernel) (by rw [lower_free0_q]; decide +kernel)
    (by rw [lower_free0_q]; decide +kernel) (by rw [lower_free0_q]; decide +kernel)
    (by rw [lower_free0_q, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold free0_qDf free0_qV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def free0_ctlDf : definition dtyp (cfg dtyp) := free0_ctlV.m_definitions[0]!
def free0_ctlB0 : block dtyp := (blks (df_instrs free0_ctlDf))[0]!

set_option maxRecDepth 10000 in
theorem free0_ctl_facts : free0_ctlV.m_definitions = [free0_ctlDf] ∧
    RM.find (init (df_instrs free0_ctlDf)) (ocfg_map (blks (df_instrs free0_ctlDf))) = some free0_ctlB0 ∧
    df_args free0_ctlDf = [] ∧
    ∃ m1 m2 c, free0_ctlB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold free0_ctlDf free0_ctlV; rfl, rfl, by unfold free0_ctlDf free0_ctlV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_free0_ctl : Equiv.Ops.MemInvInitF4.ModF4 (lower free0_ctlP) free0_ctlM where
  globals := by rw [lower_free0_ctl]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_free0_ctl]; decide +kernel
  nodup := by rw [lower_free0_ctl]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`free0_ctl` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_free0_ctl : ¬ AddrAdmissible free0_ctlP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := free0_ctl_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 free0_ctlP free0_ctlM free0_ctlDf free0_ctlB0 modF4_free0_ctl
    (by rw [lower_free0_ctl]; decide +kernel) (by rw [lower_free0_ctl]; decide +kernel)
    (by rw [lower_free0_ctl]; decide +kernel) (by rw [lower_free0_ctl]; decide +kernel)
    (by rw [lower_free0_ctl, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold free0_ctlDf free0_ctlV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def mut_putsDf : definition dtyp (cfg dtyp) := mut_putsV.m_definitions[0]!
def mut_putsB0 : block dtyp := (blks (df_instrs mut_putsDf))[0]!

set_option maxRecDepth 10000 in
theorem mut_puts_facts : mut_putsV.m_definitions = [mut_putsDf] ∧
    RM.find (init (df_instrs mut_putsDf)) (ocfg_map (blks (df_instrs mut_putsDf))) = some mut_putsB0 ∧
    df_args mut_putsDf = [] ∧
    ∃ m1 m2 c, mut_putsB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold mut_putsDf mut_putsV; rfl, rfl, by unfold mut_putsDf mut_putsV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_mut_puts : Equiv.Ops.MemInvInitF4.ModF4 (lower mut_putsP) mut_putsM where
  globals := by rw [lower_mut_puts]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_mut_puts]; decide +kernel
  nodup := by rw [lower_mut_puts]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`mut_puts` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_mut_puts : ¬ AddrAdmissible mut_putsP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := mut_puts_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 mut_putsP mut_putsM mut_putsDf mut_putsB0 modF4_mut_puts
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts]; decide +kernel) (by rw [lower_mut_puts]; decide +kernel)
    (by rw [lower_mut_puts, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_putsDf mut_putsV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def mut_slot_intloadDf : definition dtyp (cfg dtyp) := mut_slot_intloadV.m_definitions[0]!
def mut_slot_intloadB0 : block dtyp := (blks (df_instrs mut_slot_intloadDf))[0]!

set_option maxRecDepth 10000 in
theorem mut_slot_intload_facts : mut_slot_intloadV.m_definitions = [mut_slot_intloadDf] ∧
    RM.find (init (df_instrs mut_slot_intloadDf)) (ocfg_map (blks (df_instrs mut_slot_intloadDf))) = some mut_slot_intloadB0 ∧
    df_args mut_slot_intloadDf = [] ∧
    ∃ m1 m2 c, mut_slot_intloadB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold mut_slot_intloadDf mut_slot_intloadV; rfl, rfl, by unfold mut_slot_intloadDf mut_slot_intloadV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_mut_slot_intload : Equiv.Ops.MemInvInitF4.ModF4 (lower mut_slot_intloadP) mut_slot_intloadM where
  globals := by rw [lower_mut_slot_intload]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_mut_slot_intload]; decide +kernel
  nodup := by rw [lower_mut_slot_intload]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`mut_slot_intload` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_mut_slot_intload : ¬ AddrAdmissible mut_slot_intloadP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := mut_slot_intload_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 mut_slot_intloadP mut_slot_intloadM mut_slot_intloadDf mut_slot_intloadB0 modF4_mut_slot_intload
    (by rw [lower_mut_slot_intload]; decide +kernel) (by rw [lower_mut_slot_intload]; decide +kernel)
    (by rw [lower_mut_slot_intload]; decide +kernel) (by rw [lower_mut_slot_intload]; decide +kernel)
    (by rw [lower_mut_slot_intload, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold mut_slot_intloadDf mut_slot_intloadV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def heap_low4Df : definition dtyp (cfg dtyp) := heap_low4V.m_definitions[0]!
def heap_low4B0 : block dtyp := (blks (df_instrs heap_low4Df))[0]!

set_option maxRecDepth 10000 in
theorem heap_low4_facts : heap_low4V.m_definitions = [heap_low4Df] ∧
    RM.find (init (df_instrs heap_low4Df)) (ocfg_map (blks (df_instrs heap_low4Df))) = some heap_low4B0 ∧
    df_args heap_low4Df = [] ∧
    ∃ m1 m2 c, heap_low4B0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold heap_low4Df heap_low4V; rfl, rfl, by unfold heap_low4Df heap_low4V; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_heap_low4 : Equiv.Ops.MemInvInitF4.ModF4 (lower heap_low4P) heap_low4M where
  globals := by rw [lower_heap_low4]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_heap_low4]; decide +kernel
  nodup := by rw [lower_heap_low4]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`heap_low4` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_heap_low4 : ¬ AddrAdmissible heap_low4P := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := heap_low4_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 heap_low4P heap_low4M heap_low4Df heap_low4B0 modF4_heap_low4
    (by rw [lower_heap_low4]; decide +kernel) (by rw [lower_heap_low4]; decide +kernel)
    (by rw [lower_heap_low4]; decide +kernel) (by rw [lower_heap_low4]; decide +kernel)
    (by rw [lower_heap_low4, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold heap_low4Df heap_low4V; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def exactDf : definition dtyp (cfg dtyp) := exactV.m_definitions[0]!
def exactB0 : block dtyp := (blks (df_instrs exactDf))[0]!

set_option maxRecDepth 10000 in
theorem exact_facts : exactV.m_definitions = [exactDf] ∧
    RM.find (init (df_instrs exactDf)) (ocfg_map (blks (df_instrs exactDf))) = some exactB0 ∧
    df_args exactDf = [] ∧
    ∃ m1 m2 c, exactB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold exactDf exactV; rfl, rfl, by unfold exactDf exactV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_exact : Equiv.Ops.MemInvInitF4.ModF4 (lower exactP) exactM where
  globals := by rw [lower_exact]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_exact]; decide +kernel
  nodup := by rw [lower_exact]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`exact` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_exact : ¬ AddrAdmissible exactP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := exact_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 exactP exactM exactDf exactB0 modF4_exact
    (by rw [lower_exact]; decide +kernel) (by rw [lower_exact]; decide +kernel)
    (by rw [lower_exact]; decide +kernel) (by rw [lower_exact]; decide +kernel)
    (by rw [lower_exact, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold exactDf exactV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

def icmp_adjDf : definition dtyp (cfg dtyp) := icmp_adjV.m_definitions[0]!
def icmp_adjB0 : block dtyp := (blks (df_instrs icmp_adjDf))[0]!

set_option maxRecDepth 10000 in
theorem icmp_adj_facts : icmp_adjV.m_definitions = [icmp_adjDf] ∧
    RM.find (init (df_instrs icmp_adjDf)) (ocfg_map (blks (df_instrs icmp_adjDf))) = some icmp_adjB0 ∧
    df_args icmp_adjDf = [] ∧
    ∃ m1 m2 c, icmp_adjB0.blk_code = mallocI8 pId m1 :: mallocI8 qId m2 :: c ∧ metadata_range m1 = none := by
  refine ⟨by unfold icmp_adjDf icmp_adjV; rfl, rfl, by unfold icmp_adjDf icmp_adjV; rfl, _, _, _, rfl, ?_⟩
  with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem modF4_icmp_adj : Equiv.Ops.MemInvInitF4.ModF4 (lower icmp_adjP) icmp_adjM where
  globals := by rw [lower_icmp_adj]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_icmp_adj]; decide +kernel
  nodup := by rw [lower_icmp_adj]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`icmp_adj` fails `AddrAdmissible`**: one of its two leading `malloc(8)` blocks is not 16-aligned
on Vellvm's run (`reach_bad_two_malloc8`). -/
theorem not_addrAdmissible_icmp_adj : ¬ AddrAdmissible icmp_adjP := fun h =>
  have ⟨hdf, hfind, hargs, m1, m2, c, hcode, hm1⟩ := icmp_adj_facts
  let ⟨F, x, hR, hB⟩ := reach_bad_two_malloc8 icmp_adjP icmp_adjM icmp_adjDf icmp_adjB0 modF4_icmp_adj
    (by rw [lower_icmp_adj]; decide +kernel) (by rw [lower_icmp_adj]; decide +kernel)
    (by rw [lower_icmp_adj]; decide +kernel) (by rw [lower_icmp_adj]; decide +kernel)
    (by rw [lower_icmp_adj, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold icmp_adjDf icmp_adjV; rfl) hargs hfind m1 m2 c hcode hm1
  h.2 F x hR hB

end Equiv.Whole.AARelocWitnessF6Adm

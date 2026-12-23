import Equiv.Whole.BadLogGlobalsReach
import Equiv.Whole.RunHypF3Reach
import Equiv.Differences.D0045
import Equiv.Whole.UBFreeF4

/-!
# `D-0045.ll`: a `BadRange` position on Vellvm's run, the rule-6 witness of `AccessInRange64`

`differences/D-0045.ll` is `%x = alloca i32, align 4; store i32 42, ptr %x; %w1 = gep i8 %x, -2^63;
%w = gep i8 %w1, -2^63; %v = load i32, ptr %w; …`. It is in F4 (`inF4_d45`, kernel).

This is `RunHypF3Reach.not_accessInRange_d45` (over F3's `Reach`) moved to `Reach4`. The positions
start at `@main`'s real entry (`BadLogGlobalsReach.reach4_main0_entry`, so they carry the pin) and
continue by `VStep4` steps (`VStep` with `NoLibHead`). If `%x` is already outside `[0, 2^64)`, the
`store` is the `BadRange` access. Otherwise the `load` reads at `&x - 2^64 < 0`. No bound on `&x` is
assumed. `withLogG` changes only the log, which `BadRange` does not read.

LLVM2Lean returns `42` (`D0045.runL_d45`, offsets wrap mod `2^64`) and Vellvm's run is UB
(`D0045.obs_d45`). `AccessInRange64` is the premise that excludes this program. Standard axioms only.
-/

namespace Equiv.Whole.AccessRangeReach

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (withLogG Reach4)
open Equiv.Whole.RunHypF3Reach (d45P d45V lower_d45 d45Df d45b0 d45defs d45facts xId w1Id wId ptrT gepI c42
  i32 al4 nk_dvd4 hal4 alloca_step store_step alloca_al store_base gep_step ss_i32)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **D-0045.ll is in F4**, by the kernel. -/
theorem inF4_d45 : Equiv.Fragment.InF4 d45P := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_d45 : Equiv.Ops.MemInvInitF4.ModF4 (lower d45P) Equiv.Differences.D0045.d45M where
  globals := by rw [lower_d45]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_d45]; decide +kernel
  nodup := by rw [lower_d45]; decide +kernel
  noKernel := by decide +kernel

set_option maxRecDepth 100000 in
/-- **D-0045.ll reaches a `BadRange` position on Vellvm's run** (over `withLogG`): the `store`
through `%x` if `%x` is out of range, else the `load` through `%x - 2^64`. -/
theorem d45_reach_bad : ∃ F x, Reach4 d45P F x ∧ BadRange F (withLogG (lower d45P) x) := by
  obtain ⟨hfind, hlen, mdA, mdS, mdG1, mdG2, mdL, c, hcode⟩ := d45facts
  obtain ⟨F, x, hR, hx, -, -⟩ := BadLogGlobalsReach.reach4_main0_entry d45P
    Equiv.Differences.D0045.d45M d45Df d45b0 modF4_d45
    (by rw [lower_d45]; decide +kernel) (by rw [lower_d45]; decide +kernel)
    (by rw [lower_d45]; decide +kernel) (by rw [lower_d45]; decide +kernel)
    (by rw [lower_d45, d45defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; rfl) (List.eq_nil_of_length_eq_zero hlen) hfind
  let cL := ((IId (Name (string% "v")), INSTR_Load i32 (ptrT, EXP_Ident (ID_Local wId)) [al4]), mdL) :: c
  let cG2 := ((IId wId, gepI w1Id), mdG2) :: cL
  let cG1 := ((IId w1Id, gepI xId), mdG1) :: cG2
  let cS := ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) :: cG1
  have hxc : x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), mdA) :: cS := by
    rw [hx, hcode]; rfl
  -- the alloca
  let s := x.st
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add xId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have hrunA : RunsTo F (denote_instr ((IId xId, INSTR_Alloca i32 [al4]), mdA) x.top.va) s () s1 :=
    alloca_step F xId i32 [al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup xId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := lower d45P) (F := F) x.top _ _ x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  have hn0 : GlueF4.NoLibHead (lower d45P) ⟨x.top, x.callers, x.st, x.log⟩ := by
    intro i c' h
    have h' : x.top.code = i :: c' := h
    rw [hxc] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by rw [lower_d45]; with_unfolding_all rfl⟩
  let fr1 : VFrm := { x.top with code := cS }
  have hR1 : Reach4 d45P F ⟨fr1, x.callers, s1, log1⟩ :=
    hR.steps (.step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.refl _))
  by_cases hin : ¬ (0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64)
  · -- `%x` itself is out of range: the `store` is the bad access
    refine ⟨F, _, hR1, i32, _, ptrT, EXP_Ident (ID_Local xId), pv, addr, aid, rfl, ?_, rfl, ?_⟩
    · intro T O r _ k
      exact VRun_atom r _ _ k _ pv hlp
    · exact fun h => hin (by rw [ss_i32] at h; exact h)
  have hin : 0 ≤ addr.toInt ∧ addr.toInt + 4 ≤ 2 ^ 64 := Classical.not_not.1 hin
  -- the store
  obtain ⟨dv42, hv42⟩ : ∃ dv, atomVal (locals s1) (some i32) c42 = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv42 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c42) (ptrT, EXP_Ident (ID_Local xId)) [al4]), mdS) x.top.va)
      s1 () (σ2, s1.2) :=
    store_step F 0 i32 ptrT _ (EXP_Ident (ID_Local xId)) [al4] mdS x.top.va s1 _
      (addr, some [aid]) σ2 hv42 hlp (hal4 addr aid hdvd) hst
  have st2 := VStep.instr (q := lower d45P) (F := F) fr1 _ _ x.callers s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
  have hn1 : GlueF4.NoLibHead (lower d45P) ⟨fr1, x.callers, s1, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_d45]; with_unfolding_all rfl⟩
  -- the two `getelementptr`s
  let s2 : FusedS := (σ2, s1.2)
  have hl2 : Maps.lookup xId (locals s2) = some pv := hlp
  obtain ⟨a1, ha1, hg1⟩ := gep_step F w1Id xId mdG1 x.top.va s2 addr (some [aid]) hl2
  let s3 := withLocals s2 (Maps.add w1Id (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) (locals s2))
  have st3 := VStep.instr (q := lower d45P) (F := F) { fr1 with code := cG1 } _ _ x.callers s2 s3 log1 log1 rfl rfl hg1 rfl
  have hn2 : GlueF4.NoLibHead (lower d45P) ⟨{ fr1 with code := cG1 }, x.callers, s2, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_d45]; with_unfolding_all rfl⟩
  have hl3 : Maps.lookup w1Id (locals s3) = some (DVALUE_Base (DVALUE_Pointer (a1, some [aid]))) := by
    simp only [s3, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  obtain ⟨a2, ha2, hg2⟩ := gep_step F wId w1Id mdG2 x.top.va s3 a1 (some [aid]) hl3
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s4 := withLocals s3 (Maps.add wId pw (locals s3))
  have st4 := VStep.instr (q := lower d45P) (F := F) { fr1 with code := cG2 } _ _ x.callers s3 s4 log1 log1 rfl rfl hg2 rfl
  have hn3 : GlueF4.NoLibHead (lower d45P) ⟨{ fr1 with code := cG2 }, x.callers, s3, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by rw [lower_d45]; with_unfolding_all rfl⟩
  have hl4 : Maps.lookup wId (locals s4) = some pw := by
    simp only [s4, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  have hR4 : Reach4 d45P F ⟨{ fr1 with code := cL }, x.callers, s4, log1⟩ :=
    hR1.steps (.step ⟨.inl ⟨st2, hn1⟩, rfl⟩ (.step ⟨.inl ⟨st3, hn2⟩, rfl⟩
      (.step ⟨.inl ⟨st4, hn3⟩, rfl⟩ (.refl _))))
  refine ⟨F, _, hR4, i32, _, ptrT, EXP_Ident (ID_Local wId), pw, a2, aid, rfl, ?_, rfl, ?_⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw hl4
  · intro ⟨h, _⟩
    omega

/-- **Mutation** (rule 6): `D-0045.ll`, a real F4 program, violates `AccessInRange64`. -/
theorem not_accessInRange64_d45 : ¬ UBFreeF4.AccessInRange64 d45P := fun h =>
  let ⟨F, x, hR, hB⟩ := d45_reach_bad
  h F x hR hB

end Equiv.Whole.AccessRangeReach

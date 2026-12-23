import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.GlueF4
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.GInitF4

/-!
# Rule-6 instance of `VStep4`'s `VStep` alternative

`GlueF4.VStep4 q F x y := (VStep q F x y ∧ NoLibHead q x) ∨ LibCallStep F x y`. The mutation side
(`VStep4.not_vstep_intr`: at an intrinsic call head the `VStep` alternative is empty) is in
`GlueF4`. This file is the instance side: the restricted alternative admits real steps.

On `differences/D-0009.ll` (`%p = alloca i32`, `store i32 5, ptr %p`, `%v = load …`), Vellvm's
run takes two `VStep.instr` steps from main's entry (`RunHypF3Reach.not_alignedRun_d9`'s
construction, repeated here), and neither head (the `alloca`, the `store`) is an intrinsic call
(`NoLibHead`). So both are `VStep4` steps through `.inl`, and the `load`'s position is in
`Reach4 d9P` (`reach4_d9`), built from `runV` itself with no assumption on the run.

**The environment conjunct**: `VStep4` also requires `y.st.2.2 = x.st.2.2`.
Instance: `reach4_d9`'s two real steps meet it by `rfl` (an `alloca` and a `store` leave the global
environment alone), and `Reach4.genv_eq` applies to the `load`'s position (`genv_d9`). Mutation
(`ghost_genv_d9`): at that same reachable position, a target that agrees with the position in
everything (frame, callers, memory, locals, log) except one rebinding of the global environment,
which is what the ghost `VStep.call` reaches through a silently diverging callee (its call-time
state `s1` is unconstrained), is not a `VStep4` step, whatever `VStep`'s premises admit.
Standard axioms only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Equiv.Whole.VStep4Examples

open Equiv.Whole.RunHypF3Reach
open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead libIntr? libIO?)

/-- **`VStep4`'s `VStep` alternative is not empty on a real file**: from main's entry on
`differences/D-0009.ll`, the `alloca` and the `store` are `VStep4` steps through
`VStep ∧ NoLibHead`, and the `load`'s position is in `Reach4 d9P`. -/
theorem reach4_d9 : ∃ F x0 x1 x2, VStep (lower d9P) F x0 x1 ∧ NoLibHead (lower d9P) x0 ∧
    VStep (lower d9P) F x1 x2 ∧ NoLibHead (lower d9P) x1 ∧ VStep4 (lower d9P) F x0 x1 ∧
    VStep4 (lower d9P) F x1 x2 ∧ Reach4 d9P F x2 := by
  have hrv : runV d9P = interpreter [string.ofString "todo"] (link_all [d9P] []) :=
    congrArg (fun a => interpreter [a] (link_all [d9P] [])) (by decide +kernel)
  have hnd : ((d9V.m_declarations ++ d9V.m_definitions.map df_prototype).map dc_name ++
      d9V.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [d9P] []) d9V d9Df lower_d9
      (by decide +kernel) hnd
      (by rw [d9defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [d9defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 d9V s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨hfind, hlen, mdA, mdS, mdL, c, hcode⟩ := d9facts
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args d9Df) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry d9V F fv (mainArgs pa) s0 ⟨entryFrm d9Df d9b0 (some va), [], s, fun _ => none⟩ :=
    ⟨d9Df, d9b0, bs, [], allocaSt σp, allocaSt σp, va, by rw [d9defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  -- the alloca
  have hAl := alloca_al i32 4 s.1 rfl
  generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
  generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else none
  have hrunA : RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al4]), mdA) (some va)) s () s1 :=
    alloca_step F pId i32 [al4] mdA (some va) rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := d9V) (F := F) (entryFrm d9Df d9b0 (some va)) _ _ [] s s1 (fun _ => none) log1
    (by show d9b0.blk_code = _; rw [hcode]; rfl) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the store
  obtain ⟨dv5, hv5⟩ : ∃ dv, atomVal (locals s1) (some i32)
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5))) = some (DVALUE_Base dv) := ⟨_, rfl⟩
  have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
      ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
    intro i hi
    rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
  obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv5 σ1 addr aid hown
  have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS) (some va)) s1 () (σ2, s1.2) :=
    store_step F 0 i32 (DTYPE_Base DTYPE_Pointer) _ (EXP_Ident (ID_Local pId)) [al4] mdS (some va) s1 _
      (addr, some [aid]) σ2 hv5 hlp (hal4 addr aid hdvd) hst
  let fr1 : VFrm := { entryFrm d9Df d9b0 (some va) with code := ((IVoid 0, INSTR_Store (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5)))
        (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al4]), mdS) :: ((IId (Name (string% "v")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8]), mdL) :: c }
  have st2 := VStep.instr (q := d9V) (F := F) fr1 _ _ [] s1 (σ2, s1.2) log1 log1 rfl rfl hrunS rfl
  let x2 : VPos := ⟨{ fr1 with code := ((IId (Name (string% "v")), INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [al8]), mdL) :: c }, [], (σ2, s1.2), log1⟩
  have hn0 : NoLibHead d9V ⟨entryFrm d9Df d9b0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : d9b0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1; exact ⟨rfl, by with_unfolding_all rfl⟩
  have hn1 : NoLibHead d9V ⟨fr1, [], s1, log1⟩ := by
    intro i c' h
    injection h with h1; subst h1; exact ⟨rfl, by with_unfolding_all rfl⟩
  rw [lower_d9]
  refine ⟨F, _, _, x2, st1, hn0, st2, hn1, ⟨.inl ⟨st1, hn0⟩, rfl⟩, ⟨.inl ⟨st2, hn1⟩, rfl⟩, ?_⟩
  exact ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_d9 ▸ hx0,
    lower_d9 ▸ .step ⟨.inl ⟨st1, hn0⟩, rfl⟩ (.step ⟨.inl ⟨st2, hn1⟩, rfl⟩ (.refl _)), lower_d9 ▸ .inr ⟨hpin4, hV⟩,
    Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_d9 ▸ ⟨hV, ⟨hnull, htab⟩, hlib, rfl⟩⟩

/-- **Rule 6, instance side of the environment conjunct**: the `load`'s position of `reach4_d9`,
reached by two real `VStep4` steps, has its entry's global environment (`Reach4.genv_eq`). -/
theorem genv_d9 : ∃ F x2, Reach4 d9P F x2 ∧ ∃ fv a s0 x0, VMainEntry (lower d9P) F fv a s0 x0 ∧
    VSteps4 (lower d9P) F x0 x2 ∧ x2.st.2.2 = s0.2.2 := by
  obtain ⟨F, -, -, x2, -, -, -, -, -, -, hR⟩ := reach4_d9
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, hg⟩ := hR.genv_eq
  exact ⟨F, x2, hR, fv, a, s0, x0, he, hs, hg⟩

/-- A global environment changes under one of two rebindings of any name. -/
theorem genv_rebind_ne (k : raw_id) (m : Vellvm.Semantics.Handlers.Global.global_env) :
    ∃ v, Maps.add k v m ≠ m := by
  let a : dvalue := DVALUE_Base DVALUE_Poison
  let b : dvalue := DVALUE_Base DVALUE_None
  refine (Classical.em (Maps.add k a m = m)).elim (fun h => ⟨b, fun h' => ?_⟩) (fun h => ⟨a, h⟩)
  have h1 := Equiv.Ops.MainEntryF4.lookup_add_self k a m
  have h2 := Equiv.Ops.MainEntryF4.lookup_add_self k b m
  rw [h] at h1; rw [h'] at h2; rw [h1] at h2
  simp [a, b] at h2

/-- **Rule 6, mutation side of the environment conjunct**: at the reachable `load` position of
`reach4_d9`, the target that differs from it only by a rebinding of the global environment (the
ghost `VStep.call`'s target through a silently diverging callee, whose call-time state is
unconstrained) is not a `VStep4` step. -/
theorem ghost_genv_d9 : ∃ F x2 y, Reach4 d9P F x2 ∧ y.top = x2.top ∧ y.callers = x2.callers ∧
    y.st.1 = x2.st.1 ∧ y.st.2.1 = x2.st.2.1 ∧ y.log = x2.log ∧ ¬ VStep4 (lower d9P) F x2 y := by
  obtain ⟨F, -, -, x2, -, -, -, -, -, -, hR⟩ := reach4_d9
  obtain ⟨v, hv⟩ := genv_rebind_ne (Name (string.ofString "main")) x2.st.2.2
  exact ⟨F, x2, ⟨x2.top, x2.callers, (x2.st.1, (x2.st.2.1, Maps.add _ v x2.st.2.2)), x2.log⟩, hR,
    rfl, rfl, rfl, rfl, rfl, Equiv.Whole.GlueF4.VStep4.not_genv_change hv⟩

end Equiv.Whole.VStep4Examples

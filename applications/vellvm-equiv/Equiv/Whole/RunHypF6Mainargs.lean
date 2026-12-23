import Equiv.Whole.GlueF6FullRet1

/-!
# `RunHypF6` on `mainargs.ll`, through the template

`mainargs.ll` (`stage0/fidelity/mainargs.ll`)
is `define i32 @main(i32 %argc, ptr %argv) { ret i32 %argc }`: one block with empty code and a
`ret` terminator, so its `RunHypF6` goes through the template `RunHypTplF6.runHypF6_of_tpl` exactly
as `GlueF6FullRet1.runHypF6_ret1` does for `ret1.ll`:

* `maLayout`: `@main` is `argcDf`, its entry block `maB0` and `bs = [maB0]`, with no instruction.
* `maI`: the trivial table; `TplJump` is void (`ret` never jumps).
* every reached position has empty code, so `GlueF6FullRet1.headOk_nil` gives `HeadOk` there.
* `notBadPlaceInit_ma`: `AddrAdmissible`'s initialisation half. There is no global, and `@main`'s
  address is below `lowBound` (so below `argvLow`). The argument registers of `@main` are not part
  of `BadPlaceInit`, which reads only globals and function addresses.
* `runHypF6_mainargs : RunHypF6 mainargsP`.

This is the `RunHypF6` premise for
`ArgvStrAvoidStartExamples.startAvAt_mainargs`.
-/

namespace Equiv.Whole.RunHypF6Mainargs
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
open Equiv.Whole.RunHypTplF6
open Equiv.Whole.GlueF6FullRet1 (headOk_nil)
open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsV mainargsM lower_mainargs)
open Equiv.Ops.MemInvInitMainExamples (argcDf mainargs_defs)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The layout -/

/-- `mainargs.ll`'s entry (and only) block. -/
def maB0 : block dtyp := (blks (df_instrs argcDf))[0]!

set_option maxRecDepth 10000 in
theorem ma_facts : RM.find (init (df_instrs argcDf)) (ocfg_map (blks (df_instrs argcDf))) = some maB0 ∧
    maB0.blk_code = [] ∧ ∃ iid t op md, maB0.blk_term = ((iid, TERM_Ret (t, op)), md) :=
  ⟨by unfold maB0 argcDf mainargsV; rfl, by unfold maB0 argcDf mainargsV; rfl, _, _, _, _, by unfold maB0 argcDf mainargsV; rfl⟩

/-- **`mainargs.ll`'s layout**: one block, `maB0`, with no instruction. -/
def maLayout : Layout mainargsP where
  df := argcDf
  b0 := maB0
  bs := [maB0]
  defs := by rw [lower_mainargs]; exact mainargs_defs
  find0 := ma_facts.1
  mem0 := List.mem_singleton_self _
  nouser := fun b hb i hi => by
    rw [List.mem_singleton] at hb; subst hb; rw [ma_facts.2.1] at hi; cases hi

/-- **`mainargs.ll`'s table**: trivial. -/
def maI (_ : block dtyp) (_ : Nat) (_ : VPos) : Prop := True

theorem ma_entry : TplEntry maLayout maI := fun _ _ _ _ _ _ _ _ => trivial

theorem ma_instr : TplInstr maLayout maI := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial

theorem ma_jump : TplJump maLayout maI := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [maB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨-, -, iid, t, op, md, hret⟩ := ma_facts
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **Every reached position of `mainargs.ll` satisfies the template invariant.** -/
theorem reach_ma_tpl : ∀ F x, Reach6 mainargsP F x → TInv maLayout maI x :=
  reach6_tpl maLayout maI ma_entry ma_instr
    (tplLib_of_callFree maLayout (fun b hb i hi => by
      have hb : b ∈ [maB0] := hb
      rw [List.mem_singleton] at hb; subst hb; rw [ma_facts.2.1] at hi; cases hi) maI) ma_jump

/-! ## Module initialisation -/

set_option maxRecDepth 100000 in
theorem modF4_ma : Equiv.Ops.MemInvInitF4.ModF4 (lower mainargsP) mainargsM where
  globals := by rw [lower_mainargs]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_mainargs]; decide +kernel
  nodup := by rw [lower_mainargs]; decide +kernel
  noKernel := by decide +kernel

theorem lowBound_ma : Equiv.Ops.MemInvInitF4.lowBound (lower mainargsP) < 100 := by
  rw [lower_mainargs]; decide +kernel

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `mainargs.ll`**: no global, and `@main`'s address is below
`lowBound`. As `F6RunHypInstClauses.notBadPlaceInit_so`. -/
theorem notBadPlaceInit_ma (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower mainargsP) F s0 a) : ¬ BadPlaceInit (lower mainargsP) s0 := by
  have hba : mcfg_block_addresses (lower mainargsP) = [] := by rw [lower_mainargs]; decide +kernel
  have hni : ∀ d ∈ (lower mainargsP).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
    rw [lower_mainargs]; decide +kernel
  have hdecl : (lower mainargsP).m_declarations = [] := by rw [lower_mainargs]; decide +kernel
  have hglob : (lower mainargsP).m_globals = [] := by rw [lower_mainargs]; decide +kernel
  have hdefs : (lower mainargsP).m_definitions = [argcDf] := by rw [lower_mainargs, mainargs_defs]
  have hE :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [mainargsP] []) (lower mainargsP)
      argcDf rfl hba modF4_ma.nodup hni (by rw [hglob]; decide) (by rw [hglob]; decide)
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf modF4_ma.globals modF4_ma.ok)
      (by rw [hdefs]; exact List.mem_singleton_self _)
      (by rw [Equiv.Sim.VMainF1.main_str]; unfold argcDf mainargsV; rfl)
  obtain ⟨F1, fv1, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ := hE
  obtain rfl := GlueF4.vpre_det hV hP.1
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_ma hba hV
  have hlb := lowBound_ma
  rintro (⟨pre, g, post, -, -, -, -, hg, -⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · rw [hglob] at hg; simp at hg
  · rw [hdecl, hdefs] at hf
    simp only [List.map_cons, List.map_nil, List.mem_singleton, List.not_mem_nil, or_false] at hf
    subst hf
    have hm : (dc_name (df_prototype argcDf), DTYPE_Base DTYPE_Pointer) ∈
        Equiv.Ops.MainEntryF4.declTab ((lower mainargsP).m_declarations ++
          (lower mainargsP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower mainargsP).m_globals := by
      rw [hdecl, hdefs, hglob]
      have hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype argcDf)) = false :=
        hni _ (by rw [hdefs]; exact List.mem_singleton_self _)
      simp [Equiv.Ops.MainEntryF4.declTab, Equiv.Ops.MainEntryF4.globTab, hi]
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨mb, hmb⟩ := how 0 (by decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
    rcases hbad with h | h
    · unfold argvLow at h; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩

/-! ## `RunHypF6` -/

/-- **`RunHypF6` on `mainargs.ll`**, by the template: every reached position has empty code
(`reach_ma_tpl`), so `headOk_nil` gives every run clause there, clause 7 `NoInboundsWild`
included; `notBadPlaceInit_ma` gives the initialisation half of `AddrAdmissible`. -/
theorem runHypF6_mainargs : RunHypF6 mainargsP :=
  runHypF6_of_tpl maLayout maI reach_ma_tpl
    (fun _ x b k _ hb _ hcode _ => by
      have hb : b ∈ [maB0] := hb
      rw [List.mem_singleton] at hb; subst hb
      exact headOk_nil (by rw [hcode, ma_facts.2.1]; exact List.drop_nil))
    (fun F _ a s0 _ _ _ hP => notBadPlaceInit_ma F s0 a hP)

end Equiv.Whole.RunHypF6Mainargs

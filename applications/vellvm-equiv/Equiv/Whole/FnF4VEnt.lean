import Equiv.Whole.FnF4VInit
import Equiv.Whole.F4
import Equiv.Ops.MainEntryF4Call

/-!
# Vellvm's entry of a call, at F4

For `p` in F4 and a function `df` defined in `lower p` with name `f`, called with arguments `a`
that match its parameters in number, Vellvm's call `runVCall p dt f a` (`interpreter_gen`) reaches
`denote_mcfg F dt fv a` from the call's entry state `s0` (`VPreCall`), and then `f`'s entry
position `callPos df b0 s0 a`. That position is a `Reach4Call` position (`vent_F4`), at
which the run hypotheses `RunHypF4Call` apply.

* `vPreCall_exists`: the call's entry state exists (any F4 program).
* `vent_F4`: the `TauTo`, the function and library tables, the pins (`PinsCall`), `VFnEntry` at
  `callPos`, and `callPos ∈ Reach4Call`.
* `callPos` is `GlueF3.mainPosArgc` with the call's arguments: `mainPosArgc df b0 s0 pv =
  callPos df b0 s0 (mainArgs pv)` (`mainPosArgc_eq`, rfl).

With exactly as many arguments as parameters, the varargs struct is empty (`Run_function_va`'s
alloca/store of `{}`), as in `GlueF3.vMainEntry_argc`.
-/

namespace Equiv.Whole.FnF4VEnt

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.FnF4
open Equiv.Whole.RunHypF3 (FTab VPos entryFrm)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`f`'s entry position** when called from `s0` with `a` (as many arguments as parameters):
`f`'s first block, the empty varargs block at `callVa s0`, the state `callSt s0 df a`. -/
def callPos (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS)
    (a : List (dtyp × dvalue)) : VPos :=
  ⟨entryFrm df b0 (some (callVa s0)), [], callSt s0 df a, fun _ => none⟩

/-- `@main`'s `(argc, argv)` entry position is `callPos` at `mainArgs`. -/
theorem mainPosArgc_eq (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv : ptr) :
    Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv = callPos df b0 s0 (mainArgs pv) := rfl

/-- **`callPos` is `f`'s `VFnEntry` position** when the arguments match the parameters in number. -/
theorem vFnEntry_callPos (q : mcfg dtyp) (F : FTab) (f : String) (fv : dvalue) (s0 : FusedS)
    (a : List (dtyp × dvalue)) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hdf : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString f))
    (hfv : lookup_defn fv F = some (denote_function df))
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = a.length) :
    VFnEntry q F f fv a s0 (callPos df b0 s0 a) := by
  refine ⟨df, b0, List.zip (df_args df) a, [], _, _, _, hdf, hn, hfv, hb0,
    Equiv.Sim.VInstr.combine_lists_varargs_eq _ _ hlen, alloca_ok _, store_ok _ _, ?_⟩
  rfl

/-- **The call's entry state exists** for `p` in F4 (`CallInitFacts.pre`):
`build_global_environment` returns from `interpreter_gen`'s initial state. No defined function is
needed. -/
theorem vPreCall_exists (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    ∃ s0 : FusedS, VPreCall (Equiv.Corr.lower p) s0 := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨s0, r, -⟩ := Equiv.Ops.MainEntryF4.build_env_run (Equiv.Corr.lower p) (Equiv.Whole.BaFX.mcfg_ba_F4 p hp)
    _ (Equiv.Whole.EntryF4.nodup_of_F4D (Equiv.Corr.lower_F4 p hp)) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
    (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) Equiv.Ops.MemInvInitF4.ainv_initC
  exact ⟨s0, r⟩

/-- For `p` in F4 and `df` defined in `lower p` with name `f`, Vellvm's call of
`f` with `a` (as many arguments as `df`'s parameters) reaches `denote_mcfg F dt fv a` from the call's
entry state `s0`, with the call's pins (`PinsCall`: `VPreCall` and the arguments `a`), `f`'s table
entries, and `f`'s entry position `callPos df b0 s0 a`, which is a `Reach4Call` position. -/
theorem vent_F4 (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (dt : dtyp) (f : String) (a : List (dtyp × dvalue))
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hdf : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString f))
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = a.length) :
    ∃ (F : FTab) (fv : dvalue) (s0 : FusedS),
      TauTo (runVCall p dt f a) (ITree.bind (interp_mcfg (denote_mcfg F dt fv a) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      Equiv.Whole.GlueF1.FunTable (Equiv.Corr.lower p) F s0.2.2 ∧
      Equiv.Whole.GlueF4.LibTable (Equiv.Corr.lower p) F s0.2.2 ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      PinsCall (Equiv.Corr.lower p) a s0 a ∧
      VFnEntry (Equiv.Corr.lower p) F f fv a s0 (callPos df b0 s0 a) ∧
      Reach4Call p dt f a F (callPos df b0 s0 a) := by
  have hd := Equiv.Corr.lower_F4 p hp
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hnull, htab, hlib, -, -, -, -, -, hV⟩ :=
    Equiv.Ops.MainEntryF4.interpreter_call_entry_F4_runs (link_all [p] []) (Equiv.Corr.lower p) df rfl
      (Equiv.Whole.BaFX.mcfg_ba_F4 p hp) (Equiv.Whole.EntryF4.nodup_of_F4D hd)
      (Equiv.Whole.HniFX.hni_of_F4 p hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hdf dt _ hn a
  have hE := vFnEntry_callPos (Equiv.Corr.lower p) F f fv s0 a df b0 hdf hn hfv hb0 hlen
  have hP : PinsCall (Equiv.Corr.lower p) a s0 a := ⟨hV, rfl⟩
  exact ⟨F, fv, s0, h1, hfv, hchk, ⟨hnull, htab⟩, hlib, hfs, hls, hP, hE,
    fv, a, s0, _, h1, hE, .refl _, hP⟩

end Equiv.Whole.FnF4VEnt

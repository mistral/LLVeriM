import Equiv.Whole.F6TypingLocalsFitRet
import Equiv.Whole.F6TypingRetEval
import Equiv.Whole.F6TypingRetVoid
import Equiv.Whole.F6Cover
import Equiv.Whole.ExamplesRunF1


/-!
# Rule-6 instance of `RetStepFits`

An instance of `F6TypingLocalsFitRet.retStepFits` at a
real `ret` step, with a real caller. The program is `callchain.ll` (`ExamplesRunF1.callchainP`):
`@main` calls `@f(i32 4)`, `@f` calls `@g(i32 %x)` into `%a`, and `@g` computes
`%y = mul i32 %x, 3` and returns `%y`.

- `reach6_mainPos`: `@main`'s real entry is a `Reach6` position.
- `call6`: a call of a module-defined function is a `VStep6` (with its `CallPin`).
- `retStepFits_callchain`: three real F6 steps (`call @f`, `call @g`, `mul`) reach `@g`'s
  `ret i32 %y`, a `Reach6` position whose first caller is `@f`'s `%a = call i32 @g(…)`. Every
  premise of `RetStepFits` holds there: `TopOk` for `@g` (`%x ↦ 4`, `%y ↦ 12`), `CallerOk` for
  `@f` (`%x ↦ 4`), the terminator returns `i32 12`, and `@f`'s real continuation `callPost`
  writes `%a ↦ 12`. The conclusion is checked directly: `@f`'s locals `%a ↦ 12, %x ↦ 4` fit
  `@f`'s environment.
- `retStepFits_applied`: `retStepFits` (with `retEval`, `retVoid`, `CorrP`, `InF4` and `TyOkD` of
  `callchain.ll`) applied at that position.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.F6 Equiv.Whole.F6Typing
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Equiv.Whole.F6TypingLocalsFitRetExamples

open Equiv.Whole.ExamplesRunF1 (callchainP callchainV callchainM lower_callchain corrP_callchain)

def gDf : definition dtyp (cfg dtyp) := callchainV.m_definitions[0]!
def fDf : definition dtyp (cfg dtyp) := callchainV.m_definitions[1]!
def mainDf : definition dtyp (cfg dtyp) := callchainV.m_definitions[2]!
def gB0 : block dtyp := (blks (df_instrs gDf))[0]!
def fB0 : block dtyp := (blks (df_instrs fDf))[0]!
def mainB0 : block dtyp := (blks (df_instrs mainDf))[0]!

theorem ccdefs : callchainV.m_definitions = [gDf, fDf, mainDf] := by
  unfold gDf fDf mainDf callchainV; rfl

abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev rId : raw_id := Name (string% "r")
abbrev aId : raw_id := Name (string% "a")
abbrev xId : raw_id := Name (string% "x")
abbrev yId : raw_id := Name (string% "y")
abbrev args4 : List ((dtyp × exp dtyp) × List param_attr) :=
  [((i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))), [])]
abbrev argsX : List ((dtyp × exp dtyp) × List param_attr) := [((i32, EXP_Ident (ID_Local xId)), [])]
def md1 : List (metadata dtyp) := (mainB0.blk_code[0]!).2
def md2 : List (metadata dtyp) := (fB0.blk_code[0]!).2
def md3 : List (metadata dtyp) := (gB0.blk_code[0]!).2
def cm : code dtyp := mainB0.blk_code.tail
def cf : code dtyp := fB0.blk_code.tail
def v4 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 4))
def v12 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 12))
abbrev mulOp : exp dtyp := OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local xId))
  (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D3)))

theorem cc_facts :
    RM.find (init (df_instrs mainDf)) (ocfg_map (blks (df_instrs mainDf))) = some mainB0 ∧
    RM.find (init (df_instrs fDf)) (ocfg_map (blks (df_instrs fDf))) = some fB0 ∧
    RM.find (init (df_instrs gDf)) (ocfg_map (blks (df_instrs gDf))) = some gB0 ∧
    df_args mainDf = [] ∧ df_args fDf = [xId] ∧ df_args gDf = [xId] ∧
    dc_name (df_prototype mainDf) = Name (string.ofString "main") ∧
    dc_name (df_prototype fDf) = Name (string% "f") ∧ dc_name (df_prototype gDf) = Name (string% "g") ∧
    mainB0.blk_code = ((IId rId, INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f")))) args4 [] []), md1) :: cm ∧
    fB0.blk_code = ((IId aId, INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "g")))) argsX [] []), md2) :: cf ∧
    gB0.blk_code = [((IId yId, INSTR_Op mulOp), md3)] ∧
    (∃ mdt, gB0.blk_term = ((IVoid 0, TERM_Ret (i32, EXP_Ident (ID_Local yId))), mdt)) ∧
    metadata_range md1 = none ∧ metadata_range md2 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [Equiv.Sim.VMainF1.main_str]; rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨_, rfl⟩, rfl, rfl⟩

theorem v4_val (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i32) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))) = some v4 := rfl

theorem mul_val (l : Vellvm.Semantics.Handlers.Local.local_env) (h : Maps.lookup xId l = some v4) :
    Equiv.Sim.InstrF2.opVal2 l mulOp = some (Vellvm.Semantics.EOU.raise_ret v12) := by
  simp [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, h]
  rfl

theorem lookup_empty (z : raw_id) : Maps.lookup z (Maps.empty : Vellvm.Semantics.Handlers.Local.local_env) = none := by
  simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find, Vellvm.Syntax.RawIdMaps.RM.empty]

theorem lookup_one {z b : raw_id} {vb w : dvalue}
    (h : Maps.lookup z (Maps.add b vb (Maps.empty : Vellvm.Semantics.Handlers.Local.local_env)) = some w) :
    z = b ∧ w = vb := by
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i hb; cases h; exact ⟨hb.symm, rfl⟩
  · rw [lookup_empty] at h; cases h

theorem lookup_two {z a b : raw_id} {va vb w : dvalue}
    (h : Maps.lookup z (Maps.add a va (Maps.add b vb
      (Maps.empty : Vellvm.Semantics.Handlers.Local.local_env))) = some w) :
    (z = a ∧ w = va) ∨ (z = b ∧ w = vb) := by
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i ha; cases h; exact .inl ⟨ha.symm, rfl⟩
  · exact .inr (lookup_one h)

set_option maxRecDepth 100000 in
theorem envTy_g : envTy (tyEnv (lower callchainP) gDf) xId = some i32 ∧
    envTy (tyEnv (lower callchainP) gDf) yId = some i32 := by
  rw [lower_callchain]; exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem envTy_f : envTy (tyEnv (lower callchainP) fDf) xId = some i32 ∧
    envTy (tyEnv (lower callchainP) fDf) aId = some i32 := by
  rw [lower_callchain]; exact ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem live_fg : liveD (lower callchainP) fDf = true ∧ liveD (lower callchainP) gDf = true := by
  rw [lower_callchain]; exact ⟨by decide +kernel, by decide +kernel⟩

theorem fits_v4 : fitsD i32 v4 = true := rfl
theorem fits_v12 : fitsD i32 v12 = true := rfl


/-! ## `@main`'s entry -/

/-- `@main`'s entry position at the entry state `s` with its `va_start` pointer `va`. -/
def mainPos (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) : VPos :=
  ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩

set_option maxRecDepth 100000 in
/-- **`@main`'s entry on `callchain.ll` is a `Reach6` position**, at a state whose global
environment binds `@f` and `@g` to their function values. -/
theorem reach6_mainPos : ∃ F s va fvF fvG, Reach6 callchainP F (mainPos s va) ∧
    Maps.lookup (Name (string% "f")) s.2.2 = some fvF ∧ lookup_defn fvF F = some (denote_function fDf) ∧
    Maps.lookup (Name (string% "g")) s.2.2 = some fvG ∧ lookup_defn fvG F = some (denote_function gDf) := by
  obtain ⟨hfM, -, -, hargs, -, -, hnM, hnF, hnG, -⟩ := cc_facts
  have hrv : runV callchainP = interpreter [string.ofString "todo"] (link_all [callchainP] []) :=
    congrArg (fun a => interpreter [a] (link_all [callchainP] [])) (by decide +kernel)
  have hnd : ((callchainV.m_declarations ++ callchainV.m_definitions.map df_prototype).map dc_name ++
      callchainV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [callchainP] []) callchainV mainDf
      lower_callchain (by decide +kernel) hnd
      (by rw [ccdefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [ccdefs]; simp) hnM
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args mainDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    rw [hargs]; rfl
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 callchainV s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨fvF, hfvF, hlkF⟩ := hds fDf (by rw [ccdefs]; simp)
  obtain ⟨fvG, hfvG, hlkG⟩ := hds gDf (by rw [ccdefs]; simp)
  let s := callStV s0 σ2 []
  have hx0 : VMainEntry callchainV F fv (mainArgs pa) s0 (mainPos s va) :=
    ⟨mainDf, mainB0, [], mainArgs pa, σ1, σ2, va, by rw [ccdefs]; simp, hnM, hfv, hfM, hcomb,
      hal', hst, rfl⟩
  refine ⟨F, s, va, fvF, fvG, ?_, by rw [← hnF]; exact hfvF, hlkF, by rw [← hnG]; exact hfvG, hlkG⟩
  exact ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_callchain ▸ hx0, .refl _,
    lower_callchain ▸ .inr ⟨hpin4, hV⟩,
    Equiv.Whole.GlueF4.genvPin_nil (by rw [lower_callchain]; rfl) _, ⟨_, rfl⟩,
    lower_callchain ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩

/-! ## The steps -/

/-- **A call of a module-defined function is an F6 step** (`VStep.call`, with its `CallPin`). -/
theorem call6 {F : FTab} (fr : VFrm) (cs : List VCaller) (s : FusedS) (log : N → Option LogE)
    {id : instr_id} {nm : string} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {md : List (metadata dtyp)} {c : code dtyp} {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    {fv : dvalue} {dvs : List dvalue}
    (hc : fr.code = ((id, INSTR_Call (i32, EXP_Ident (ID_Global (Name nm))) args [] []), md) :: c)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic nm = none)
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, INSTR_Call (i32, EXP_Ident (ID_Global (Name nm))) args [] []), md) = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true)
    (hdvs : args.mapM (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some dvs)
    (hev : Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 s dv) args dvs)
    (hfv : Maps.lookup (Name nm) s.2.2 = some fv) (hlk : lookup_defn fv F = some (denote_function dfg))
    (hmem : dfg ∈ callchainV.m_definitions) (hname : dc_name (df_prototype dfg) = Name nm)
    (hfind : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0) :
    VStep6 (lower callchainP) F ⟨fr, cs, s, log⟩
      ⟨entryFrm dfg b0 (some (callVa s)),
        ⟨{ fr with code := c }, Equiv.Sim.Call.callPost id i32 [] md, s⟩ :: cs,
        callSt s dfg (Equiv.Sim.Call.callArgs args dvs), log⟩ := by
  rw [lower_callchain]
  refine ⟨.inl ⟨VStep.call fr _ c cs s s log _ _ _ _ _ dfg b0 hc rfl
    (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r id i32 nm args [] md fr.va hint hpa rfl k s dvs fv
      hdvs hfv) hlk hmem (by rw [hname]; exact hfv) hfind, ?_, ?_⟩, rfl⟩
  · intro i c' h
    rw [hc] at h; cases h
    exact ⟨hlib, Equiv.Whole.GlueF4.libIO?_nil rfl _⟩
  · intro i c' h _
    rw [hc] at h; cases h
    exact ⟨id, i32, args, [], [], md, dvs, dfg, b0, by rw [hname], hmem, hfind, hev, rfl⟩

/-! ## The real return of `@g` into `@f` -/

/-- `@f`'s locals at its entry: `%x ↦ 4`. -/
theorem locals_fEntry (s : FusedS) :
    locals (callSt s fDf (Equiv.Sim.Call.callArgs args4 [v4])) = Maps.add xId v4 Maps.empty := rfl

/-- `@g`'s locals at its entry: `%x ↦ 4`. -/
theorem locals_gEntry (s : FusedS) :
    locals (callSt s gDf (Equiv.Sim.Call.callArgs argsX [v4])) = Maps.add xId v4 Maps.empty := rfl

theorem lookup_x (l : Vellvm.Semantics.Handlers.Local.local_env) (h : l = Maps.add xId v4 Maps.empty) :
    Maps.lookup xId l = some v4 := by
  rw [h]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Rule-6 instance of `RetStepFits`** (`F6TypingLocalsFitRet.retStepFits`) at a real `ret` of
`callchain.ll`. From `@main`'s real entry, three real
F6 steps (`call @f(i32 4)`, `@f`'s `call @g(i32 %x)`, `@g`'s `%y = mul i32 %x, 3`) reach `@g`'s
`ret i32 %y`, a `Reach6` position `x` whose top frame is `@g`'s and whose first caller is `@f`'s
`%a = call i32 @g(…)`. Every premise of `RetStepFits` is met there by the real return of
`i32 12` and `@f`'s real continuation `callPost`. The conclusion is exercised: after the return,
`%a` is bound to `i32 12`, and `@f`'s locals fit `@f`'s environment (`%a : i32`). -/
theorem retStepFits_callchain : ∃ F x c cs s3, Reach6 callchainP F x ∧ x.callers = c :: cs ∧
    TopOk (lower callchainP) x gDf ∧ CallerOk (lower callchainP) (dc_name (df_prototype gDf)) c fDf ∧
    x.top.code = [] ∧ RunsTo F (denote_terminator x.top.term) x.st (.inr v12) x.st ∧
    RunsTo F (c.kV (.inr v12)) (retSt c.st x.st initial_frame) () s3 ∧
    EnvFits (tyEnv (lower callchainP) fDf) (locals s3) ∧ Maps.lookup aId (locals s3) = some v12 := by
  obtain ⟨hfM, hfF, hfG, -, -, -, -, hnF, hnG, hcM, hcF, hcG, ⟨mdt, hterm⟩, hr1, hr2⟩ := cc_facts
  obtain ⟨F, s, va, fvF, fvG, hR, hlF, hkF, hlG, hkG⟩ := reach6_mainPos
  have hint : ∀ nm : string, nm = string% "f" ∨ nm = string% "g" →
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic nm = none := by
    rintro nm (rfl | rfl) <;> decide +kernel
  -- (1) `@main`: `%r = call i32 @f(i32 4)`
  have st1 := call6 (F := F) (mainPos s va).top [] s (fun _ => none) (dvs := [v4]) hcM
    (hint _ (.inl rfl)) rfl rfl rfl (.cons (fun r _ k => VRun_atom r _ _ k _ v4 rfl) .nil) hlF hkF
    (by rw [ccdefs]; simp) hnF hfF
  let s1 := callSt s fDf (Equiv.Sim.Call.callArgs args4 [v4])
  have hx1 : Maps.lookup xId (locals s1) = some v4 := lookup_x _ (locals_fEntry s)
  -- (2) `@f`: `%a = call i32 @g(i32 %x)`
  let cMain : VCaller := ⟨{ (mainPos s va).top with code := cm }, Equiv.Sim.Call.callPost (IId rId) i32 [] md1, s⟩
  have st2 := call6 (F := F) (entryFrm fDf fB0 (some (callVa s))) [cMain] s1 (fun _ => none) (dvs := [v4])
    hcF (hint _ (.inr rfl)) rfl rfl (by simp [atomVal, hx1])
    (.cons (fun r _ k => VRun_atom r _ _ k _ v4 (by simp [atomVal, hx1])) .nil)
    hlG hkG (by rw [ccdefs]; simp) hnG hfG
  let s2 := callSt s1 gDf (Equiv.Sim.Call.callArgs argsX [v4])
  have hx2 : Maps.lookup xId (locals s2) = some v4 := lookup_x _ (locals_gEntry s1)
  -- (3) `@g`: `%y = mul i32 %x, 3`
  let s3 := withLocals s2 (Maps.add yId v12 (locals s2))
  let cF : VCaller :=
    ⟨{ entryFrm fDf fB0 (some (callVa s)) with code := cf }, Equiv.Sim.Call.callPost (IId aId) i32 [] md2, s1⟩
  have st3 := Equiv.Whole.F6Mutations.vstep6_instr (q := lower callchainP)
    (entryFrm gDf gB0 (some (callVa s1))) _ [] [cF, cMain] s2 s3 (fun _ => none) (fun _ => none) hcG rfl
    (_root_.op2_run F yId mulOp md3 _ s2 v12 (mul_val _ hx2)) rfl ⟨rfl, rfl⟩ rfl
  let xR : VPos := ⟨{ entryFrm gDf gB0 (some (callVa s1)) with code := [] }, [cF, cMain], s3, fun _ => none⟩
  have hR3 : Reach6 callchainP F xR :=
    Equiv.Whole.F6Mutations.Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  refine ⟨F, xR, cF, [cMain],
    Equiv.Sim.Call.callWrite (IId aId) v12 (retSt cF.st xR.st initial_frame), hR3, rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · -- `@g`'s frame is typed: `%x ↦ 4`, `%y ↦ 12`
    refine ⟨by rw [lower_callchain, ccdefs]; simp, rfl, live_fg.2, reachIds_init _ _, ?_⟩
    intro z w t hl ht
    have hl' : Maps.lookup z (Maps.add yId v12 (Maps.add xId v4
        (Maps.empty : Vellvm.Semantics.Handlers.Local.local_env))) = some w := by
      rw [← locals_gEntry s1]; exact hl
    rcases lookup_two hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [envTy_g.2] at ht; cases ht; exact fits_v12
    · rw [envTy_g.1] at ht; cases ht; exact fits_v4
  · -- `@f`'s caller frame: `%x ↦ 4`, at `%a = call i32 @g(i32 %x)`
    refine ⟨by rw [lower_callchain, ccdefs]; simp, rfl, live_fg.1, reachIds_init _ _, ?_,
      IId aId, i32, argsX, [], [], md2, fB0, hfF, by rw [hnG, hcF]; exact List.mem_cons_self, rfl⟩
    intro z w t hl ht
    rw [locals_fEntry] at hl
    obtain ⟨rfl, rfl⟩ := lookup_one hl
    rw [envTy_f.1] at ht; cases ht; exact fits_v4
  · -- `ret i32 %y` returns `i32 12`
    intro T O r _ k
    show TauTo (r.run (ITree.bind (denote_terminator gB0.blk_term) k) _) _
    rw [hterm]
    exact VRun_term_ret r _ _ _ mdt k _ v12 (by simp only [atomVal]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  · -- `@f`'s continuation writes `%a`
    intro T O r _ k
    exact Equiv.Sim.Call.VRun_call_post r (IId aId) i32 [] md2 rfl rfl hr2 k _ v12
  · -- `@f`'s locals after the return: `%a ↦ 12`, `%x ↦ 4`
    intro z w t hl ht
    have hl' : Maps.lookup z (Maps.add aId v12 (Maps.add xId v4
        (Maps.empty : Vellvm.Semantics.Handlers.Local.local_env))) = some w := by
      rw [← locals_fEntry s]; exact hl
    rcases lookup_two hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [envTy_f.2] at ht; cases ht; exact fits_v12
    · rw [envTy_f.1] at ht; cases ht; exact fits_v4
  · exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-- **`retStepFits` applied at the real return**: its premises at the position of
`retStepFits_callchain` are all discharged by that instance, so the theorem's conclusion is
obtained there (and agrees with the direct check above). -/
theorem retStepFits_applied : ∃ F x c cs s3, Reach6 callchainP F x ∧ x.callers = c :: cs ∧
    RunsTo F (c.kV (.inr v12)) (retSt c.st x.st initial_frame) () s3 ∧
    Maps.lookup aId (locals s3) = some v12 ∧ EnvFits (tyEnv (lower callchainP) fDf) (locals s3) := by
  obtain ⟨F, x, c, cs, s3, hR, hc, hT, hC, hcode, hterm, hpost, -, ha⟩ := retStepFits_callchain
  exact ⟨F, x, c, cs, s3, hR, hc, hpost, ha,
    retStepFits retEval retVoid callchainP callchainM
      F x c cs gDf fDf x.st s3 v12 initial_frame corrP_callchain (.inl F6Cover.inF4_callchain)
      F6TypingExamples.tyOk_callchain hR hc hT hC hcode hterm hpost⟩

end Equiv.Whole.F6TypingLocalsFitRetExamples


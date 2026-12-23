import Equiv.Whole.PrefixLockRetSpec
import Equiv.Whole.PrefixLockRetResume
import Equiv.Whole.PutsDefF4
import Equiv.Whole.ResumeMemLogExamples

/-!
# Rule 6 for `PrefixLockRetSpec.frame_callSpec`

`frame_callSpec` is applied once at a real
`Reach4` call, with every premise discharged on a real program, plus a mutation showing that the
conclusion `CallSpecOut` pins the returned value and state.

The program is `data/runhyp/puts_defined.ll` (`PutsDefF4.pdP`): `@puts` is *defined* as
`define i32 @puts(i32 %x) { ret i32 %x }`, and `@main` calls `@puts(i32 1)`. From `@main`'s real
entry, the call head takes the real `VStep.call` (as in `PutsDefF4.reach4_pd`), so the callee's entry
`calleeEntry putsDf putsB0 c [] s [(i32, 1)] log` is a `Reach4 pdP` position with one caller. The
callee's body is a single `ret i32 %x`, so the frame run is `FrameSteps.refl` and `hside`/`hinv` are
discharged by `frameSteps_ret_only` (no step of the frame leaves a `ret` position at the callee's
depth). `hr` is the real `ret` (`ResumeMemLogExamples.runsTo_ret`) and `hfm` holds with
`fm := initial_frame`, the frame `callSt` pushed.

* `pd_frame_callSpec`: the instance. The callee returns `1`, into `retSt s (callSt s putsDf args)
  initial_frame`.
* `callSpecOut_det`: `CallSpecOut` at a fixed call and start state determines its result and its end
  state (from `OutTo_ret_det` at `k := Ret`).
* `pd_not_callSpec_two` / `pd_callSpec_state`: the mutations. The same call cannot be specified as
  returning `2`, nor as returning into any state other than the one `frame_callSpec` names (e.g. a
  return state that kept the callee's locals frame or skipped the memory pop).

This instance's callee emits no output, so the output word of `CallSpecOut` is empty here; the
puts-in-callee instance (non-empty word) is separate.
`frame_callSpec` itself still rests on the open lemmas of `PrefixLockLocalsStep`, so `#print` of its
dependencies lists those stubs until they close.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

namespace Equiv.Whole.PrefixLockRetSpecExamples

open Equiv.Whole.RunHypF3Reach
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead LibCallStep OutTo)
open Equiv.Whole.PrefixLockRetSpec (CallSpecOut CallSide FrameSteps calleeEntry frame_callSpec OutTo_ret_det)
open Equiv.Whole.PrefixLockLocalsStep (isInvoke)
open Equiv.Whole.PutsDefF4

/-! ## Generic pieces -/

/-- **`CallSpecOut` is deterministic**: at a fixed call and start state, its result and end state
are unique (`OutTo_ret_det` at the continuation `Ret`). -/
theorem callSpecOut_det {ctx : CallE ~> CFGtop} {c : CallE (exc ⊕ dvalue)} {s : FusedS}
    {y y' : exc ⊕ dvalue} {s' s'' : FusedS}
    (h : CallSpecOut ctx c s y s') (h' : CallSpecOut ctx c s y' s'') : y = y' ∧ s' = s'' := by
  obtain ⟨w, hw⟩ := h (fun y => Ret y)
  obtain ⟨w', hw'⟩ := h' (fun y => Ret y)
  rw [VRun_ret] at hw hw'
  have e := OutTo_ret_det hw hw'
  cases e; exact ⟨rfl, rfl⟩

/-- **A frame that starts at a `ret` takes no step at its own depth**: from a position with empty
code whose terminator returns, the only `FrameSteps` target over its callers is itself (`VStep.ret`
pops below the frame's callers, the jump is refuted by `RunsTo.det`, and every other step needs a
head instruction). -/
theorem frameSteps_ret_only {q : mcfg dtyp} {F : FTab} {c : VCaller} {cs : List VCaller}
    {x0 x : VPos} {v : dvalue} {s2 : FusedS} (hc : x0.top.code = [])
    (hr : RunsTo F (denote_terminator x0.top.term) x0.st (.inr v) s2) (hcs : x0.callers = c :: cs)
    (h : FrameSteps q F (c :: cs) x0 x) : x = x0 := by
  cases h with
  | refl => rfl
  | step h1 h2 _ =>
    obtain ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩ := h1
    · cases hv with
      | instr fr i c' cs' s s' log log' hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | call fr i c' cs' s s1 log dt cc fv args kV dfg b0 hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | jump fr cs' s s' s'' log tgt b _ hj =>
        have e := (RunsTo.det hr hj).1; cases e
      | ret fr c' cs' s s2' s3 log v' fm _ _ _ _ =>
        simp only at hcs h2
        obtain ⟨-, rfl⟩ := List.cons.inj hcs
        obtain ⟨ext, he⟩ := h2
        have := congrArg List.length he
        simp at this; omega
    · cases hl with
      | intr fr i c' cs' s s' log log' n hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode
      | io fr i c' cs' s s1 s' log dt cc fv args kV ld bs hcode =>
        simp only at hc; rw [hc] at hcode; cases hcode

/-! ## The instance on `puts_defined.ll` -/

/-- The value `i32 1`. -/
def one32 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))
/-- The value `i32 2`. -/
def two32 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 2))

theorem one32_ne_two32 : one32 ≠ two32 := by
  intro h; unfold one32 two32 at h
  injection h with h; injection h with _ h
  exact absurd h (by decide +kernel)

theorem puts_code : putsB0.blk_code = [] := rfl
theorem puts_term : ∃ md, putsB0.blk_term =
    ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "x"))))), md) :=
  ⟨_, rfl⟩

/-- **`frame_callSpec` at a real `Reach4` call**: on `puts_defined.ll`,
the callee entry after `@main`'s real `call i32 @puts(i32 1)` is a `Reach4` position, and
`frame_callSpec`, with every premise discharged, specifies the call as returning `1` into
`retSt s (callSt s putsDf [(i32, 1)]) initial_frame`. -/
theorem pd_frame_callSpec : ∃ (F : FTab) (fv : dvalue) (s : FusedS) (c : VCaller)
    (log : N → Option LogE),
    Reach4 pdP F (calleeEntry putsDf putsB0 c [] s [(DTYPE_Base (DTYPE_I 32), one32)] log) ∧
    c.st = s ∧
    CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr one32)
      (retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame) := by
  have hrv : runV pdP = interpreter [string.ofString "todo"] (link_all [pdP] []) :=
    congrArg (fun a => interpreter [a] (link_all [pdP] [])) (by decide +kernel)
  obtain ⟨hfindM, hfindS, hlen, hnS, hnM, md, hcode⟩ := pdfacts
  have hnd : ((pdV.m_declarations ++ pdV.m_definitions.map df_prototype).map dc_name ++
      pdV.m_globals.map (·.g_ident)).Nodup := by decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, hds, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [pdP] []) pdV mainDf lower_pd
      (by decide +kernel) hnd
      (by rw [pddefs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by intro g hg; cases hg) (by intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by intro g hg; cases hg)
      (by rw [pddefs]; simp) hnM
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : Equiv.Whole.GlueF4.EntryPin4 pdV s0 :=
    Equiv.Whole.GlueF4.entryPin4_F3 rfl (by decide +kernel) (by decide +kernel) hV
  obtain ⟨fvS, hfvS, hlkS⟩ := hds putsDf (by rw [pddefs]; simp)
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  let va := allocaPtr σp
  let bs := List.zip (df_args mainDf) (mainArgs pa)
  let s := callStV s0 (allocaSt σp) bs
  have hx0 : VMainEntry pdV F fv (mainArgs pa) s0 ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ :=
    ⟨mainDf, mainB0, bs, [], allocaSt σp, allocaSt σp, va, by rw [pddefs]; simp, hnM, hfv, hfindM,
      combine_lists_varargs_eq _ _ (by rw [hlen]; rfl), alloca_ok σp, store_ok _ _, rfl⟩
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "puts") = none := by decide +kernel
  have hfv' : Maps.lookup (Name (string% "puts")) (globals s) = some fvS := by
    rw [← hnS]; exact hfvS
  have hdvs : ([((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])] :
      List ((dtyp × exp dtyp) × List param_attr)).mapM
      (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some [one32] := rfl
  have st1 := VStep.call (q := pdV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
    _ _ _ _ _ putsDf putsB0 (by show mainB0.blk_code = _; rw [hcode]) rfl
    (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) (string% "puts") _ [] md
      (some va) hint rfl rfl k s [one32] fvS hdvs hfv') hlkS (by rw [pddefs]; simp) hfvS hfindS
  have hn0 : NoLibHead pdV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : mainB0.blk_code = i :: c' := h
    rw [hcode] at h'
    injection h' with h1; subst h1
    exact ⟨by with_unfolding_all rfl, lower_pd ▸ pd_not_io md⟩
  have st4 : VStep4 pdV F _ _ := ⟨.inl ⟨st1, hn0⟩, rfl⟩
  have hR : Reach4 pdP F (calleeEntry putsDf putsB0
      ⟨{ (entryFrm mainDf mainB0 (some va)) with code := [] }, Equiv.Sim.Call.callPost (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) [] md, s⟩ [] s
      [(DTYPE_Base (DTYPE_I 32), one32)] (fun _ => none)) :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_pd ▸ hx0,
      (by rw [lower_pd]; exact Equiv.Whole.GlueF4.VSteps4.step st4 (.refl _)), lower_pd ▸ .inr ⟨hpin4, hV⟩,
      Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_pd ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩
  refine ⟨F, fvS, s, _, _, hR, rfl, ?_⟩
  -- the callee's `ret i32 %x`, at the entry state `callSt s putsDf [(i32, 1)]`
  obtain ⟨mdp, hterm⟩ := puts_term
  have hr : RunsTo F (denote_terminator putsB0.blk_term)
      (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) (.inr one32)
      (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) := by
    rw [hterm]; exact ResumeMemLogExamples.runsTo_ret F _ _ _ mdp _ _ rfl
  let c0 : VCaller := ⟨{ (entryFrm mainDf mainB0 (some va)) with code := [] }, Equiv.Sim.Call.callPost (IId (Name (string% "r"))) (DTYPE_Base (DTYPE_I 32)) [] md, s⟩
  have hside : ∀ x, FrameSteps (lower pdP) F (c0 :: [])
      (calleeEntry putsDf putsB0 c0 [] s [(DTYPE_Base (DTYPE_I 32), one32)] (fun _ => none)) x →
      CallSide (lower pdP) F x := by
    intro x hx
    rw [frameSteps_ret_only puts_code hr rfl hx]
    intro i c' _ _ _ _ _ _ _ hc
    exact absurd (puts_code.symm.trans hc) (by simp)
  have hinv : ∀ x, FrameSteps (lower pdP) F (c0 :: [])
      (calleeEntry putsDf putsB0 c0 [] s [(DTYPE_Base (DTYPE_I 32), one32)] (fun _ => none)) x →
      isInvoke x.top.term = false := by
    intro x hx
    rw [frameSteps_ret_only puts_code hr rfl hx]
    show isInvoke putsB0.blk_term = false
    rw [hterm]; rfl
  intro T k
  exact frame_callSpec (dt := DTYPE_Base (DTYPE_I 32)) (cc := anns_cconv ([] : List (annotation dtyp)))
    hlkS (CallGlue.check_callee_of_lookup hlkS hnull) (by decide +kernel) rfl rfl rfl rfl hfindS rfl
    (.refl _) hside hinv (Equiv.Whole.PrefixLockRetResume.reach4_libTable hR) rfl puts_code hr rfl k

/-! ## Mutations -/

/-- **The returned value is pinned**: no `CallSpecOut` specifies the same call (at the same `F`,
callee and start state as `pd_frame_callSpec`'s) as returning `2`, into any state. -/
theorem pd_not_callSpec_two {F : FTab} {fv : dvalue} {s s' : FusedS}
    (h : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr one32)
      (retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame)) :
    ¬ CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr two32) s' := by
  intro h'
  have e := (callSpecOut_det h h').1
  injection e with e
  exact one32_ne_two32 e

/-- **The return state is pinned**: any `CallSpecOut` of the same call returns into exactly
`retSt s (callSt s putsDf args) initial_frame`, so a return state that, e.g., kept the callee's
locals frame or the pushed memory frame is refuted. -/
theorem pd_callSpec_state {F : FTab} {fv : dvalue} {s s' : FusedS} {y : exc ⊕ dvalue}
    (h : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr one32)
      (retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame))
    (h' : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s y s') :
    y = .inr one32 ∧ s' = retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame := by
  obtain ⟨e1, e2⟩ := callSpecOut_det h h'
  exact ⟨e1.symm, e2.symm⟩

/-- In particular the caller's locals come back (`retSt` restores `s`'s locals stack): the
callee's argument frame (`%x = 1`) is not visible after the return. -/
theorem pd_callSpec_locals {F : FTab} {fv : dvalue} {s s' : FusedS} {y : exc ⊕ dvalue}
    (h : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr one32)
      (retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame))
    (h' : CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s y s') : s'.2.1 = s.2.1 := by
  rw [(pd_callSpec_state h h').2]; rfl

/-- **Rule-6 pairing, closed.** At the witnesses of `pd_frame_callSpec`, the call's spec returns
`1` (the instance) and does not return `2` into any state (the mutation). -/
theorem pd_callSpec_pair : ∃ (F : FTab) (fv : dvalue) (s : FusedS),
    CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr one32)
      (retSt s (callSt s putsDf [(DTYPE_Base (DTYPE_I 32), one32)]) initial_frame) ∧
    ∀ s', ¬ CallSpecOut (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) (anns_cconv ([] : List (annotation dtyp))) fv
      [(DTYPE_Base (DTYPE_I 32), one32)]) s (.inr two32) s' := by
  obtain ⟨F, fv, s, -, -, -, -, h⟩ := pd_frame_callSpec
  exact ⟨F, fv, s, h, fun _ => pd_not_callSpec_two h⟩

end Equiv.Whole.PrefixLockRetSpecExamples

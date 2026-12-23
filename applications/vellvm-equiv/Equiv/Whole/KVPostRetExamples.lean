import Equiv.Whole.PutsDefF4
import Equiv.Whole.KVPostCallPost
import Equiv.Whole.UBFreeF4VecPadOnlyRetR

/-!
# Non-vacuity of `KVPostRet`

`UBFreeF4VecPadOnly.KVPostRet F c fr s` is an implication over an actual
return from `fr` at `s` into the caller `c`. This file checks, on a real program, that the
implication is neither vacuous nor trivially true.

**(a) Instance** (`kvPostRet_pd`). The program is `data/runhyp/puts_defined.ll`
(`PutsDefF4.pdP`): `@main` calls the module-defined `@puts(i32 1)`, whose body is
`ret i32 %x`. From main's real entry, the real `VStep.call` reaches `@puts`'s entry `z`, a
`Reach4 pdP` position with one caller `c`, whose continuation is the call's own rest
`Sim.Call.callPost`. At `z`:
- `KVPostRet F c z.top z.st` holds (`KVPostCallPost.kvPost_callPost`, `kvPostRet_of_kvPost`);
- every premise of `KVPostRet` is realised by the real return: `z.top.code = []`, the terminator
  returns `v1` (`i32 1`), the popped memory frame is the callee's, and the caller's continuation
  runs to `callWrite %r v1`;
- the conclusion is exercised: `%r` is unbound in the caller and bound to `v1` afterwards, so
  only the `w = v` disjunct covers it.

**(b) Mutation** (`not_kvPostRet_mut`). The same position with the caller's continuation replaced
by `lwrite %r v0` (`i32 0`), a continuation that ignores the returned value: the same real return
satisfies the premises, and the continuation binds `%r ↦ v0`, which is neither the caller's binding
nor the returned value, so `KVPostRet` fails. In Vellvm a callee cannot touch the caller's locals
(`locals_retSt`), so the continuation is the only place `KVPostRet` can fail.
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
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option maxRecDepth 10000

namespace Equiv.Whole.KVPostRetExamples

open Equiv.Whole.PutsDefF4
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead)
open Equiv.Whole.UBFreeF4VecPadOnly (KVPostRet kvPostRet_of_kvPost)

/-- `%r`, the call's result. -/
abbrev rId : raw_id := Name (string% "r")
/-- `@puts`'s parameter `%x`. -/
abbrev xId : raw_id := Name (string% "x")
/-- The call's single argument, `i32 1`. -/
abbrev argL : List ((dtyp × exp dtyp) × List param_attr) :=
  [((DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))), [])]
/-- The call's metadata. -/
def mdM : List (metadata dtyp) := (mainB0.blk_code[0]!).2

/-- `i32 1` and `i32 0`. -/
def v1 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1))
def v0 : dvalue := DVALUE_Base (DVALUE_I 32 (Integers.repr 32 0))

theorem mainB0_code : mainB0.blk_code =
    [((IId rId, INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "puts"))))
      argL [] []), mdM)] := rfl

theorem mdM_range : metadata_range mdM = none := rfl

theorem putsB0_term : ∃ md, putsB0.blk_term =
    ((IVoid 0, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local xId))), md) := ⟨_, rfl⟩

theorem argL_vals (s : FusedS) :
    argL.mapM (fun p => atomVal (locals s) (some p.1.1) p.1.2) = some [v1] := rfl

theorem v0_ne_v1 : v0 ≠ v1 := by
  intro h
  simp only [v0, v1, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_I.injEq, heq_eq_eq, true_and] at h
  revert h; decide +kernel

/-- The real caller of `@puts` at the call's state `s`: main's rest after the call (no code), with
the call's own continuation `callPost`. -/
def callerOf (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) : VCaller :=
  ⟨{ entryFrm mainDf mainB0 (some va) with code := [] },
    Equiv.Sim.Call.callPost (IId rId) (DTYPE_Base (DTYPE_I 32)) [] mdM, s⟩

/-- `@puts`'s entry position, called from `callerOf s va`. -/
def putsPos (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) : VPos :=
  ⟨entryFrm putsDf putsB0 (some (callVa s)), [callerOf s va],
    callSt s putsDf (Equiv.Sim.Call.callArgs argL [v1]), fun _ => none⟩

/-- **`@puts`'s entry on `puts_defined.ll` is a `Reach4` position** whose one caller is the real
`callPost` caller (`PutsDefF4.reach4_pd`'s construction, with the callee position explicit), and
the caller's locals do not bind `%r`. -/
theorem reach4_putsPos : ∃ F s va, Reach4 pdP F (putsPos s va) ∧ Maps.lookup rId (locals s) = none := by
  have hrv : runV pdP = interpreter [string.ofString "todo"] (link_all [pdP] []) :=
    congrArg (fun a => interpreter [a] (link_all [pdP] [])) (by decide +kernel)
  obtain ⟨hfindM, hfindS, hlen, hnS, hnM, -, -⟩ := pdfacts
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
  have st1 : VStep pdV F ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ (putsPos s va) :=
    VStep.call (q := pdV) (F := F) (entryFrm mainDf mainB0 (some va)) _ [] [] s s (fun _ => none)
      _ _ _ _ _ putsDf putsB0 mainB0_code rfl
      (fun r _ k => Equiv.Sim.Call.VRun_call_to_event r (IId rId) (DTYPE_Base (DTYPE_I 32)) (string% "puts") argL [] mdM
        (some va) hint rfl rfl k s [v1] fvS (argL_vals _) hfv') hlkS (by rw [pddefs]; simp) hfvS hfindS
  have hn0 : NoLibHead pdV ⟨entryFrm mainDf mainB0 (some va), [], s, fun _ => none⟩ := by
    intro i c' h
    have h' : mainB0.blk_code = i :: c' := h
    rw [mainB0_code] at h'
    injection h' with h1; subst h1
    exact ⟨by with_unfolding_all rfl, lower_pd ▸ pd_not_io mdM⟩
  have st4 : VStep4 pdV F _ _ := ⟨.inl ⟨st1, hn0⟩, rfl⟩
  refine ⟨F, s, va, ?_, rfl⟩
  exact ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_pd ▸ hx0,
    lower_pd ▸ .step st4 (.refl _), lower_pd ▸ .inr ⟨hpin4, hV⟩,
    Equiv.Whole.GlueF4.genvPin_nil (by decide +kernel) _, ⟨_, rfl⟩, lower_pd ▸ ⟨hV, ⟨hnull, hds⟩, hlib, rfl⟩⟩

/-! ## The real return of `@puts` -/

/-- The state after the caller's continuation, for a continuation that writes `%r ↦ w`. -/
def retWrite (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) (w : dvalue) : FusedS :=
  Equiv.Sim.Call.callWrite (IId rId) w (retSt s (putsPos s va).st initial_frame)

theorem puts_code (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) : (putsPos s va).top.code = [] := rfl

/-- `ret i32 %x` at `@puts`'s entry returns `v1`, the argument. -/
theorem puts_term (F : FTab) (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    RunsTo F (denote_terminator (putsPos s va).top.term) (putsPos s va).st (.inr v1) (putsPos s va).st := by
  obtain ⟨md, hmd⟩ := putsB0_term
  intro T O r _ k
  show TauTo (r.run (ITree.bind (denote_terminator putsB0.blk_term) k) _) _
  rw [hmd]
  exact VRun_term_ret r _ _ _ md k _ v1 rfl

/-- The callee's memory frame is the one the call pushed. -/
theorem puts_frame (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    (putsPos s va).st.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc (callerOf s va).st.1.state_memory_stack.Memory_stack_frame_stack initial_frame := rfl

/-- The real continuation `callPost` runs to `%r ↦ v1`. -/
theorem puts_post (F : FTab) (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    RunsTo F ((callerOf s va).kV (.inr v1)) (retSt (callerOf s va).st (putsPos s va).st initial_frame) ()
      (retWrite s va v1) := by
  intro T O r _ k
  exact Equiv.Sim.Call.VRun_call_post r (IId rId) (DTYPE_Base (DTYPE_I 32)) [] mdM rfl rfl mdM_range k _ v1

theorem lookup_retWrite (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) (w : dvalue) :
    Maps.lookup rId (locals (retWrite s va w)) = some w := by
  simp [retWrite, Equiv.Sim.Call.callWrite, Equiv.Sim.RMLaw.lookup_add]

/-- **(a) `KVPostRet` holds, with every premise realised, at a real return.** At `@puts`'s entry on
`puts_defined.ll`, a `Reach4` position whose caller is the real `callPost` caller:
- `KVPostRet` holds for that caller;
- its premises are met by the real return of `v1` (`i32 1`), with the callee's frame popped and the
  continuation run to `retWrite … v1`;
- the conclusion is exercised: `%r` is unbound in the caller, bound to `v1` afterwards. -/
theorem kvPostRet_pd : ∃ F s va, Reach4 pdP F (putsPos s va) ∧
    KVPostRet F (callerOf s va) (putsPos s va).top (putsPos s va).st ∧
    ((putsPos s va).top.code = [] ∧
      RunsTo F (denote_terminator (putsPos s va).top.term) (putsPos s va).st (.inr v1) (putsPos s va).st ∧
      (putsPos s va).st.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc (callerOf s va).st.1.state_memory_stack.Memory_stack_frame_stack initial_frame ∧
      RunsTo F ((callerOf s va).kV (.inr v1)) (retSt (callerOf s va).st (putsPos s va).st initial_frame) ()
        (retWrite s va v1)) ∧
    Maps.lookup rId (locals (callerOf s va).st) = none ∧
    Maps.lookup rId (locals (retWrite s va v1)) = some v1 := by
  obtain ⟨F, s, va, hR, hr⟩ := reach4_putsPos
  refine ⟨F, s, va, hR, ?_, ⟨puts_code s va, puts_term F s va, puts_frame s va, puts_post F s va⟩, hr,
    lookup_retWrite s va v1⟩
  exact kvPostRet_of_kvPost _ _
    (KVPostCallPost.kvPost_callPost F _ s (IId rId) (DTYPE_Base (DTYPE_I 32)) [] mdM rfl rfl mdM_range)

/-! ## The mutation -/

/-- The caller with its continuation replaced by `%r := v0`, ignoring the returned value. -/
def callerMut (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) : VCaller :=
  { callerOf s va with kV := fun _ => lwrite rId v0 }

theorem mut_post (F : FTab) (s : FusedS) (va : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    RunsTo F ((callerMut s va).kV (.inr v1)) (retSt (callerMut s va).st (putsPos s va).st initial_frame) ()
      (retWrite s va v0) := by
  intro T O r _ k
  simp only [callerMut, lwrite_eq, bind_vis, bind_ret_l]
  exact r.write rId v0 k _

/-- **(b) `KVPostRet` fails for a continuation that ignores the returned value.** At the same
position and state, with the same real return of `v1`, the caller `callerMut` (continuation
`%r := v0`) binds `%r ↦ v0`, which is neither the caller's binding (`%r` unbound) nor `v1`.

`callerMut` is not the position's caller (`putsPos`'s caller list stays `[callerOf s va]`), so this
refutes `KVPostRet` as a predicate on `(c, fr, s)`, not at a reachable `(x, x.callers.head)`: on
real runs the lock proves it (`kvPostRet_lock`), so no reachable falsifier is expected. -/
theorem not_kvPostRet_mut : ∃ F s va, Reach4 pdP F (putsPos s va) ∧
    ¬ KVPostRet F (callerMut s va) (putsPos s va).top (putsPos s va).st := by
  obtain ⟨F, s, va, hR, hr⟩ := reach4_putsPos
  refine ⟨F, s, va, hR, fun h => ?_⟩
  rcases h v1 _ _ initial_frame (puts_code s va) (puts_term F s va) (puts_frame s va) (mut_post F s va)
      rId v0 (lookup_retWrite s va v0) with h1 | h1
  · rw [show (callerMut s va).st = s from rfl, hr] at h1; cases h1
  · exact v0_ne_v1 h1

end Equiv.Whole.KVPostRetExamples

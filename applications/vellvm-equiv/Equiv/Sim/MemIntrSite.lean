import Equiv.Sim.InstrF3
import Equiv.Ops.MemIntrF3
import Equiv.Corr.MemIntrCall
import Equiv.Sim.VIntr

/-!
# The call site of a memory intrinsic

LLVM2Lean's side of the call-site simulation of `llvm.memset`/`llvm.memcpy`/`llvm.memmove`. The
lemmas take the pieces of `Equiv.Corr.memIntrCallOk` unpacked (`Equiv.Corr.memIntrCallOk_parts`):
`immarg`-only argument attributes (`hpa`), no function or return attribute (`hfa`, `hra`), and
LLVM2Lean's tail kind `.none` (no annotation, the corpus' case) or `.notail` (`htk`). They also
take `hmd` (no `!range` metadata), which is not part of `memIntrCallOk`, and fix the volatile
argument's LLVM2Lean value at `i1 0` in `hev`:

* `beginCall_intr`: `beginCall` on `.intrinsic i` evaluates the arguments quietly
  (`evalCallArgs` with no pending refusal), runs `Intrinsic.exec i` on their values and returns
  `callResult`'s value (`abiMismatch`, `argsRefusal?`, `byval`, `hideFrame`, `vaTailTag` and
  `Call.intrinsicRefusal?` are all inert at empty attributes and a tail kind other than `tail`/`musttail`);
* `callResult_unit`: the result check is the identity on `unit`;
* `blockStep_intr`: the block step through the call, for any intrinsic run of the shape
  `Ops.memsetOut s r` (which `memsetExec_run'` and `copyExec_run` give): `ok` continues the block
  with `unit` from `s.setMem m'`, an error stops it.

Vellvm's side: `runMemE_intr_memset` (`handle_intrinsicM` on `llvm.memset` is `handle_memset`),
`VRun_memset`/`VRun_memset_ub` (the call instruction up to `handle_memset`'s result).

The call site in `CodeSim3` form (`InstrF3`): `memsetSite_core`, generic in the fill bytes, and its
instances `memsetSite_sim3` (`i8`) and `memsetSite_sim3_poison`. `memIntrSite_core` is the same
statement generic in the intrinsic (`MemIntrFam`: memset/memcpy/memmove, Vellvm's run through
`VRun_memIntr`/`VRun_memIntr_ub`); its instances `memcpySite_sim3` (overlap: UB on both sides,
`MemInv.memcpy`) and `memmoveSite_sim3` (overlap defined, `MemInv.memmove`) close the call sites
of `llvm.memcpy`/`llvm.memmove`. Ok: `MemF3` at the same `μ`, the
environment pushed by `unit` (a `void` call), `VFrameStep`/`LFrameStep`; UB: both sides; `oom` is
impossible (`write_bytes` never raises it). `CopyStack` is the `MemInv.copyStack` field, so
the ok conclusion's `MemF3` already carries it: no separate dispatch conjunct. The premises `accessFree`
(`hfree`), the access check `hacc` and the operands' evaluation (`hdvs`, `hev`) are discharged
at the dispatch.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Sim.MemIntrSite
open Equiv.Sim.InstrF2 (PlainV)

section L
variable [Who] {cfg : SemCfg} {m : Module} {o : Orc}

omit [Who] in
theorem argsRefusal_plain (ps : List ParamAttrs) (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true →
      argsRefusal? ps i args = none
  | _, [], _ => rfl
  | i, ⟨_, _, a⟩ :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [argsRefusal?, hps i]
    exact argsRefusal_plain ps hps (i + 1) as h

omit [Who] in
theorem abiMismatchArgs_plain :
    ∀ (i : Nat) (site : List ParamAttrs), site.all (· == {}) = true →
      abiMismatchArgs [] i site = none
  | _, [], _ => rfl
  | i, a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [abiMismatchArgs]
    exact abiMismatchArgs_plain (i + 1) as h

/-- **LLVM2Lean's `beginCall` on a memory-intrinsic call** of `memIntrCallOk`'s shape: no attribute,
no `tail`/`musttail` marker: the arguments evaluate quietly to `vs`, then the intrinsic runs on them
(`Intrinsic.exec`), and its `unit` result is the call's value. -/
theorem beginCall_intr {caller : Func} {ρ : Env} {i : Intrinsic} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2) :
    (beginCall cfg m caller ρ ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      ((Intrinsic.exec i vs fty cfg : M Val) >>= fun v =>
        (callResult ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ {} vs v : M Val) >>= fun w =>
          pure (Sum.inr w)).run o s := by
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  have hE : (evalCallArgs cfg 0 ρ [] 0 args none : M (List Val)).run o s = .ret [] (.ok vs, s) := by
    simp only [evalCallArgs, chargeCopies_zero]
    rw [run_bind_ret (InstrF2.run_checkCallArgs2 (fun _ => rfl) 0 args vs hlen hat hev)]
    simp only [L.checkStoreBacks_vals, L.raiseRefused_vals, L.makeCopies_vals, pure_bind]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, Bool.false_eq_true, ↓reduceIte, hR]
  rw [run_bind_ret hE]
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | rfl <;> decide
  simp only [vaTailTag, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- **The memory intrinsics read only `bulkLimit` and `fp` of the run's configuration**
(llvm2lean `IR/Sem/Intrinsic.lean:444-520`: `cfg.bulkLimit` at the cap, `cfg.fp` nowhere else in
these arms): with no bulk limit, `Intrinsic.exec` at `cfg` is its run at the literal configuration
`{ bulkLimit := none, fp := cfg.fp }` that `Ops.memsetExec_run`/`copyExec_run` are stated at. -/
theorem exec_memIntr_cfg {i : Intrinsic} (hi : i = .memset ∨ i = .memcpy ∨ i = .memmove)
    (vs : List Val) (fty : FnTy) {cfg : SemCfg} (hb : cfg.bulkLimit = none) :
    (Intrinsic.exec i vs fty cfg : M Val) = Intrinsic.exec i vs fty { bulkLimit := none, fp := cfg.fp } := by
  rcases hi with rfl | rfl | rfl <;>
  rcases vs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
  simp only [Intrinsic.exec, hb]

theorem callResult_unit {i : Intrinsic} {fty : FnTy} {args : List Arg} {tk : TailKind}
    {cc : Option CallConv} {vs : List Val} (hat : args.all (fun a => a.attrs == {}) = true) :
    (callResult ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ {} vs .unit : M Val) = pure .unit := by
  simp only [callResult, L.checkReturnedArgs_plain _ _ hat, L.returnedArgsBad_plain _ _ hat]
  have hu := InstrF2.plainV_unit "call result" false
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [hu]
  rfl

/-- **The block step of a memory-intrinsic call** (`stepI .call`, `memIntrCallOk`'s shape) whose
intrinsic run is `memsetOut s r`: on `r = .ok (_, m')` the block goes on with `unit` from
`s.setMem m'`; on an error it stops there with it. -/
theorem blockStep_intr {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {i : Intrinsic} {fty : FnTy} {args : List Arg}
    {cc : Option CallConv} {vs : List Val} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    (r : Except Outcome (Unit × Mem))
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Ops.memsetOut s r) :
    (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k
        (.call ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
      match r with
      | .ok (_, m') => (blockStep (k .unit)).run o (s.setMem m')
      | .error e => .ret [] (.error e, s) := by
  have hb : (beginCall cfg m caller ρ ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      match r with
      | .ok (_, m') => .ret [] (.ok (Sum.inr .unit), s.setMem m')
      | .error e => .ret [] (.error e, s) := by
    rw [beginCall_intr hat htk hlen hev]
    cases r with
    | error e => exact FVM.SemM.run_bind_error hx
    | ok p =>
      obtain ⟨_, m'⟩ := p
      rw [run_bind_ret hx]
      simp only [callResult_unit hat, pure_bind]
      rfl
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind]
  cases r with
  | error e => exact FVM.SemM.run_bind_error hb
  | ok p =>
    obtain ⟨_, m'⟩ := p
    exact run_bind_ret hb

end L

/-! ## Vellvm's side -/

section V
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr
open Equiv.Bridge (VState)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem map_monad_base (bs : List dvalue_base) :
    Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (bs.map .DVALUE_Base) = (pure bs : EOU _) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons, Vellvm.Utils.ListUtil.map_monad, ih]; rfl

/-- Vellvm's `handle_intrinsicM` on `llvm.memset` with base-value arguments is `handle_memset`. -/
theorem runMemE_intr_memset (t : dtyp) (f : string) (ts : List dtyp) (bs : List dvalue_base) (va)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some .Intr_memset)
    (hl : ts.length = bs.length) (σ : VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.Intrinsic t f (ts.zip (bs.map .DVALUE_Base)) va)) σ =
      (Equiv.Ops.runMemE (handle_memset bs) σ >>= fun (σ', _) => .raise_ret (σ', (Sum.inr Vellvm.Semantics.Implementations.Memory.NONE : exc ⊕ dvalue))) := by
  have hz : (ts.zip (bs.map DVALUE_Base)).map Prod.snd = bs.map DVALUE_Base := by
    rw [List.map_snd_zip]; simp [hl]
  simp only [handle_intrinsicM, hz, map_monad_base, hf]
  rw [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.runMemE_lift]
  show Equiv.Ops.runMemE (handle_memset bs >>= fun _ => pure _) σ = _
  rw [Equiv.Ops.AllocaAux.runMemE_bind']
  rfl

/-- The handler `handle_intrinsicM` runs for a memory-transfer/fill family. -/
def memHandler : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family → List dvalue_base → memM Unit
  | .Intr_memcpy => handle_memcpy
  | .Intr_memmove => handle_memmove
  | _ => handle_memset

/-- The fill/transfer families: `llvm.memcpy`, `llvm.memmove`, `llvm.memset`. -/
def MemIntrFam (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family) : Prop :=
  fam = .Intr_memcpy ∨ fam = .Intr_memmove ∨ fam = .Intr_memset

theorem MemIntrFam.memFam {fam} (h : MemIntrFam fam) : MemFam fam := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- Vellvm's `handle_intrinsicM` on `llvm.memcpy`/`memmove`/`memset` with base-value arguments is
the family's handler (`memHandler`), returning no value. -/
theorem runMemE_intr_mem (t : dtyp) (f : string) (ts : List dtyp) (bs : List dvalue_base) (va)
    (fam) (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some fam)
    (hfam : MemIntrFam fam) (hl : ts.length = bs.length) (σ : VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.Intrinsic t f (ts.zip (bs.map .DVALUE_Base)) va)) σ =
      (Equiv.Ops.runMemE (memHandler fam bs) σ >>= fun (σ', _) => .raise_ret (σ', (Sum.inr Vellvm.Semantics.Implementations.Memory.NONE : exc ⊕ dvalue))) := by
  have hz : (ts.zip (bs.map DVALUE_Base)).map Prod.snd = bs.map DVALUE_Base := by
    rw [List.map_snd_zip]; simp [hl]
  rcases hfam with rfl | rfl | rfl <;>
  · simp only [handle_intrinsicM, hz, map_monad_base, hf, memHandler]
    rw [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.runMemE_lift]
    show Equiv.Ops.runMemE (_ >>= fun _ => pure _) σ = _
    rw [Equiv.Ops.AllocaAux.runMemE_bind']
    rfl

end V

section VRun
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr
open Equiv.Bridge (VState)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **Vellvm's `call void @llvm.memset…(…)`** (any runner `r`): the arguments' base values `bs`,
`handle_memset bs` returning `σ'`: the instruction goes on from `σ'`, the locals unchanged. -/
theorem VRun_memset {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (σ' : VState) (u : Unit) (h : Equiv.Ops.runMemE (handle_memset bs) st.1 = .raise_ret (σ', u)) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (σ', st.2)) := by
  refine (VRun_intr_to_event r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine (r.intr _ _ _ va _ hint (Or.inr (Or.inr (Or.inl rfl))) _ st σ' (.inr Vellvm.Semantics.Implementations.Memory.NONE) ?_).trans ?_
  · rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
      runMemE_intr_memset _ _ _ _ _ hint (by simp [hl]), h]
    rfl
  · exact VRun_call_post r _ dt anns md hfa hra hmd k _ _

/-- `VRun_memset` when `handle_memset` raises undefined behaviour. -/
theorem VRun_memset_ub {R O : Type} (r : Runner R O) (hlaw : IntrUbLaw r) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (msg : string) (h : Equiv.Ops.runMemE (handle_memset bs) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine (VRun_intr_to_event r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine hlaw _ _ _ va _ hint (Or.inr (Or.inr (Or.inl rfl))) _ st msg ?_
  rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
    runMemE_intr_memset _ _ _ _ _ hint (by simp [hl]), h]
  rfl

/-- **Vellvm's `call void @llvm.memcpy/memmove/memset…(…)`** (any runner `r`), generic in the
family (`MemIntrFam`): `memHandler fam bs` returning `σ'`, the instruction goes on from `σ'`. -/
theorem VRun_memIntr {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (σ' : VState) (u : Unit) (h : Equiv.Ops.runMemE (memHandler fam bs) st.1 = .raise_ret (σ', u)) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (σ', st.2)) := by
  refine (VRun_intr_to_event r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine (r.intr _ _ _ va _ hint hfam.memFam _ st σ' (.inr Vellvm.Semantics.Implementations.Memory.NONE) ?_).trans ?_
  · rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
      runMemE_intr_mem _ _ _ _ _ _ hint hfam (by simp [hl]), h]
    rfl
  · exact VRun_call_post r _ dt anns md hfa hra hmd k _ _

/-- `VRun_memIntr` when the handler raises undefined behaviour. -/
theorem VRun_memIntr_ub {R O : Type} (r : Runner R O) (hlaw : IntrUbLaw r) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (msg : string) (h : Equiv.Ops.runMemE (memHandler fam bs) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine (VRun_intr_to_event r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine hlaw _ _ _ va _ hint hfam.memFam _ st msg ?_
  rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
    runMemE_intr_mem _ _ _ _ _ _ hint hfam (by simp [hl]), h]
  rfl

end VRun

/-! ## The call site in `CodeSim3` form -/

section Site
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr Equiv.Sim.InstrF3 Equiv.Sim.Instr
open Equiv.Bridge (VState MemMap PtrMap)
open Equiv.Ops (MemInv MemResultRel CopyStack blockPtr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
variable [Who]

/-! ### The generic memory-intrinsic site (memset, memcpy, memmove) -/

omit [Who] in
/-- Vellvm's `write_bytes` through `(addr, some [aid])` succeeds with the frame stack kept, or is
UB (never `oom`). -/
theorem writeBytes_cases {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hmem : Equiv.Bridge.MemRel μ σ m)
    (addr : Z) (aid : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte) :
    (∃ σ', Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ = .raise_ret (σ', ()) ∧
      VFrameStep σ σ') ∨
    ∃ e, Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ = .raise_ub e := by
  by_cases hall : ∀ i < bytes.length, Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i))
  · exact .inl ⟨_, Equiv.Ops.runMemE_write_bytes σ addr aid bytes hall, fun _ fr h => ⟨fr, h⟩⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < bytes.length,
        ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    exact .inr (Equiv.Ops.runMemE_write_bytes_ub σ addr aid bytes
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩)

omit [Who] in
/-- Vellvm's `read_bytes` through `(addr, some [aid])` succeeds with the state unchanged, or is UB. -/
theorem readBytes_cases {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hmem : Equiv.Bridge.MemRel μ σ m)
    (addr : Z) (aid : N) (n : N) :
    (∃ vbs, Equiv.Ops.runMemE (read_bytes (addr, some [aid]) n) σ = .raise_ret (σ, vbs)) ∨
    ∃ e, Equiv.Ops.runMemE (read_bytes (addr, some [aid]) n) σ = .raise_ub e := by
  by_cases hall : ∀ i < n.toNat, Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i))
  · obtain ⟨vbs, -, -, h⟩ := Equiv.Ops.runMemE_read_bytes σ addr aid n hall
    exact .inl ⟨vbs, h⟩
  · obtain ⟨i, hi, hno⟩ : ∃ i < n.toNat,
        ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i)) := by
      simpa using hall
    exact .inr (Equiv.Ops.runMemE_read_bytes_ub σ addr aid n
      (fun i _ => hmem.owned_or_not aid _) ⟨i, hi, (hmem.owned_or_not aid _).resolve_left hno⟩)

omit [Who] in
/-- A read of the source then a write at the destination keeps the frame stack on success and
never raises `oom`. -/
theorem readWrite_cases {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hmem : Equiv.Bridge.MemRel μ σ m)
    (da sa : Z) (daid said : N) (n : N) :
    (∃ σ', Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, some [said]) n) (write_bytes (da, some [daid]))) σ = .raise_ret (σ', ()) ∧
      VFrameStep σ σ') ∨
    ∃ e, Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, some [said]) n) (write_bytes (da, some [daid]))) σ = .raise_ub e := by
  rw [Equiv.Ops.runMemE_bind]
  rcases readBytes_cases hmem sa said n with ⟨vbs, h⟩ | ⟨e, h⟩
  · rw [h]; exact writeBytes_cases hmem da daid vbs
  · rw [h]; exact .inr ⟨e, rfl⟩

omit [Who] in
/-- A successful read of the source then write at the destination `(da, _)`, with `0 < da`, keeps
Vellvm's address `0` free of bytes (`VAddrBound.zero`). -/
theorem readWrite_zero {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hM : Equiv.Ops.MemF3 μ σ m)
    (da sa : Z) (daid said : N) (n : N) (hpos : 0 < da.toInt) {σ' : VState} {u : Unit}
    (h : Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, some [said]) n) (write_bytes (da, some [daid]))) σ = .raise_ret (σ', u)) :
    read_byte_raw_mem σ'.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none := by
  rw [Equiv.Ops.runMemE_bind] at h
  rcases readBytes_cases hM.inv.rel sa said n with ⟨vbs, hr⟩ | ⟨e, hr⟩
  · rw [hr] at h
    exact (write_bytes_zeroS hM.inv.rel da daid _ h hpos hM.vab.zero).2
  · rw [hr] at h; cases h

omit [Who] in
/-- The bytes `bytesOf` copies are no pointer fragment when the source's are not. -/
theorem bytesOf_noFrag {m : LLVM2Lean.IR.Mem} {k : LLVM2Lean.IR.BlockMeta} {S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : ∀ i < n, ∀ q j as, m.byteAt S.blk (S.off.toNat + i) ≠ .frag q j as) :
    ∀ x ∈ m.bytesOf k S n, ∀ q j as, x ≠ .frag q j as := by
  intro x hx q j as hxe
  subst hxe
  unfold LLVM2Lean.IR.Mem.bytesOf at hx
  split at hx
  · simp [LLVM2Lean.IR.Byte.poisons, LLVM2Lean.IR.Byte.poison] at hx
  · simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, he⟩ := hx
    exact h i hi q j as he

omit [Who] in
/-- **`memcpy`/`memmove` keep `MemF3.nofrag`** when, for a stack destination, the source range
holds no pointer fragment (`hsrc`; F4's copies into a stack block of a range holding a pointer
are outside F3's `nofrag` invariant). -/
theorem nofrag_copy {m m' : LLVM2Lean.IR.Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (hnf : ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as)
    (hsrc : ∀ k, m.meta? D.blk = some k → k.kind = .stack →
      ∀ i < n, ∀ q j as, m.byteAt S.blk (S.off.toNat + i) ≠ .frag q j as)
    (h : (∃ ks, m.meta? S.blk = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n)) ∨ (n = 0 ∧ m' = m)) :
    ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o q j as, m'.byteAt b o ≠ .frag q j as := by
  rcases h with ⟨ks, -, -, rfl⟩ | ⟨-, rfl⟩
  · intro b k hk hs o q j as hb
    rw [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    by_cases hbD : b = D.blk
    · subst hbD
      exact hnf _ k hk hs o q j as
        (Equiv.Ops.writeBytes_noFrag m _ _ _ (bytesOf_noFrag (hsrc k hk hs)) _ o q j as hb)
    · rw [LLVM2Lean.IR.Mem.byteAt_writeBytes] at hb
      split at hb
      · rename_i h; exact absurd h.1.symm hbD
      · exact hnf b k hk hs o q j as hb
  · exact hnf

/-- **The memory-intrinsic call site, generic** (`memsetSite_core`, `memcpySite_sim3` and
`memmoveSite_sim3` instantiate it). Vellvm's handler `memHandler fam bs` and LLVM2Lean's memory
result `L` are related (`Strict`, `MemInv`, `hS`); Vellvm's handler never raises `oom` and keeps
its frame stack (`hV`); LLVM2Lean's keeps its block records and frames (`hLm`); `PtrFragCanon`
survives (`hcanon`). Then the call is a `CodeSim3` step: ok with the environment pushed by `unit`
(a `void` call) at the same `μ`, or UB on both sides. -/
theorem memIntrSite_core {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    -- Vellvm's instruction
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    -- LLVM2Lean's instruction
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    -- the memory operation
    (L : Except Outcome LLVM2Lean.IR.Mem)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (L.map ((), ·)))
    (hS : MemResultRel.Strict (fun (σ', _) (_, m') => MemInv μ σ' m')
      (Equiv.Ops.runMemE (memHandler fam bs) σ) (L.map ((), ·)))
    (hV : (∃ σ', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', ()) ∧ VFrameStep σ σ') ∨
      ∃ e, Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub e)
    (hLm : ∀ m', L = .ok m' → Equiv.Ops.MetaSame s.mem m' ∧ m'.frames = s.mem.frames)
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) →
      L = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    -- `MemF3`'s `VAddrBound.zero` and `nofrag` after the call
    (hF3 : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) → L = .ok m' →
      read_byte_raw_mem σ'.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none ∧
      ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o q j as, m'.byteAt b o ≠ .frag q j as) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hx' := hx
  have hdvs' : ∀ st : FusedS, locals st = l →
      args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base) :=
    fun st h => by rw [h]; exact hdvs
  generalize hR : Equiv.Ops.runMemE (memHandler fam bs) σ = R at hS hcanon hV hF3
  generalize hL : L.map ((), ·) = LL at hS hx'
  cases hS with
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
    · intro T O r _ hlaw va kv st hs1 hs2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_memIntr_ub r hlaw n dt fname args anns md va fam hint hfam hpa hfa (fun _ => kv ()) st bs hl
        (hdvs' st hs2) msg (by rw [hs1]; exact hR)
    · intro call t rest
      simp only [List.singleton_append, instsB]
      exact blockStep_intr hat htk hlen hev _ hx'
  | oom e =>
    exfalso
    rcases hV with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h
  | val a b hab =>
    obtain ⟨σ', u⟩ := a
    obtain ⟨u', m'⟩ := b
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL
    cases he
    have hVf : VFrameStep σ σ' := by
      rcases hV with ⟨_, h, hf⟩ | ⟨_, h⟩
      · cases h; exact hf
      · cases h
    obtain ⟨hms, hfr'⟩ := hLm m' hL'
    have hLf : LFrameStep s (s.setMem m') := by
      obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      exact ⟨⟨fr, fr, frs, hf, by show m'.frames = _; rw [hfr', hf]⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hms' : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k h => (hms b).trans h
    obtain ⟨hz, hnf⟩ := hF3 σ' u m' rfl hL'
    refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem m', MemMap.Le.refl μ, ?_,
      ⟨hab, hM.sb.of_metaSame hms, hM.nc.of_metaSame hms, hcanon σ' u m' rfl hL',
        ⟨fun aid b base k h1 h2 => hM.vab.base aid b base k h1 ((hms b).symm.trans h2), hz⟩, hnf,
        fun b o hp => by obtain ⟨k, hk, hs⟩ := hM.padG b o hp; exact ⟨k, hms' b k hk, hs⟩⟩,
      (hL0.mono (MemMap.Le.refl μ) hms'
        (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames; rw [hfr']; exact h, hb⟩)).push
        (by simp [Equiv.Whole.RelF3.valNoprov]),
      AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
      CodeKeep.same hms' (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames.head?; rw [hfr']; exact h, hb⟩)
        (fun fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩),
      hVf, hLf, ?_, ?_⟩
    · have := EnvRel.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
    · intro T O r va kv st hs1 hs2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_memIntr r n dt fname args anns md va fam hint hfam hpa hfa hra hmd (fun _ => kv ()) st bs hl
        (hdvs' st hs2) σ' u (by rw [hs1]; exact hR)
      rw [← hs2]
      exact this
    · intro call t rest
      simp only [List.singleton_append, instsB]
      exact blockStep_intr hat htk hlen hev _ hx'

/-- **The memset call site, generic in the fill value** (`memsetSite_sim3` and
`memsetSite_sim3_poison` instantiate it): Vellvm's `handle_memset bs` is `write_bytes` of some
bytes through `(addr, some [aid])` (`hwb`), and is related (`Strict`, `MemInv`) to LLVM2Lean's
`Mem.memset` at `blockPtr b addr base` (`hS`); `PtrFragCanon` survives (`hcanon`). Then the call is
a `CodeSim3` step: ok with the environment pushed by `unit` (a `void` call), or UB on both sides. -/
theorem memsetSite_core {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    -- Vellvm's instruction
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    -- LLVM2Lean's instruction
    (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    -- the memory operation
    (dst : LLVM2Lean.IR.PPtr) (fill : LLVM2Lean.IR.PVal 8) (len : Nat)
    (hx : (Intrinsic.exec .memset vs fty cfg : M Val).run o s =
      Equiv.Ops.memsetOut s ((s.mem.memset dst fill len).map ((), ·)))
    (addr : Z) (aid : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hwb : Equiv.Ops.runMemE (handle_memset bs) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ)
    (hS : MemResultRel.Strict (fun (σ', _) (_, m') => MemInv μ σ' m')
      (Equiv.Ops.runMemE (handle_memset bs) σ) ((s.mem.memset dst fill len).map ((), ·)))
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (handle_memset bs) σ = .raise_ret (σ', u) →
      s.mem.memset dst fill len = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hpos : 0 < addr.toInt) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hx' := hx
  have hdvs' : ∀ st : FusedS, locals st = l →
      args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base) :=
    fun st h => by rw [h]; exact hdvs
  generalize hR : Equiv.Ops.runMemE (handle_memset bs) σ = R at hS hcanon
  generalize hL : (s.mem.memset dst fill len).map ((), ·) = L at hS hx'
  cases hS with
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
    · intro T O r _ hlaw va kv st hs1 hs2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_memset_ub r hlaw n dt fname args anns md va hint hpa hfa (fun _ => kv ()) st bs hl
        (hdvs' st hs2) msg (by rw [hs1]; exact hR)
    · intro call t rest
      simp only [List.singleton_append, instsB]
      exact blockStep_intr hat htk hlen hev _ hx'
  | oom e =>
    exfalso
    rw [hwb] at hR
    by_cases hall : ∀ i < bytes.length, Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i))
    · rw [Equiv.Ops.runMemE_write_bytes σ addr aid bytes hall] at hR; cases hR
    · obtain ⟨i, hi, hno⟩ : ∃ i < bytes.length,
          ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i)) := by
        simpa using hall
      obtain ⟨e', he⟩ := Equiv.Ops.runMemE_write_bytes_ub σ addr aid bytes
        (fun i _ => hM.inv.rel.owned_or_not aid _) ⟨i, hi, (hM.inv.rel.owned_or_not aid _).resolve_left hno⟩
      rw [he] at hR; cases hR
  | val a b hab =>
    obtain ⟨σ', u⟩ := a
    obtain ⟨u', m'⟩ := b
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL
    cases he
    have hR' := hR
    rw [hwb] at hR'
    have hVf : VFrameStep σ σ' := by
      by_cases hall : ∀ i < bytes.length, Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i))
      · rw [Equiv.Ops.runMemE_write_bytes σ addr aid bytes hall] at hR'
        cases hR'
        intro fs fr h
        exact ⟨fr, h⟩
      · obtain ⟨i, hi, hno⟩ : ∃ i < bytes.length,
            ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) aid (Z.ofInt (addr.toInt + i)) := by
          simpa using hall
        obtain ⟨e', he⟩ := Equiv.Ops.runMemE_write_bytes_ub σ addr aid bytes
          (fun i _ => hM.inv.rel.owned_or_not aid _) ⟨i, hi, (hM.inv.rel.owned_or_not aid _).resolve_left hno⟩
        rw [he] at hR'; cases hR'
    have hLf : LFrameStep s (s.setMem m') := by
      obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      refine ⟨⟨fr, fr, frs, hf, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
      show m'.frames = _
      rcases LLVM2Lean.IR.MemInst.memset_ok hL' with rfl | ⟨_, _, -, -, -, rfl⟩
      · exact hf
      · simpa using hf
    have hms := Equiv.Ops.metaSame_memset hL'
    have hms' : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k h => (hms b).trans h
    have hfr' : m'.frames = s.mem.frames := by
      rcases LLVM2Lean.IR.MemInst.memset_ok hL' with rfl | ⟨_, _, -, -, -, rfl⟩
      · rfl
      · simp
    have hz := (write_bytes_zeroS hM.inv.rel addr aid bytes hR' hpos hM.vab.zero).2
    refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem m', MemMap.Le.refl μ, ?_,
      ⟨hab, hM.sb.of_metaSame hms, hM.nc.of_metaSame hms, hcanon σ' u m' rfl hL',
        ⟨fun aid b base k h1 h2 => hM.vab.base aid b base k h1 ((hms b).symm.trans h2), hz⟩,
        fun b k hk hs o q j as h => hM.nofrag b k ((hms b).symm.trans hk) hs o q j as
          ((Equiv.Ops.memset_ok hL').2 b o q j as h),
        fun b o hp => by obtain ⟨k, hk, hs⟩ := hM.padG b o hp; exact ⟨k, hms' b k hk, hs⟩⟩,
      (hL0.mono (MemMap.Le.refl μ) hms'
        (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames; rw [hfr']; exact h, hb⟩)).push
        (by simp [Equiv.Whole.RelF3.valNoprov]),
      AllocaNew.refl _ _ _ _, AllocaFresh.single (fun _ _ h => by cases h),
      CodeKeep.same hms' (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames.head?; rw [hfr']; exact h, hb⟩)
        (fun fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩),
      hVf, hLf, ?_, ?_⟩
    · have := EnvRel.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
    · intro T O r va kv st hs1 hs2
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_memset r n dt fname args anns md va hint hpa hfa hra hmd (fun _ => kv ()) st bs hl
        (hdvs' st hs2) σ' u (by rw [hs1]; exact hR)
      rw [← hs2]
      exact this
    · intro call t rest
      simp only [List.singleton_append, instsB]
      exact blockStep_intr hat htk hlen hev _ hx'

omit [Who] in
/-- A mapped allocation's addresses are positive (`VAddrBound.base`). -/
theorem addr_pos {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hM : Equiv.Ops.MemF3 μ σ m)
    {aid : N} {b : LLVM2Lean.IR.BlockId} {base addr : Z} (hι : μ.ι.blockOf aid = some (b, base))
    (hlo : base.toInt ≤ addr.toInt) : 0 < addr.toInt := by
  obtain ⟨k, hk⟩ := hM.inv.rel.mapped aid b base hι
  have := (hM.vab.base aid b base k hι hk).1
  omega

/-- **The `llvm.memset` call site, `i8` fill value** (`CodeSim3`): Vellvm's arguments are the
pointer `(addr, some [aid])`, `i8 v`, the length and the volatile flag; LLVM2Lean's are the
`PtrRel.alloc` image `blockPtr b addr base`, `Int.toBV 8 v`, `nb` (the same length) and `i1 0`.
The F4 side conditions (`hfree`: `accessFree`; `hbulk`: no bulk limit) and the access check `hacc`
for a non-empty range are premises. -/
theorem memsetSite_sim3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_core hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev _ _ _
    (by rw [exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree) addr aid _
    (Equiv.Ops.runMemE_memset_i8 σ _ v lsz len vsz vol)
    (Equiv.Ops.MemInv.memset μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff v lsz len vsz vol
      nb.toNat hn hacc)
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memset_i8 hM.inv.rel hM.canon addr aid v lsz len vsz vol hr hL)
    (addr_pos hM hι hlo)

/-- **The `llvm.memset` call site, `poison` fill value** (`CodeSim3`): as `memsetSite_sim3`, with
Vellvm's `poison` and LLVM2Lean's `.poison` byte value. -/
theorem memsetSite_sim3_poison {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_core hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev _ _ _
    (by rw [exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree) addr aid _
    (Equiv.Ops.runMemE_memset_poison σ _ lsz len vsz vol)
    (Equiv.Ops.MemInv.memset_poison μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff lsz len vsz vol
      nb.toNat hn hacc)
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memset_poison hM.inv.rel hM.canon addr aid lsz len vsz vol hr hL)
    (addr_pos hM hι hlo)

omit [Who] in
/-- LLVM2Lean's successful `memcpy`/`memmove` keeps the block records and the frames. -/
theorem copy_metaFrames {m m' : LLVM2Lean.IR.Mem} {D S : LLVM2Lean.IR.Ptr} {n : Nat}
    (h : (∃ ks, m.meta? S.blk = some ks ∧ ks.live ≠ .freed ∧
      m' = m.writeBytes D.blk D.off.toNat (m.bytesOf ks S n)) ∨ (n = 0 ∧ m' = m)) :
    m'.frames = m.frames := by
  rcases h with ⟨ks, -, -, rfl⟩ | ⟨-, rfl⟩
  · exact LLVM2Lean.IR.Mem.frames_writeBytes _ _ _ _
  · rfl

/-- **The `llvm.memcpy` call site** (`CodeSim3`): Vellvm's arguments are the destination
`(da, some [daid])`, the source `(sa, some [said])`, the length and the volatile flag;
LLVM2Lean's are their `PtrRel.alloc` images, `nb` (the same length) and `i1 0`. Overlapping
ranges are UB on both sides (`MemInv.memcpy`, through `Mem.Wf`). The F4 side conditions (`hfree`:
`accessFree`; `hbulk`: no bulk limit), the access checks `hdacc`/`hsacc` for a non-empty range and
the source's padding `hnopad` are premises, as in `memcpyExec_agree`. -/
theorem memcpySite_sim3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memcpy)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memcpy, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core hE hM hL0 hfr n dt fname args anns md .Intr_memcpy hint (Or.inl rfl) hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memcpy fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    (s.mem.memcpy (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat) ?_
    (Equiv.Ops.MemInv.memcpy μ gs σ s.mem hM.inv hpad da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad) ?_ ?_
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memcpy hM.inv.rel hM.canon da daid db dbase hdι hdlo hdoff
      sa said sb sbase hsι hslo hsoff lsz len vsz vol nb.toNat hn hr hL) ?_
  · rw [exec_memIntr_cfg (.inr (.inl rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memcpy (.inl rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [show (Intrinsic.memcpy = Intrinsic.memmove) = False from by simp, ite_false]
  · have hMc := Equiv.Ops.runMemE_memcpy σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
    show (∃ σ', Equiv.Ops.runMemE (handle_memcpy _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memcpy _) σ = _
    by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
        sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
    · rw [hMc.1 hc]; exact readWrite_cases hM.inv.rel da sa daid said _
    · exact .inr (hMc.2 hc)
  · intro m' hL
    exact ⟨Equiv.Ops.metaSame_memcpy hL, copy_metaFrames ((Equiv.Ops.memcpy_okL hL).symm)⟩
  · intro σ' u m' hr hL
    refine ⟨?_, nofrag_copy hM.nofrag hsrc (Equiv.Ops.memcpy_okL hL).symm⟩
    have hMc := Equiv.Ops.runMemE_memcpy σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
    change Equiv.Ops.runMemE (handle_memcpy _) σ = _ at hr
    by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
        sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
    · rw [hMc.1 hc] at hr; exact readWrite_zero hM da sa daid said _ (addr_pos hM hdι hdlo) hr
    · obtain ⟨e, he⟩ := hMc.2 hc; rw [he] at hr; cases hr

/-- **The `llvm.memmove` call site** (`CodeSim3`): as `memcpySite_sim3`, with `llvm.memmove`;
overlapping ranges are defined on both sides (`MemInv.memmove`). -/
theorem memmoveSite_sim3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memmove)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memmove, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core hE hM hL0 hfr n dt fname args anns md .Intr_memmove hint (Or.inr (Or.inl rfl)) hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memmove fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    (s.mem.memmove (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat) ?_
    (Equiv.Ops.MemInv.memmove μ σ s.mem hM.inv da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad) ?_ ?_
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memmove hM.inv.rel hM.canon da daid db dbase hdι hdlo hdoff
      sa said sb sbase hsι hslo hsoff lsz len vsz vol nb.toNat hn hr hL) ?_
  · rw [exec_memIntr_cfg (.inr (.inr rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memmove (.inr rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [ite_true]
  · show (∃ σ', Equiv.Ops.runMemE (handle_memmove _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memmove _) σ = _
    rw [Equiv.Ops.runMemE_memmove σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl]
    exact readWrite_cases hM.inv.rel da sa daid said _
  · intro m' hL
    exact ⟨Equiv.Ops.metaSame_memmove hL, copy_metaFrames ((Equiv.Ops.memmove_okL hL).symm)⟩
  · intro σ' u m' hr hL
    refine ⟨?_, nofrag_copy hM.nofrag hsrc (Equiv.Ops.memmove_okL hL).symm⟩
    change Equiv.Ops.runMemE (handle_memmove _) σ = _ at hr
    rw [Equiv.Ops.runMemE_memmove σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl] at hr
    exact readWrite_zero hM da sa daid said _ (addr_pos hM hdι hdlo) hr

omit [Who] in
/-- **`hsrc` from the fragment invariant**. `hnf` is the body of
`InstrF4Mem.NoFrag4 μ s ex l`, stated inline: every fragment byte lies outside every
module global's block and outside the block
of every pointer leaf of a local other than `ex`. If the copy's source pointer `(sa, some [said])`
is `@g`'s block or a pointer leaf of a local other than `ex`, no source byte is a fragment, so
`memcpySite_sim3`/`memmoveSite_sim3`'s `hsrc` holds, whatever the destination's kind.
No pointer is stored, so the fragment invariant loses nothing to `hsrc`. -/
theorem hsrc_of_noFrag {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (hnf : ∀ b o q j as, s.mem.byteAt b o = .frag q j as →
      (∀ (g : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[g]? = some pl → pl.blk ≠ b) ∧
      ∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v →
        ∀ addr aid base, p = (addr, some [aid]) → μ.ι.blockOf aid ≠ some (b, base))
    {sa : Z} {said : N} {sb : LLVM2Lean.IR.BlockId}
    {sbase : Z}
    (hsι : μ.ι.blockOf said = some (sb, sbase))
    (hopd : (∃ (g : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[g]? = some pl ∧ pl.blk = sb) ∨
      ∃ x v, Maps.lookup x l = some v ∧ ex ≠ some x ∧
        PtrIn (sa, some [said]) v)
    (db : LLVM2Lean.IR.BlockId) (off n : Nat) :
    ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < n, ∀ q j as,
      s.mem.byteAt sb (off + i) ≠ .frag q j as := by
  intro _ _ _ i _ q j as hb
  obtain ⟨hg, hl⟩ := hnf _ _ _ _ _ hb
  rcases hopd with ⟨g, pl, h1, h2⟩ | ⟨x, v, h1, h2, h3⟩
  · exact hg g pl h1 h2
  · exact hl x v h1 h2 _ h3 sa said sbase rfl hsι

end Site

end Equiv.Sim.MemIntrSite

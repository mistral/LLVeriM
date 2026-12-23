import Equiv.Whole.CallDefF6Ret
import Equiv.Whole.PrefixLockLibCallIo
import Equiv.Whole.PrefixLockLocalsExp

/-!
# `LocalsInLogG` at the resumed position (CallDef6 (c), 3rd conjunct)

`CallDefF6Ret.CallDef6Resume` concludes `RelF4.LocalsInLogG q x2 (argvOf d)` at the resumed position
`x2 = ⟨{x.top with code := rest'}, x.callers, callWrite id v (retSt x.st st2 fm), y.log⟩`.
`localsInLogG_resume6` proves it from five of `CallDef6Resume`'s own premises, as the F5 resume does
(`WalkCallF5.call_step5_def_gen`, its `LocalsInLogG` bullet):

* **the caller's old locals**: `locals_callWrite`/`locals_retSt` give back `x`'s locals. `logG q x`
  grows to `logG q x2`: the log by `LogExt x.log y.log`, and `x2`'s globals are `st2`'s
  (`globals_retSt`; `callWrite` writes a local), which equal `x.st`'s by the premise;
* **the result `%id`**: F5 had a pointer-free result. At F6 it is `RetLive6`'s 4th conjunct
  (`LiveValF6`: each allocation id of `v` is in `logG q y`). `x2` has `y`'s log, and a `ret` keeps
  `y`'s globals (`globals_term_inr`), so `logG q y = logG q x2`.

`globals_term_inr`: a terminator run that returns (`.inr v`) keeps the globals. Every non-`invoke`
terminator is an `NF` tree (`PrefixLockLocalsExp.NF.denote_terminator`), whose returning runs keep
the globals (`PrefixLockLibCallIo.vrun_tailg`). An `invoke` always ends in `.inl` (it branches to
its normal or unwind label; `invoke_not_inr`).

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.CallDefF6RetLog

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv.Sim.VInstr (VRun VRun_bind VRun_ret)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Whole.RunHypF3 (VPos FTab RunsTo)
open Equiv.Whole.RunHypF3Reach (TauTo_bind_ret_inv)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- An `invoke` terminator never returns: both its outcomes branch (`.inl`). -/
theorem invoke_not_inr {F : FTab} (iid : instr_id) (a b c d e f) (md : List (metadata dtyp))
    {s s' : FusedS} {v : dvalue} :
    ¬ RunsTo F (denote_terminator ((iid, TERM_Invoke a b c d e f), md)) s (.inr v) s' := by
  intro h
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  obtain ⟨dt, fp⟩ := a
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, VRun_bind] at h
  obtain ⟨_, -, h⟩ := TauTo_bind_ret_inv h
  obtain ⟨_, -, h⟩ := TauTo_bind_ret_inv h
  obtain ⟨_, -, h⟩ := TauTo_bind_ret_inv h
  obtain ⟨_, -, h⟩ := TauTo_bind_ret_inv h
  obtain ⟨⟨st, r⟩, -, h⟩ := TauTo_bind_ret_inv h
  have key : ∀ (t : CFGtop Unit) (tgt : block_id) (st : FusedS),
      Equiv.Sim.VInstr.TauTo (VRun (mcfg_ctx F) (ITree.bind t fun _ => Ret (Sum.inl tgt)) st)
        (Ret (s', (Sum.inr v : block_id ⊕ dvalue))) → False := by
    intro t tgt st h
    rw [VRun_bind] at h
    obtain ⟨_, -, h⟩ := TauTo_bind_ret_inv h
    rw [VRun_ret] at h
    have e := Equiv.Whole.GlueExamples.TauTo_ret_det h (.refl _)
    simp at e
  cases r with
  | inl exn => exact key _ _ _ h
  | inr rv => cases iid <;> exact key _ _ _ h

/-- **A terminator run that returns keeps the globals.** -/
theorem globals_term_inr {F : FTab} {t : Equiv.Whole.RunHypF3.VTermT} {s s' : FusedS} {v : dvalue}
    (h : RunsTo F (denote_terminator t) s (.inr v) s') :
    Equiv.Sim.VInstr.globals s' = Equiv.Sim.VInstr.globals s := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  by_cases hi : ∃ a b c d e f, tm = TERM_Invoke a b c d e f
  · obtain ⟨a, b, c, d, e, f, rfl⟩ := hi
    exact (invoke_not_inr iid a b c d e f md h).elim
  · have hNF := Equiv.Whole.PrefixLockLocalsExp.NF.denote_terminator ((iid, tm), md)
      fun a b c d e f he => hi ⟨a, b, c, d, e, f, he⟩
    exact (Equiv.Whole.PrefixLockLibCallIo.vrun_tailg _ hNF s s' _ _
      (Equiv.Whole.GlueF4.OutTo.of_TauTo (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h))).2

/-- **`LocalsInLogG` at the resumed position, from the result's ids in `logG q y`**: the form of
`CallDefF6Ret.localsInLogG_resume6`'s helper (C) in `CallDefF6RetProof`, which it closes. The
excluded local `ex` is arbitrary, and the result's allocation ids come as `hv` (what `RetLive6`'s
4th `LiveValF6` conjunct gives). -/
theorem localsInLogG_resume_of {q : mcfg dtyp} {F : FTab} {ex : Option local_id} {x y : VPos}
    {rest' : code dtyp} {id : instr_id} {v : dvalue} {st2 : FusedS}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame}
    (hLG : Equiv.Whole.RelF4.LocalsInLogG q x ex) (hlx : Equiv.Whole.RunHypF3.LogExt x.log y.log)
    (hterm : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2)
    (hgl : Equiv.Sim.VInstr.globals st2 = Equiv.Sim.VInstr.globals x.st)
    (hv : ∀ aid ∈ Equiv.Whole.RelF3.dvAids v, (GlueF4.logG q y aid).isSome = true) :
    Equiv.Whole.RelF4.LocalsInLogG q ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm), y.log⟩ ex := by
  have hgl2 : Equiv.Sim.VInstr.globals
      (Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm)) =
      Equiv.Sim.VInstr.globals st2 := by
    cases id <;> rfl
  have hLx : ∀ aid, (GlueF4.logG q x aid).isSome = true →
      (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
        Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm), y.log⟩ aid).isSome =
        true := by
    intro aid h
    simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
    rw [hgl2, hgl]
    cases hxl : x.log aid with
    | some le => rw [hlx aid le hxl]; rfl
    | none =>
      rw [hxl] at h
      cases hyl : y.log aid <;> simp_all
  have hY : ∀ aid, (GlueF4.logG q y aid).isSome = true →
      (GlueF4.logG q ⟨{ x.top with code := rest' }, x.callers,
        Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm), y.log⟩ aid).isSome =
        true := by
    intro aid h
    simp only [GlueF4.logG, GlueF4.globalLogE] at h ⊢
    rw [hgl2, globals_term_inr hterm]
    exact h
  intro i u hu hi aid ha
  rw [Equiv.Whole.RelF1.locals_callWrite, Equiv.Sim.VInstr.locals_retSt] at hu
  cases id with
  | IId z =>
    simp only [Equiv.Sim.RMLaw.lookup_add] at hu
    split at hu
    · cases hu; exact hY aid (hv aid ha)
    · exact hLx aid (hLG i u hu hi aid ha)
  | IVoid _ => exact hLx aid (hLG i u hu hi aid ha)

/-- **`CallDef6Resume`'s `LocalsInLogG` conclusion**, from its premises `hLG`, the `ret` run,
`globals st2 = globals x.st`, `LogExt x.log y.log`, `RetLive6` and the resumed position. -/
theorem localsInLogG_resume6 {q : mcfg dtyp} {F : FTab} {d : Equiv.Corr.VDef} {x y x2 : VPos}
    {rest' : code dtyp} {id : instr_id} {v : dvalue} {st2 : FusedS}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame} {μ' : Equiv.Bridge.MemMap}
    {mem : LLVM2Lean.IR.Mem}
    (hLG : Equiv.Whole.RelF4.LocalsInLogG q x (Equiv.Corr.argvOf d))
    (hterm : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2)
    (hgl : Equiv.Sim.VInstr.globals st2 = Equiv.Sim.VInstr.globals x.st)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log y.log)
    (hRL : Equiv.Whole.GlueF6Step.RetLive6 q F μ' y mem)
    (hx2 : x2 = ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm), y.log⟩) :
    Equiv.Whole.RelF4.LocalsInLogG q x2 (Equiv.Corr.argvOf d) := by
  subst hx2
  exact localsInLogG_resume_of hLG hlx hterm hgl (hRL v st2 hterm).2.2.2

end Equiv.Whole.CallDefF6RetLog

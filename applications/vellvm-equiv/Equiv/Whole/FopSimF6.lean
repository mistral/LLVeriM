import Equiv.Whole.WalkOkF6
import Equiv.Whole.WalkOracleF5
import Equiv.Whole.F6Oracle
import Equiv.Sim.InstrF5
import Equiv.Corr.FactsF6
import Equiv.Corr.FragmentF5
import Equiv.Whole.OpWildF6
import Equiv.Whole.AllocaSimGlueF6

/-!
# The floating-point `op` class at F6

`fop_sim6` is the `isFOpD` helper of `OpSimF6`'s dispatch: F5's
`InstrF5.fop_sim5` at `LocalsLive6`/`MemF6`, with the count `(Rq6 x).length`. F6's oracle reads
for an op head are `F6.opReqs` (`Rq6`); F5's are `InstrF5Op.reqF {}`. Section `Bridge` shows that
`opReqs` is `reqF {}` mapped by `Req6.base` at an F5 float operation, so `OracleFrom6`'s hand-off
gives `fop_sim5`'s `OracleAt`.

The predicate is `OpSimF6.OpHead6 (fun e => isFOpD e = true)` unfolded, so that `OpSimF6` can import
this file and close its `fop_sim6` by this one without a cycle.

Status: proved. The bridge (`opReqs_reqF`), the oracle hand-off (`oracleAt_op6`), the core step (`fop_core6`, `fop_sim5` at MemF6/LocalsLive6), the fragment fact (`fop_facts6`) and `fop_sim6` itself (the `StepSide6` clauses: argv kept by SSA, `LeafConcl4` and `RootsF4` because a float result is no pointer) have no `sorry`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel ExpInstRel)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkStepF6
open Equiv.Whole.WalkOkF6
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)
open Equiv.Sim.InstrF5 (isFOpD)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Ops.FConv (dtFP fty)
open Equiv.Ops.FOps (dtD dtF)
open Equiv.Sim.InstrF5Op (reqF)
open Equiv.Whole.F6 (opReqs Req6)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Ops.FOracle (ansList OracleAt)

set_option autoImplicit false

namespace Equiv.Whole.FopSimF6

/-! ## Bridge: `opReqs` is `reqF {}` -/

section Bridge

/-- **`fadd`…`frem` at float or double**: F6's reads are F5's (`reqF {}`) as `Req6.base`. -/
theorem reqs_fbin {ι : PtrMap} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (op : AOp) (dbl : Bool) {e1 e2 : exp dtyp} {v1 v2 : dvalue} {x1 x2 : LLVM2Lean.IR.Val}
    (hv1 : Equiv.Sim.OpdF5.atomVal5 l genv (some (dtFP dbl)) e1 = some v1)
    (hv2 : Equiv.Sim.OpdF5.atomVal5 l genv (some (dtFP dbl)) e2 = some v2)
    (h1 : ValRel ι (dtFP dbl) v1 x1) (h2 : ValRel ι (dtFP dbl) v2 x2) :
    opReqs l genv (.OP_FBinop op.v [] (dtFP dbl) e1 e2) =
      (reqF ({} : LLVM2Lean.IR.FpCfg) l genv (.OP_FBinop op.v [] (dtFP dbl) e1 e2)).map Req6.base := by
  have htr : Equiv.Corr.fbinopTr op.v = some op.l := by cases op <;> rfl
  have hfm : Equiv.Sim.InstrFloat.fmfTr [] = {} := rfl
  cases dbl
  · cases h1 <;> cases h2 <;>
      simp only [dtFP, Bool.false_eq_true, ite_false] at hv1 hv2 ⊢ <;>
      simp [opReqs, reqF, htr, hv1, hv2, Equiv.Whole.F6.ftyOf, Equiv.Corr.fpArith?,
        Equiv.Whole.F6.fbitsAt, Equiv.Sim.InstrF5Op.fbinReq, Equiv.Sim.InstrFloat.eval_fop32,
        Equiv.Whole.F6.nanReq, Equiv.Sim.InstrF5Op.nanReq, Equiv.Ops.pickReads, dtF, hfm] <;> split <;> simp_all
  · cases h1 <;> cases h2 <;>
      simp only [dtFP, ite_true] at hv1 hv2 ⊢ <;>
      simp [opReqs, reqF, htr, hv1, hv2, Equiv.Whole.F6.ftyOf, Equiv.Corr.fpArith?,
        Equiv.Whole.F6.fbitsAt, Equiv.Sim.InstrF5Op.fbinReq, Equiv.Sim.InstrFloat.eval_fop64,
        Equiv.Whole.F6.nanReq, Equiv.Sim.InstrF5Op.nanReq, Equiv.Ops.pickReads, dtD, hfm] <;> split <;> simp_all

theorem reqs_fneg {ι : PtrMap} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (dbl : Bool) {e1 : exp dtyp} {v1 : dvalue} {x1 : LLVM2Lean.IR.Val}
    (hv1 : Equiv.Sim.OpdF5.atomVal5 l genv (some (dtFP dbl)) e1 = some v1)
    (h1 : ValRel ι (dtFP dbl) v1 x1) :
    opReqs l genv (.OP_Fneg [] (dtFP dbl, e1)) =
      (reqF ({} : LLVM2Lean.IR.FpCfg) l genv (.OP_Fneg [] (dtFP dbl, e1))).map Req6.base := by
  have hfm : Equiv.Sim.InstrFloat.fmfTr [] = {} := rfl
  cases dbl
  · cases h1 <;> simp only [dtFP, Bool.false_eq_true, ite_false] at hv1 ⊢ <;>
      simp [opReqs, reqF, hv1, Equiv.Sim.InstrF5Op.fnegReq, Equiv.Sim.InstrF5Op.nanReq,
        Equiv.Ops.pickReads, hfm, LLVM2Lean.IR.fnegCands, LLVM2Lean.IR.nszOpd] <;> exact (by decide : 1 < 2)
  · cases h1 <;> simp only [dtFP, ite_true] at hv1 ⊢ <;>
      simp [opReqs, reqF, hv1, Equiv.Sim.InstrF5Op.fnegReq, Equiv.Sim.InstrF5Op.nanReq,
        Equiv.Ops.pickReads, hfm, LLVM2Lean.IR.fnegCands, LLVM2Lean.IR.nszOpd] <;> exact (by decide : 1 < 2)

theorem reqs_fpext {ι : PtrMap} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {e1 : exp dtyp} {v1 : dvalue} {x1 : LLVM2Lean.IR.Val}
    (hv1 : Equiv.Sim.OpdF5.atomVal5 l genv (some dtF) e1 = some v1)
    (h1 : ValRel ι dtF v1 x1) :
    opReqs l genv (.OP_Conversion (.CONV_Pure (.Fpext [])) dtF e1 dtD) =
      (reqF ({} : LLVM2Lean.IR.FpCfg) l genv (.OP_Conversion (.CONV_Pure (.Fpext [])) dtF e1 dtD)).map Req6.base := by
  have hfm : Equiv.Sim.InstrFloat.fmfTr [] = {} := rfl
  have hp : ∀ {X Y : Type} (k : X → Y) (x : X),
      (k <$> (pure x : Vellvm.Semantics.EOU.EOU X)) = Vellvm.Semantics.EOU.EOU.raise_ret (k x) := fun _ _ => rfl
  cases h1 <;>
    simp [opReqs, reqF, hv1, Equiv.Whole.F6.ftyOf, Equiv.Corr.fpArith?, Equiv.Whole.F6.fbitsAt,
      Equiv.Sim.InstrF5Op.fpextReq, Equiv.Sim.InstrF5Op.nanReq, Equiv.Whole.F6.nanReq,
      Equiv.Ops.pickReads, hfm,
      Vellvm.Semantics.Operations.Conversion.convert_pure, Vellvm.Semantics.Operations.get_base_conversion_type, Vellvm.Semantics.Operations.convert_pure_base, hp] <;> split <;> simp_all

theorem reqs_fptrunc {ι : PtrMap} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {e1 : exp dtyp} {v1 : dvalue} {x1 : LLVM2Lean.IR.Val}
    (hv1 : Equiv.Sim.OpdF5.atomVal5 l genv (some dtD) e1 = some v1)
    (h1 : ValRel ι dtD v1 x1) :
    opReqs l genv (.OP_Conversion (.CONV_Pure (.Fptrunc [])) dtD e1 dtF) =
      (reqF ({} : LLVM2Lean.IR.FpCfg) l genv (.OP_Conversion (.CONV_Pure (.Fptrunc [])) dtD e1 dtF)).map Req6.base := by
  have hfm : Equiv.Sim.InstrFloat.fmfTr [] = {} := rfl
  have hp : ∀ {X Y : Type} (k : X → Y) (x : X),
      (k <$> (pure x : Vellvm.Semantics.EOU.EOU X)) = Vellvm.Semantics.EOU.EOU.raise_ret (k x) := fun _ _ => rfl
  cases h1 <;>
    simp [opReqs, reqF, hv1, Equiv.Whole.F6.ftyOf, Equiv.Corr.fpArith?, Equiv.Whole.F6.fbitsAt,
      Equiv.Sim.InstrF5Op.fptruncReq, Equiv.Sim.InstrF5Op.nanReq, Equiv.Whole.F6.nanReq,
      Equiv.Ops.pickReads, hfm,
      Vellvm.Semantics.Operations.Conversion.convert_pure, Vellvm.Semantics.Operations.get_base_conversion_type, Vellvm.Semantics.Operations.convert_pure_base, hp] <;> split <;> simp_all



theorem opReqs_reqF {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {e : exp dtyp} {i : Inst} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id}
    (hE : EnvRel ι sc Γ l ρ) (hI : Equiv.Sim.InstrFloat.FExpInstRel m sc e i)
    (hO : Equiv.Corr.opOkD5 false gl e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    opReqs l genv e = (reqF ({} : LLVM2Lean.IR.FpCfg) l genv e).map Req6.base := by
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have opd := fun {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
      (h : Equiv.Corr.OpdRel m sc dt e a) (ha : Equiv.Corr.atomD5 gl e = true)
      (ht5 : Equiv.Corr.tyD5 dt = true) (hpf : Equiv.Corr.ptrFreeD dt = true) (ht : TyRel dt t)
      (hc : LLVM2Lean.IR.Opd.check m Γ a t = .ok ()) =>
    Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv) (gl := gl) hE h
      (by simp [Equiv.Corr.tatomD5, ht5, ha]) hpf ht hc
  have ht5 : ∀ dbl, Equiv.Corr.tyD5 (dtFP dbl) = true := fun dbl => by cases dbl <;> rfl
  have hpf : ∀ dbl, Equiv.Corr.ptrFreeD (dtFP dbl) = true := fun dbl => by cases dbl <;> rfl
  cases hI with
  | @fbin op fm dbl e1 e2 a b cs _ hcs h1 h2 =>
    have hO' : fm = [] ∧ Equiv.Corr.atomD5 gl e1 = true ∧ Equiv.Corr.atomD5 gl e2 = true := by
      cases op <;> cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD,
        Equiv.Ops.FloatRound.AOp.v, dtFP, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1, ha2⟩ := hO'
    obtain ⟨v1, x1, hv1, -, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v2, x2, hv2, -, hr2⟩ := opd h2 ha2 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (b, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    exact reqs_fbin op dbl hv1 hv2 hr1 hr2
  | @fneg fm dbl e0 a _ h1 =>
    have hO' : fm = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtFP, dtD, dtF,
        and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, -, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    exact reqs_fneg dbl hv1 hr1
  | @fpext fs e0 a _ h1 =>
    have hO' : fs = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, -, hr1⟩ := opd h1 ha1 (ht5 false) (hpf false) (Equiv.Sim.InstrFloat.tyFP false)
      (hops (a, .fp .float) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    exact reqs_fpext hv1 hr1
  | @fptrunc fs e0 a _ _ h1 =>
    have hO' : fs = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, -, hr1⟩ := opd h1 ha1 (ht5 true) (hpf true) (Equiv.Sim.InstrFloat.tyFP true)
      (hops (a, .fp .double) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    exact reqs_fptrunc hv1 hr1
  | fcmp => simp [opReqs, reqF]
  | @fptoi signed => cases signed <;> simp [opReqs, reqF, Equiv.Ops.FConv.vFptoi]
  | @itofp signed => cases signed <;> simp [opReqs, reqF, Equiv.Ops.FConv.vItofp]
  | bitcast => simp [opReqs, reqF]

end Bridge

/-! ## The oracle answers the operation's reads -/

/-- **`WalkOracleF5.oracleAt_op5` at F6**: at a position whose head is an F5 operation, F6's
`OracleFrom6` over `VStep6`/`Rq6` answers the operation's reads `reqF {}` at any LLVM2Lean state
whose internal counter is `k` (`F6Oracle.oracleFrom6_handoff`, then the bridge `opReqs_reqF`). -/
theorem oracleAt_op6_rq {Rq : VPos → List Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {o : FVM.Orc} {x : VPos}
    {xid : local_id} {e : exp dtyp} {md : Equiv.Corr.VMd} {c : code dtyp} {k : Nat}
    {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ρ : Env} {iL : Inst} {gl : List global_id}
    (hcode : x.top.code = ((IId xid, INSTR_Op e), md) :: c)
    (hT : Equiv.Whole.F6.OracleFrom6 (Equiv.Whole.F6.VStep6 q F) Rq o x k)
    (hE : EnvRel ι sc Γ (locals x.st) ρ) (hER : ExpInstRel m sc e iL)
    (hF : Equiv.Corr.opOkD5 false gl e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ iL = .ok ())
    (hnf : isFOpD e = true)
    {s : LLVM2Lean.IR.St} (hk : FVM.HasTicks.tick s .int = k) :
    OracleAt o s (ansList (reqF ({} : LLVM2Lean.IR.FpCfg) (locals x.st)
      (globals x.st) e)) := by
  have hRx : Rq x = Equiv.Whole.F6.Rq6 x := hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode])
  have hFI : Equiv.Sim.InstrFloat.FInst iL := by
    cases hER with
    | @cast conv _ _ _ _ _ _ _ _ hc =>
      cases conv with
      | CONV_Pure c => cases c <;> simp_all [isFOpD, Equiv.Corr.convTr]
      | _ => simp_all [isFOpD, Equiv.Corr.convTr]
    | _ => simp_all [isFOpD, Equiv.Sim.InstrFloat.FInst]
  have hFE := Equiv.Sim.InstrFloat.fexp_of_corr hER hFI
  have hbr := opReqs_reqF (genv := globals x.st) hE hFE hF hw
  obtain ⟨v, -, -, hval, -, -, -, -⟩ :=
    haveI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
    Equiv.Sim.InstrF5Op.instrF5_step (H := LLVM2Lean.IR.Mem) (genv := globals x.st)
      (l := locals x.st) ({} : LLVM2Lean.IR.FpCfg) rfl LLVM2Lean.IR.I2PSlice.stop hE hFE hF hw
  obtain ⟨fr, cs, st, log⟩ := x
  simp only at hcode hval hT hbr hRx ⊢
  have hV : Equiv.Whole.F6.VStep6 q F ⟨fr, cs, st, log⟩
      ⟨{ fr with code := c }, cs, withLocals st (Maps.add xid v (locals st)), log⟩ :=
    Equiv.Whole.F6Mutations.vstep6_instr fr _ c cs st _ log log hcode rfl
      (fun r _ k => Equiv.Sim.InstrF5Op.VRun_instr_opF5 r xid e md fr.va k st v hval) rfl
      ⟨rfl, rfl⟩ rfl
  have h := Equiv.Whole.F6.oracleFrom6_handoff hT hV hk
  have hR : Rq ⟨fr, cs, st, log⟩ = opReqs (locals st) (globals st) e := by
    rw [hRx]; simp [Equiv.Whole.F6.Rq6, hcode]
  rw [hR, hbr] at h
  simpa [Equiv.Whole.F6.ansList6, ansList, Function.comp_def, Req6.ans] using h

/-- **`oracleAt_op6` at `Rq6`** (`oracleAt_op6_rq` at `F6.rqStd_rq6`). -/
theorem oracleAt_op6 {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {o : FVM.Orc} {x : VPos}
    {xid : local_id} {e : exp dtyp} {md : Equiv.Corr.VMd} {c : code dtyp} {k : Nat}
    {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ρ : Env} {iL : Inst} {gl : List global_id}
    (hcode : x.top.code = ((IId xid, INSTR_Op e), md) :: c)
    (hT : Equiv.Whole.F6.OracleFrom6 (Equiv.Whole.F6.VStep6 q F) Equiv.Whole.F6.Rq6 o x k)
    (hE : EnvRel ι sc Γ (locals x.st) ρ) (hER : ExpInstRel m sc e iL)
    (hF : Equiv.Corr.opOkD5 false gl e = true) (hw : LLVM2Lean.IR.Inst.wf m Γ iL = .ok ())
    (hnf : isFOpD e = true)
    {s : LLVM2Lean.IR.St} (hk : FVM.HasTicks.tick s .int = k) :
    OracleAt o s (ansList (reqF ({} : LLVM2Lean.IR.FpCfg) (locals x.st)
      (globals x.st) e)) :=
  oracleAt_op6_rq Equiv.Whole.F6.rqStd_rq6 hcode hT hE hER hF hw hnf hk

/-! ## The core step (`InstrF5.fop_sim5` at `MemF6`/`LocalsLive6`) -/

section Core
variable [Who]

omit [Who] in
/-- `LocalsLive6` after adding a local with no pointer leaf (`OpSimF6.LocalsLive6.add`'s case; kept
private here because `OpSimF6` imports this file). -/
private theorem localsLive6_addNP {wild : Bool} {μ : MemMap} {mem : LLVM2Lean.IR.Mem}
    {ex : Option local_id} {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val}
    (h : LocalsLive6 μ mem ex l ρ wild)
    (hv : ∀ p, ¬ PtrIn p v) (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ mem ex (Maps.add x v l) (ρ.push w) wild := by
  refine ⟨fun y u hy hey p hp => ?_, ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact (hv p hp).elim
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · cases wild
    · intro u hu
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h.2 u hu
      · exact hw
    · trivial

omit [Who] in
/-- `CodeLeaf6` after adding a local with no pointer leaf, at any `s'`. -/
private theorem codeLeaf6_addNP {m : Module} {μ : MemMap} {s s' : St} {ex : Option local_id}
    {l : local_env} {x : local_id} {v : dvalue} (hv : ∀ p, ¬ PtrIn p v) :
    CodeLeaf6 m μ μ s s' ex l (Maps.add x v l) := by
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact (hv _ hu).elim
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

omit [Who] in
/-- A value related at a type without pointers is no pointer (for `RelF4.rootsF4_push_nonptr`). -/
private theorem val_not_ptr {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} {t : LLVM2Lean.IR.Ty}
    (h : ValRel ι dt v w) (ht : TyRel dt t) (hn : Equiv.Sim.InstrF3.tyNoPtr t = true) :
    ∀ q, w ≠ .ptr q := by
  intro q hq
  cases h with
  | ptr => cases ht; simp [Equiv.Sim.InstrF3.tyNoPtr] at hn
  | poison _ t' h0 =>
    have := Equiv.Bridge.toTy?_complete ht
    rw [h0] at this; cases this
    cases t <;> simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill, Equiv.Sim.InstrF3.tyNoPtr] at hq hn
  | _ => cases hq

/-- **The F6 core of a floating-point operation** (`InstrF5.fop_sim5` at `MemF6`/`LocalsLive6`, any
`Side`): the step is ok, advances the counter by the reads, and meets `Side` if `hside` gives it. -/
theorem fop_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hfp : cfg.fp.reads = .several)
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD5 false gl op = true) (hnf : isFOpD op = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hO : OracleAt o s (ansList (reqF cfg.fp l genv op)))
    (hside : ∀ v (w : Val) tk, (∀ p, ¬ PtrIn p v) → (∀ q, w ≠ .ptr q) →
      Side μ (Maps.add x v l) (ρ.push w) σ (FVM.HasTicks.setTicks s tk)) :
    CodeSim6A (reqF cfg.fp l genv op).length Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op op), md)] [i] wild Ad := by
  have hFI : Equiv.Sim.InstrFloat.FInst i := by
    cases hI with
    | @cast conv _ _ _ _ _ _ _ _ hc =>
      cases conv with
      | CONV_Pure c => cases c <;> simp_all [isFOpD, Equiv.Corr.convTr]
      | _ => simp_all [isFOpD, Equiv.Corr.convTr]
    | _ => simp_all [isFOpD, Equiv.Sim.InstrFloat.FInst]
  have hFE := Equiv.Sim.InstrFloat.fexp_of_corr hI hFI
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  obtain ⟨v, w, dt, hval, hty, hrel, -, hrun⟩ :=
    Equiv.Sim.InstrF5Op.instrF5_step (H := LLVM2Lean.IR.Mem) (genv := genv) cfg.fp hfp sl hE.toEnvRel hFE
      hF hw
  obtain ⟨s', hex, hT, htk, -⟩ := hrun o s [] (by simpa using hO)
  have hNP : Equiv.Sim.InstrF3.tyNoPtr i.resultTy = true := by
    cases hFE <;> first | rfl | (rename_i p _ _ _; cases p <;> rfl)
  obtain ⟨hv1, hv2⟩ := Equiv.Sim.InstrF3.noPtr_of_valRel hrel hty hNP
  have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx hty hrel
    (fun _ => Equiv.Whole.OpWildF6.wildPairV_of_noPtr hrel hv1 hv2)
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t (ρ.push w) rest)).run o s' := by
    intro call t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
      FVM.blockStep_lift_bind]
    rw [Equiv.Sim.CodeSim.exec_tgt_opF hFE ρ [] cfg.fp sl m.target]
    exact LLVM2Lean.IR.run_bind_ret hex
  obtain ⟨tk, rfl⟩ := hT
  have hLF : Equiv.Sim.InstrF3.LFrameStep s (FVM.HasTicks.setTicks s tk) := by
    cases hfs : s.mem.frames with
    | nil => exact absurd hfs hfr
    | cons fr frs => exact ⟨⟨fr, fr, frs, hfs, hfs⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, FVM.HasTicks.setTicks s tk, ⟨Equiv.Bridge.MemMap.Le.refl _, ?_, hM,
    localsLive6_addNP hL hv1 hv2,
    Equiv.Sim.InstrF3.AllocaNew.refl _ _ _ _,
    Equiv.Sim.InstrF3.AllocaFresh.single (fun _ _ h => by cases h),
    Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
      (Equiv.Sim.InstrF3.CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
        (fun _ fr h b hb => ⟨fr, h, hb⟩))),
    fun fs fr h => ⟨fr, h⟩, hLF, fun r va kv st h1 h2 h3 => ?_, hstep,
    ?_⟩, htk, hside v w tk hv1 (val_not_ptr hrel hty hNP)⟩
  · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE2
  · rw [denote_code_cons, bind_bind]
    refine (Equiv.Sim.InstrF5Op.VRun_instr_opF5 r x op md va _ st v (by rw [h2, h3]; exact hval)).trans ?_
    rw [denote_code_nil, bind_ret_l, h2]
    have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
      subst h1; rfl
    rw [this]; exact .refl _
  · exact codeLeaf6_addNP hv1

end Core

/-! ## The instruction facts (`InF6`) -/

section Facts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX

/-- A private copy of `Equiv.Corr.FactsF6.instrX6_of_mem` (`FactsF6Heads`). -/
private theorem instrX6_of_mem6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md}
    (hi : ((id, i), md) ∈ b.blk_code) :
    ∃ ha id0 i0, instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, i0) = true ∧
      i = tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (resolve_instr (attribute_groups p) (callee_attrs p) i0) := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  have h := hbs b0 hb0
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  have hx := (h.1.2 _ hm).1
  simp only [Prod.mk.injEq] at he
  exact ⟨_, id0, i0, hx, he.1.2.symm⟩

/-- **The facts of an F6 floating-point operation** in a block of `lower p`: it is `opOkD5`
(`opX 6` of a float operation is `opX 5`'s, since `opF6` has no float operation; then
`LowerF5.opX5_ft`). -/
theorem fop_facts6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {op : exp dtyp} {md}
    (hi : ((IId x, INSTR_Op op), md) ∈ b.blk_code) (hnf : Equiv.Sim.InstrF5.isFOpD op = true) :
    Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) op = true := by
  obtain ⟨ha, id0, i0, hx, he⟩ := instrX6_of_mem6 hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  cases i0 <;> simp [resolve_instr, tfmap] at he
  rename_i op0
  subst he
  have hop : opX 6 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    cases id0 with
    | IVoid _ => simp [instrX, instrOk, instrF3] at hx
    | IId _ =>
      simp only [instrX, Bool.or_eq_true] at hx
      rcases hx with (h | h) | h
      · simp only [instrOk] at h; simp [opX, h]
      · simpa using h
      · simp [instrF3] at h
  have ax := Equiv.Corr.FactsF6.atomX_six (Equiv.Corr.FactsF6.envOf p).gl
  have h5 : opX 5 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at hop ⊢
    rcases hop with ((((h | h) | h) | h) | ⟨-, h⟩)
    · exact .inl (.inl (.inl (.inl h)))
    · exfalso; have h := h.2; revert h hnf
      cases op0 <;> simp [opF2, ft_exp, Equiv.Sim.InstrF5.isFOpD]
      rename_i c _ _ _; cases c with
      | CONV_Pure c => cases c <;> simp
      | _ => simp
    · exfalso; have h := h.2; revert h hnf
      cases op0 <;> simp [opF3, ft_exp, Equiv.Sim.InstrF5.isFOpD]
    · refine .inl (.inr ⟨by decide, ?_⟩); have h := h.2; revert h
      unfold opF5; split <;> intro h <;> simp_all
    · exfalso; revert h hnf
      cases op0 <;> simp [opF6, ft_exp, Equiv.Sim.InstrF5.isFOpD]
      rename_i c _ _ _; cases c with
      | CONV_Impure c => cases c <;> simp
      | _ => simp
  have := Equiv.Corr.LowerF5.opX5_ft env _ false op0 h5
  simpa [Equiv.Corr.FactsF6.envOf] using this

end Facts

/-! ## The class helper -/

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **A floating-point operation** (`InstrF5.fop_sim5` at F6), at `OpSimF6.OpHead6 (isFOpD · = true)`
unfolded. -/
theorem fop_sim6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .op ∧ ∃ e : exp dtyp, i.1.2 = .INSTR_Op e ∧ isFOpD e = true) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨-, e, hie, hnf⟩ := hP
  simp only at hie
  subst hie
  cases hI with
  | op hER =>
    rename_i x0
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hF := fop_facts6 hF6 hdm hbm him hnf
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Op e) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.op (x := x0) (md := md) hER)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ wild := by
      have := Equiv.Whole.AllocaSimGlueF6.localsLive6_of_liveF6' hinv.1; rwa [hst] at this
    cases hIm with
    | op hER' =>
    have hgenv : globals st = genv := hFV.2.1
    have hRq : (Equiv.Whole.F6.Rq6 x).length = (reqF ({} : LLVM2Lean.IR.FpCfg) (locals st) genv e).length := by
      have hFI : Equiv.Sim.InstrFloat.FInst iL := by
        cases hER with
        | @cast conv _ _ _ _ _ _ _ _ hc =>
          cases conv with
          | CONV_Pure c => cases c <;> simp_all [isFOpD, Equiv.Corr.convTr]
          | _ => simp_all [isFOpD, Equiv.Corr.convTr]
        | _ => simp_all [isFOpD, Equiv.Sim.InstrFloat.FInst]
      have hbr := opReqs_reqF (genv := genv) hE.toEnvRel (Equiv.Sim.InstrFloat.fexp_of_corr hER' hFI) hF hw
      have : Equiv.Whole.F6.Rq6 x = opReqs (locals x.st) (globals x.st) e := by
        simp [Equiv.Whole.F6.Rq6, hcode]
      rw [this, hst, hgenv, hbr, List.length_map]
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
    have hO : OracleAt o s (ansList (reqF ({} : LLVM2Lean.IR.FpCfg) (locals st) genv e)) := by
      have := oracleAt_op6_rq hRqN (q := Equiv.Corr.lower p) (k := FVM.HasTicks.tick s .int) hcode hT
        (by rw [hst]; exact hE.toEnvRel) hER' hF hw hnf rfl
      rwa [hst, hgenv] at this
    letI : Who := Who.main
    refine fop_core6 (gl := Equiv.Corr.globNamesD (Equiv.Corr.lower p)) {} cl.f cl.fn lb o genv rfl
      hE hER' hF hnf hx hw hL hMF hfr hO ?_
    intro v w' tk hv hw'
    show StepSide6 _ _ _ _ _ _ _ _ _ _ _ _
    refine ⟨fun y t anns h => by simp at h, ?_, ?_, ?_⟩
    · -- `argv` is kept: it is a parameter, so not the new local `x0` (SSA)
      intro y hy
      obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
      obtain ⟨d', w'', hd', hw'', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
      rw [hd0] at hd'; cases hd'; rw [hw0] at hw''; cases hw''
      have hargs : ∃ a0, d.df_args = [a0, y] := by
        unfold Equiv.Corr.argvOf at hy
        split at hy
        · split at hy
          · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
          · cases hy
        · cases hy
      obtain ⟨a0, hargs⟩ := hargs
      obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
      rw [hvb] at hvb'; cases hvb'
      obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
        (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
      rw [hsc] at hsc'
      have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
      subst hsc0
      have hy0 : y ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
      have hne : x0 ≠ y := by
        rintro rfl
        rw [List.filterMap_append, List.filterMap_append] at hN0
        have := (List.nodup_append.1 hN0).2.2 x0 (List.mem_append_left _ hy0) x0
          (by simp [Equiv.Corr.slotOf]) rfl
        exact this
      rw [hst, Equiv.Sim.RMLaw.lookup_add]; simp [hne]
    · -- `LeafConcl4` (`WalkLeafF5.localsInLogG_leaf5_op`'s proof: no new leaf, log unchanged)
      intro log' hlog
      have hl' : log' = x.log := by simpa [Equiv.Whole.RunHypF3.logAfter] using hlog
      subst hl'
      subst hst
      refine ⟨fun j u hu hj aid ha => ?_, fun _ _ _ hr => .inl ?_⟩
      · simp only [Equiv.Sim.VInstr.locals_withLocals] at hu
        by_cases hji : x0 = j
        · subst hji
          rw [Equiv.Sim.RMLaw.lookup_add_eq] at hu; cases hu
          obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
          exact (hv _ hp).elim
        · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hu
          exact .inl ⟨j, u, hu, hj, ha⟩
      · simpa [withLocals] using hr
    · -- `RootsF4` (`RelF4.rootsF4_push_nonptr`: a float result is no pointer)
      have hsc' : sc0 ++ Equiv.Corr.codeSlots (pre ++ [((IId x0, INSTR_Op e), md)]) =
          (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (IId x0)] := by
        simp [Equiv.Corr.codeSlots, List.append_assoc]
      rw [hsc']
      refine Equiv.Whole.RelF4.rootsF4_push_nonptr hRt (fun q => hw' _) (fun i => ?_) rfl rfl
      simp only [Equiv.Corr.slotOf, Option.some.injEq, Equiv.Whole.RelF4.lvF4, Equiv.Sim.RMLaw.lookup_add]
      by_cases h : x0 = i
      · subst h; simp only [ite_true]
        rcases v with ⟨⟩ | _ <;> try rfl
        rename_i bv; cases bv <;> try rfl
        exact (hv _ .base).elim
      · simp only [h, ite_false]

/-- **`fop_sim6` at `Rq6`** (`fop_sim6_rq` at `F6.rqStd_rq6`). -/
theorem fop_sim6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .op ∧ ∃ e : exp dtyp, i.1.2 = .INSTR_Op e ∧ isFOpD e = true) wild :=
  fop_sim6_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

end Steps

namespace Examples

/-! Rule 6. The instance is `snan.ll`'s `%2 = fadd double %0, %1` at `sNaN(1)`, `3.14`
(`InstrF5Examples`), at any F6 position whose head it is: `OracleFrom6` forces the oracle's answer
at the counter to be Vellvm's NaN index 4 (the hand-off `oracleAt_op6` that `fop_sim6` feeds to
`fop_core6`). The mutation is `Orc.zero`: no run from such a position is answered by it, so the
hand-off does not hold vacuously. -/

open Equiv.Sim.InstrF5Examples (x2 hIF hEF hwF tick_sE)
open Equiv.Sim.InstrF5Op.Examples (gE lN ansList_snan opOk_eAdd)
open Equiv.Sim.InstrFloatEx (x0 x1 eAdd iAdd)

/-- **Instance**: at an F6 position whose head is `snan.ll`'s `fadd` on `lN`, `OracleFrom6` at
counter `0` answers the `fadd`'s read with index 4. -/
theorem oracleAt_op6_snan {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {o : FVM.Orc} {x : VPos}
    {md : Equiv.Corr.VMd} {c : code dtyp}
    (hcode : x.top.code = ((IId x2, INSTR_Op eAdd), md) :: c)
    (hl : locals x.st = lN) (hg : globals x.st = gE)
    (hT : Equiv.Whole.F6.OracleFrom6 (Equiv.Whole.F6.VStep6 q F) Equiv.Whole.F6.Rq6 o x 0) :
    o.int 0 = 4 := by
  have hER : Equiv.Corr.ExpInstRel Equiv.Sim.InstrF3.AllocaSimExamples.mE [some x0, some x1] eAdd iAdd := by
    cases hIF; assumption
  have h := oracleAt_op6 (gl := []) hcode hT (hl ▸ hEF) hER opOk_eAdd hwF rfl tick_sE
  rw [hl, hg, ansList_snan] at h
  simpa [tick_sE] using h 0 (by simp)

/-- **Mutation (the oracle)**: `Orc.zero` answers `0`, not `4`, so it is not `OracleFrom6` from
such a position. -/
example {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hcode : x.top.code = ((IId x2, INSTR_Op eAdd), md) :: c)
    (hl : locals x.st = lN) (hg : globals x.st = gE) :
    ¬ Equiv.Whole.F6.OracleFrom6 (Equiv.Whole.F6.VStep6 q F) Equiv.Whole.F6.Rq6 FVM.Orc.zero x 0 :=
  fun hT => by
    have := oracleAt_op6_snan hcode hl hg hT
    simp [FVM.Orc.zero] at this

/-- **Mutation (`isFOpD`)**: an integer `icmp` is not a floating-point op, so `fop_sim6`'s class
excludes it. -/
example : isFOpD (.OP_ICmp false .Eq (.DTYPE_Base (.DTYPE_I 64)) (.EXP_Ident (.ID_Local x0))
    (.EXP_Ident (.ID_Local x1)) : exp dtyp) = false := by decide

end Examples

end Equiv.Whole.FopSimF6

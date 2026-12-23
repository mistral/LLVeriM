import Equiv.Sim.OpdF5
import Equiv.Sim.CodeSim
import Equiv.Sim.InstrFloatCorr
import Equiv.Sim.InstrFloatEx
import Equiv.Ops.FloatOracleList
import Equiv.Ops.FloatCandsMem
import Equiv.Whole.GlueF5

/-!
# F5's float operation step, threaded through the oracle

**Statements** **and proofs**.
`CodeSim.instrF_step` runs an **E1** float instruction: its value is
fixed before the oracle, and every oracle gives it. F5's headline is **E3** (`equiv_F5_stmt`): a
NaN result is one of LLVM2Lean's candidates, and only an oracle that answers the instruction's
`pick` with Vellvm's index gives it (D-0011). The glue builds one oracle for the
whole run, `FOracle.oracleOf rs`, from the list `rs` of the run's reads, in order
(`FloatOracleList`; `RelF5.OracleFrom`). This file gives the code
step what it needs at one float operation:

* `opValF5 l genv e`: Vellvm's result of an F5 float operation (`VInstrFloat.opValF` with F5's
  atoms, `OpdF5.atomVal5`: float literals and globals), with `VRun_opF5`/`VRun_instr_opF5` (proved,
  as `VInstrFloat.VRun_opF`/`VRun_instr_opF`).
* `reqF fp l genv e : List Req`: **the reads LLVM2Lean's instruction makes**, as Vellvm's run
  determines them. For `fadd`/`fsub`/`fmul`/`fdiv`, `fneg`, `fpext` and `fptrunc`, `cs` is
  LLVM2Lean's candidate list on the bits of Vellvm's operands (`fbinCands`, `fnegCands`,
  `fpcastCands`), and `z` the bits of Vellvm's result. The instruction reads once exactly when `pick`
  reads (`pickReads fp cs`: two or more candidates at `FpReads.several`), and the read wants
  Vellvm's index `cs.idxOf z` (`nanReq`). Every other F5 operation (`fcmp`, `fptoui`/`fptosi`,
  `uitofp`/`sitofp` without `nsz`, `bitcast`), and a poison operand, reads nothing: `[]`.
  `reqF` is the read list **at `FpReads.several` only** (`instrF5_step`'s `hfp`, LLVM2Lean's
  default `SemCfg`): at another `FpReads` setting `pick` reads differently and `reqF` does not
  describe the run.
  The `pick` sites of LLVM2Lean that `reqF` does **not** list, and why each is out of F5: the contraction choice `either`/`pickAlt` (`fmfTr` with `contract`; `opOkD5` requires
  `fm.isEmpty`), `llvm.fmuladd.*` (an intrinsic call: F5 calls only definitions and
  `FragmentX.libDecls`, which has no `fmuladd`, `declOk`; D-0040), and `frem` (not in F5: `opF5`
  and `fbinopTr` exclude it).
* `instrF5_step`: **the step**. For a related float instruction of F5 (`FExpInstRel`, `opOkD5`) at
  LLVM2Lean's configuration (`fp.reads = .several`, the default `SemCfg`'s): Vellvm's result is a
  value `v` (no UB, no error), related to a value `w` fixed **before** the oracle; every read of
  `reqF` is well formed (`Req.Ok`: Vellvm's bits are a candidate, `FloatCandsMem`); and **at every
  oracle `o` and state `s` whose next answers are `ansList (reqF … ++ rest)`** (`OracleAt`), the
  instruction returns `w` with no event, changes only the counters (`TicksOnly`), advances the
  internal counter by `(reqF …).length`, and leaves `rest` (`OracleAt o s' (ansList rest)`).

  So the oracle quantifier stays where E3 puts it: the glue picks the one oracle `oracleOf rs`
  (`LibOk`, `libOk_oracleOf`) before the run, and this lemma consumes its answers in order. There
  is no `E1Ok`/`NoNaNRes` hypothesis: NaN results are covered. `ItofpFits` (D-0033) is not a
  hypothesis either: `opOkD5` bounds the widths (`GlueF5.itofpFits_of_width`). `opOkD5` also
  excludes every fast-math flag (`fm.isEmpty`), so there is no contraction (`Contract ∉ fm`) and no
  `nnan`/`ninf` (under which `fbinCands` may be empty while Vellvm returns a NaN: the mutation
  `fadd_nnan_poison` below).

  **Why `pickAns` and not Vellvm's raw index**. `Req.ans (.nan cs i)`
  is `pickAns cs i`: `i`, or `i + cs.length` when `i = 1`. `decCand (d :: ds) n = decList d ds n`
  is cyclic modulo `ds.length + 1 = cs.length` (vendor `Sem/Float.lean:65`, FVM `decList`), and
  `pick` only reads when `cs.length ≥ 2` (`Sem/Float.lean:92`), so `pickAns cs i` decodes to
  `cs[i]` (`decCand_pickAns`) and is never `1` (`pickAns_ne_one`). Every internal answer is then
  `≠ 1`, which is `LibOk`'s internal clause (`libOk_oracleOf`): F4's library lock applies to the
  oracle unchanged, and F5 depends on no exact-libok lemma (`libok-exact`).

## Rule 6

`Examples` below, on `third_party/vellvm/tests/llvm-arith/double/snan.ll` (`fadd double sNaN(1),
3.14`) and `fadd double 1.0, 2.0`, with `InstrFloatEx`'s environments:

* instance `reqF_snan`: one read, wanting index 4 of six candidates (`InstrFloatEx.cands_snan`),
  well formed; `fadd_snan_step`: every premise of `instrF5_step` is proved, and at `oracleOf` of
  that read LLVM2Lean returns Vellvm's `0x7FF0000000000001`;
* instance `reqF_e1`: `1.0 + 2.0` reads nothing;
* mutation `not_oracleAt_zero`: at `Orc.zero` the `OracleAt` premise fails (the answer `4` is
  needed), and the run there is the preferred NaN (`InstrFloatEx.fadd_snan_zero`), not Vellvm's;
* mutation `not_opOkD5_nnan`/`fadd_nnan_poison`: with `nnan` (excluded by `opOkD5`), LLVM2Lean's
  candidate list is empty and its result is poison at every oracle, while Vellvm's is a NaN value;
* mutation `not_opOkD5_frem`: `frem` is outside F5 (Vellvm errors on it, `double_op`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Sim.VInstrFloat (bitcastV denote_exp'_fbinop denote_exp'_fneg denote_exp'_fcmp
  denote_exp'_bitcast)
open Equiv.Sim.OpdF5 (atomVal5 VRun_atom5)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Sim.InstrFloat (FExpInstRel fmfTr)
open Equiv.Sim.CodeSim (TicksOnly)
open Equiv.Ops.FOracle (Req ansList OracleAt pickAns oracleOf)
open Equiv.Ops (pickReads runMG)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64)
open LLVM2Lean.IR (Env Ctx Val Inst Module MG StG LHeap Who FpCfg I2PSlice)
open FVM (Orc)
open Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float)

set_option autoImplicit false

namespace Equiv.Sim.InstrF5Op

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm's result of an F5 float operation -/

section VRunSec

/-- The result of an F5 floating-point operation whose operands are F5 atoms (`atomVal5`), in the
locals `l` and the global environment `genv` (`none` when an operand has no value, or for another
operation). `VInstrFloat.opValF` at F5's atoms. -/
def opValF5 (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    exp dtyp → Option (EOU dvalue)
  | OP_FBinop fop _ dt a b => do
      let v1 ← atomVal5 l genv (some dt) a
      let v2 ← atomVal5 l genv (some dt) b
      pure (eval_fop fop dt v1 v2)
  | OP_Fneg _ (dt, a) => do
      let v ← atomVal5 l genv (some dt) a
      pure (eval_fneg dt v)
  | OP_FCmp c _ dt a b => do
      let v1 ← atomVal5 l genv (some dt) a
      let v2 ← atomVal5 l genv (some dt) b
      pure (eval_fcmp c dt v1 v2)
  | OP_Conversion (CONV_Pure c) dt a dt' => do
      let v ← atomVal5 l genv (some dt) a
      pure (Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt')
  | OP_Conversion .CONV_Bitcast dt a dt' => do
      let v ← atomVal5 l genv (some dt) a
      pure (bitcastV dt v dt')
  | _ => none

/-- **An F5 operation evaluates its atom operands, then is its `EOU` result** (`opValF5`), after
finitely many `Tau`s, with the state unchanged. -/
theorem VRun_opF5 {R O : Type} (r : Runner R O) (op : exp dtyp) (k : dvalue → CFGtop R)
    (s : FusedS) (res : EOU dvalue) (h : opValF5 (locals s) (globals s) op = some res) :
    TauTo (r.run (ITree.bind (denote_exp' none op) k) s) (r.run (ITree.bind (EOU_to_itree res) k) s) := by
  unfold opValF5 at h
  split at h
  · rename_i fop fm dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_fbinop, bind_bind]
    refine (VRun_atom5 r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom5 r _ _ _ s v2 h2
  · rename_i fm dt a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_fneg, bind_bind]
    exact VRun_atom5 r _ _ _ s v h1
  · rename_i c fm dt a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v1, h1, v2, h2, rfl⟩ := h
    rw [denote_exp'_fcmp, bind_bind]
    refine (VRun_atom5 r _ _ _ s v1 h1).trans ?_
    rw [bind_bind]
    exact VRun_atom5 r _ _ _ s v2 h2
  · rename_i c dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_conv, bind_bind]
    exact VRun_atom5 r _ _ _ s v h1
  · rename_i dt a dt'
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, h1, rfl⟩ := h
    rw [denote_exp'_bitcast, bind_bind]
    exact VRun_atom5 r _ _ _ s v h1
  · cases h

/-- **An F5 instruction `%id = op` whose result is a value writes it to the local environment.** -/
theorem VRun_instr_opF5 {R O : Type} (r : Runner R O) (id : raw_id) (op : exp dtyp)
    (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R) (s : FusedS) (v : dvalue)
    (h : opValF5 (locals s) (globals s) op = some (raise_ret v)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Op op), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add id v (locals s)))) := by
  rw [denote_instr_op, bind_bind]
  refine (VRun_opF5 r op _ s _ h).trans ?_
  rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

end VRunSec

/-! ## The reads of a float operation -/

/-- The read of a `pick fp cs` whose result must be `z`: one NaN request at `z`'s index when `pick`
reads, none otherwise. -/
def nanReq {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) (z : BitVec w) : List Req :=
  if pickReads fp cs then [.nan cs (cs.idxOf z)] else []

/-- `fadd`…`fdiv` on two `double`/`float` values: the read of LLVM2Lean's `pick` among its
candidates on the operands' bits, at Vellvm's result. -/
def fbinReq (fp : FpCfg) (op : LLVM2Lean.IR.FBinOp) (fop : fbinop) (fm : List fast_math) (dt : dtyp) :
    dvalue → dvalue → List Req
  | v1@(.DVALUE_Base (.DVALUE_Double f)), v2@(.DVALUE_Base (.DVALUE_Double g)) =>
      match eval_fop fop dt v1 v2 with
      | raise_ret (.DVALUE_Base (.DVALUE_Double z)) =>
          nanReq fp (LLVM2Lean.IR.fbinCands fp.nan op (fmfTr fm) .double (toBits64 f) (toBits64 g))
            (toBits64 z)
      | _ => []
  | v1@(.DVALUE_Base (.DVALUE_Float f)), v2@(.DVALUE_Base (.DVALUE_Float g)) =>
      match eval_fop fop dt v1 v2 with
      | raise_ret (.DVALUE_Base (.DVALUE_Float z)) =>
          nanReq fp (LLVM2Lean.IR.fbinCands fp.nan op (fmfTr fm) .float (toBits32 f) (toBits32 g))
            (toBits32 z)
      | _ => []
  | _, _ => []

/-- `fneg` on a `double`/`float` value (`eval_fneg_base`: `Float.neg`/`Float32.neg`). -/
def fnegReq (fp : FpCfg) (fm : List fast_math) : dvalue → List Req
  | .DVALUE_Base (.DVALUE_Double f) =>
      nanReq fp (LLVM2Lean.IR.fnegCands (fmfTr fm) .double (toBits64 f)) (toBits64 (Floats.Float.neg f))
  | .DVALUE_Base (.DVALUE_Float f) =>
      nanReq fp (LLVM2Lean.IR.fnegCands (fmfTr fm) .float (toBits32 f)) (toBits32 (Floats.Float32.neg f))
  | _ => []

/-- `fpext` of a `float` value (`float_to_double`). -/
def fpextReq (fp : FpCfg) (fm : List fast_math) : dvalue → List Req
  | .DVALUE_Base (.DVALUE_Float g) =>
      nanReq fp (LLVM2Lean.IR.fpcastCands fp.nan (fmfTr fm) .float .double (toBits32 g))
        (toBits64 (float_to_double g))
  | _ => []

/-- `fptrunc` of a `double` value (`double_to_float`). -/
def fptruncReq (fp : FpCfg) (fm : List fast_math) : dvalue → List Req
  | .DVALUE_Base (.DVALUE_Double g) =>
      nanReq fp (LLVM2Lean.IR.fpcastCands fp.nan (fmfTr fm) .double .float (toBits64 g))
        (toBits32 (double_to_float g))
  | _ => []

/-- **The internal reads of LLVM2Lean's float instruction**, from Vellvm's operand values in the
locals `l` and globals `genv` (module docstring). `[]` for an operation that never reads (`fcmp`,
`fptoui`/`fptosi`, `uitofp`/`sitofp`, `bitcast`), for `frem` (not in F5), for a poison operand and
for an operand without a value. -/
def reqF (fp : FpCfg) (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    exp dtyp → List Req
  | OP_FBinop fop fm dt a b =>
      match Equiv.Corr.fbinopTr fop, atomVal5 l genv (some dt) a, atomVal5 l genv (some dt) b with
      | some op, some v1, some v2 => fbinReq fp op fop fm dt v1 v2
      | _, _, _ => []
  | OP_Fneg fm (dt, a) =>
      match atomVal5 l genv (some dt) a with
      | some v => fnegReq fp fm v
      | none => []
  | OP_Conversion (CONV_Pure (Fpext fm)) dt a _ =>
      match atomVal5 l genv (some dt) a with
      | some v => fpextReq fp fm v
      | none => []
  | OP_Conversion (CONV_Pure (Fptrunc fm)) dt a _ =>
      match atomVal5 l genv (some dt) a with
      | some v => fptruncReq fp fm v
      | none => []
  | _ => []

/-! ## Per-operation steps (proof of `instrF5_step`) -/

section StepAux
open LLVM2Lean.IR (MG StG LHeap Who FpCfg Val PVal decCand)
open Equiv.Ops (pickReads pickIdx pickSt)
open Equiv.Ops.FOracle
open Equiv.Sim.CodeSim (TicksOnly)
open Equiv.Sim.InstrF5Op (nanReq)


section
variable {H : Type} [LHeap H] {w : Nat}

omit [LHeap H] in
theorem pickStep (fp : FpCfg) (hfp : fp.reads = .several) (cs : List (BitVec w)) (z : PVal w)
    (rq : List Req)
    (hq : (cs = [] ∧ z = .poison ∧ rq = []) ∨ ∃ y, z = .val y ∧ y ∈ cs ∧ rq = nanReq fp cs y) :
    (∀ r ∈ rq, r.Ok) ∧ ∀ (o : FVM.Orc) (s : StG H) (rest : List Req),
      OracleAt o s (ansList (rq ++ rest)) →
      decCand cs (pickIdx fp cs o s) = z ∧ TicksOnly s (pickSt fp cs s) ∧
      FVM.HasTicks.tick (pickSt fp cs s) .int = FVM.HasTicks.tick s .int + rq.length ∧
      OracleAt o (pickSt fp cs s) (ansList rest) := by
  have hT : ∀ s : StG H, TicksOnly s (pickSt fp cs s) := fun s => by
    unfold pickSt; split
    · exact .bump s _
    · exact .refl s
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨y, rfl, hy, rfl⟩
  · have hr : pickReads fp ([] : List (BitVec w)) = false := by simp [pickReads, hfp]
    refine ⟨by simp, fun o s rest h => ?_⟩
    have h' : OracleAt o s (ansList rest) := by simpa using h
    obtain ⟨h1, h2⟩ := (pick_oracleAt fp [] h').2 hr
    refine ⟨by rw [h1]; rfl, hT s, ?_, h2⟩
    rw [(pick_ticks fp ([] : List (BitVec w)) s).1]; simp [pickN, hr]
  · unfold nanReq
    cases hr : pickReads fp cs
    · -- at most one candidate
      have hlen : cs.length < 2 := by
        simp [pickReads, hfp] at hr; omega
      have hcs : cs = [y] := by
        match cs, hy, hlen with
        | [a], hy, _ => simp at hy; subst hy; rfl
        | a :: b :: t, _, hlen => simp at hlen; omega
      refine ⟨by simp, fun o s rest h => ?_⟩
      have h' : OracleAt o s (ansList rest) := by simpa using h
      obtain ⟨h1, h2⟩ := (pick_oracleAt fp cs h').2 hr
      refine ⟨by rw [h1, hcs]; rfl, hT s, ?_, h2⟩
      rw [(pick_ticks fp cs s).1]; simp [pickN, hr]
    · have hi := List.idxOf_lt_length_of_mem hy
      refine ⟨by simp [Req.Ok, hi], fun o s rest h => ?_⟩
      have h' : OracleAt o s (pickAns cs (cs.idxOf y) :: ansList rest) := by
        simpa [ansList, Req.ans] using h
      obtain ⟨h1, h2⟩ := (pick_oracleAt fp cs h').1 hr _ _ rfl
      refine ⟨?_, hT s, ?_, h2⟩
      · rw [h1, decCand_pickAns hi, List.getElem_idxOf]
      · rw [(pick_ticks fp cs s).1]; simp [pickN, hr]
end



open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Bridge.Float (toBits64 toBits32)
open Equiv.Ops.FOps (dtD dtF)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Ops (runMG ResultRel fbinCandsP fnegCandsP fpcastCandsP)
open Equiv.Sim.InstrFloat (fmfTr)
open Equiv.Sim.InstrF5Op (fbinReq fnegReq fpextReq fptruncReq)
open Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float)
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section
variable {H : Type} [LHeap H]

/-- The conclusion of the step for one run `m`, reads `rq` and result `w`. -/
def StepC (rq : List Req) (m : MG H Val) (w : Val) : Prop :=
  (∀ r ∈ rq, r.Ok) ∧ ∀ (o : FVM.Orc) (s : StG H) (rest : List Req), OracleAt o s (ansList (rq ++ rest)) →
    ∃ s', m.run o s = .ret [] (.ok w, s') ∧ TicksOnly s s' ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + rq.length ∧ OracleAt o s' (ansList rest)

theorem stepC_det {m : MG H Val} {w : Val} {rq : List Req} (hrq : rq = [])
    (hrun : ∀ o s, m.run o s = .ret [] (.ok w, s)) : StepC rq m w := by
  subst hrq
  exact ⟨by simp, fun o s rest h => ⟨s, hrun o s, .refl s, by simp, by simpa using h⟩⟩

theorem stepC_pick {n : Nat} (fp : FpCfg) (hfp : fp.reads = .several) {m : MG H Val}
    {cs : List (BitVec n)} {z : PVal n} {rq : List Req}
    (hrun : ∀ o s, m.run o s = .ret [] (.ok (.int n (decCand cs (pickIdx fp cs o s))), pickSt fp cs s))
    (hq : (cs = [] ∧ z = .poison ∧ rq = []) ∨ ∃ y, z = .val y ∧ y ∈ cs ∧ rq = nanReq fp cs y) :
    StepC rq m (.int n z) := by
  obtain ⟨hok, hst⟩ := pickStep (H := H) fp hfp cs z rq hq
  refine ⟨hok, fun o s rest h => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hst o s rest h
  exact ⟨_, by rw [hrun, h1], h2, h3, h4⟩

theorem fbin64 (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (op : AOp) (v1 v2 : dvalue)
    (x1 x2 : Val) (h1 : ValRel ι dtD v1 x1) (h2 : ValRel ι dtD v2 x2) :
    ∃ v w, eval_fop op.v dtD v1 v2 = raise_ret v ∧ ValRel ι dtD v w ∧
      StepC (H := H) (fbinReq fp op.l op.v [] dtD v1 v2) (LLVM2Lean.IR.fbinVal fp op.l (fmfTr []) .double x1 x2) w := by
  have hrun := fun x y => fun o s => Equiv.Ops.FOracle.fbinVal_run_pick (H := H) fp op.l (fmfTr []) .double rfl x y o s
  cases h1 with
  | double f =>
    cases h2 with
    | double g =>
      refine ⟨_, _, Equiv.Sim.InstrFloat.eval_fop64 op f g, .double _, ?_⟩
      have hreq : fbinReq fp op.l op.v [] dtD (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
          = nanReq fp (LLVM2Lean.IR.fbinCands fp.nan op.l (fmfTr []) .double (toBits64 f) (toBits64 g))
            (toBits64 (op.v64 f g)) := by
        simp only [fbinReq, Equiv.Sim.InstrFloat.eval_fop64]
      rw [hreq]
      exact stepC_pick fp hfp (hrun _ _) (.inr ⟨_, rfl,
        Equiv.Ops.FloatCands.fbin64_mem op fp.nan (fmfTr []) rfl rfl f g, rfl⟩)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .double) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h2 with
    | double g =>
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .double) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .double) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩


theorem fbin32 (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (op : AOp) (v1 v2 : dvalue)
    (x1 x2 : Val) (h1 : ValRel ι dtF v1 x1) (h2 : ValRel ι dtF v2 x2) :
    ∃ v w, eval_fop op.v dtF v1 v2 = raise_ret v ∧ ValRel ι dtF v w ∧
      StepC (H := H) (fbinReq fp op.l op.v [] dtF v1 v2) (LLVM2Lean.IR.fbinVal fp op.l (fmfTr []) .float x1 x2) w := by
  have hrun := fun x y => fun o s => Equiv.Ops.FOracle.fbinVal_run_pick (H := H) fp op.l (fmfTr []) .float rfl x y o s
  cases h1 with
  | float f =>
    cases h2 with
    | float g =>
      refine ⟨_, _, Equiv.Sim.InstrFloat.eval_fop32 op f g, .float _, ?_⟩
      have hreq : fbinReq fp op.l op.v [] dtF (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
          = nanReq fp (LLVM2Lean.IR.fbinCands fp.nan op.l (fmfTr []) .float (toBits32 f) (toBits32 g))
            (toBits32 (op.v32 f g)) := by
        simp only [fbinReq, Equiv.Sim.InstrFloat.eval_fop32]
      rw [hreq]
      exact stepC_pick fp hfp (hrun _ _) (.inr ⟨_, rfl,
        Equiv.Ops.FloatCands.fbin32_mem op fp.nan (fmfTr []) rfl rfl f g, rfl⟩)
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .float) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    cases h2 with
    | float g =>
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .float) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
      exact ⟨_, _, by cases op <;> rfl, .poison _ (.fp .float) rfl,
        stepC_pick fp hfp (hrun _ _) (.inl ⟨rfl, rfl, rfl⟩)⟩

theorem fneg64 (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (v1 : dvalue)
    (x1 : Val) (h1 : ValRel ι dtD v1 x1) :
    ∃ v w, eval_fneg dtD v1 = raise_ret v ∧ ValRel ι dtD v w ∧
      StepC (H := H) (fnegReq fp [] v1) (LLVM2Lean.IR.fnegVal fp (fmfTr []) .double x1) w := by
  have hrun := fun x => fun o s => Equiv.Ops.FOracle.fnegVal_run_pick (H := H) fp (fmfTr []) .double rfl x o s
  cases h1 with
  | double f =>
    exact ⟨_, _, rfl, .double _, stepC_pick fp hfp (hrun _) (.inr ⟨_, rfl,
        Equiv.Ops.FloatCands.fneg64_mem (fmfTr []) rfl rfl f, rfl⟩)⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    exact ⟨_, _, rfl, .poison _ (.fp .double) rfl, stepC_pick fp hfp (hrun _) (.inl ⟨rfl, rfl, rfl⟩)⟩

theorem fneg32 (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (v1 : dvalue)
    (x1 : Val) (h1 : ValRel ι dtF v1 x1) :
    ∃ v w, eval_fneg dtF v1 = raise_ret v ∧ ValRel ι dtF v w ∧
      StepC (H := H) (fnegReq fp [] v1) (LLVM2Lean.IR.fnegVal fp (fmfTr []) .float x1) w := by
  have hrun := fun x => fun o s => Equiv.Ops.FOracle.fnegVal_run_pick (H := H) fp (fmfTr []) .float rfl x o s
  cases h1 with
  | float f =>
    exact ⟨_, _, rfl, .float _, stepC_pick fp hfp (hrun _) (.inr ⟨_, rfl,
        Equiv.Ops.FloatCands.fneg32_mem (fmfTr []) rfl rfl f, rfl⟩)⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    exact ⟨_, _, rfl, .poison _ (.fp .float) rfl, stepC_pick fp hfp (hrun _) (.inl ⟨rfl, rfl, rfl⟩)⟩

theorem fpext_step (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (v1 : dvalue)
    (x1 : Val) (h1 : ValRel ι dtF v1 x1) :
    ∃ v w, Vellvm.Semantics.Operations.Conversion.convert_pure (.Fpext []) dtF v1 dtD = raise_ret v ∧
      ValRel ι dtD v w ∧
      StepC (H := H) (fpextReq fp [] v1)
        (LLVM2Lean.IR.fcastVal fp .fpext (fmfTr []) false (.fp .float) (.fp .double) x1) w := by
  have hrun := fun x => fun o s => Equiv.Ops.FOracle.fcastVal_fp_run_pick (H := H) fp .fpext (.inr rfl)
    (fmfTr []) false .float .double rfl rfl x o s
  cases h1 with
  | float g =>
    refine ⟨_, _, rfl, .double _, stepC_pick fp hfp (hrun _) (.inr ⟨_, rfl, ?_, rfl⟩)⟩
    show _ ∈ LLVM2Lean.IR.fpcastCands fp.nan (fmfTr []) .float .double (toBits32 g)
    cases hn : Binary.is_nan 24 128 g
    · exact Equiv.Ops.FConv.mem_fpcastCands_gen fp.nan (fmfTr []) rfl rfl .float .double _
        (by rw [Equiv.Ops.FConv.fpext_bits fp.nan g hn]; exact List.mem_singleton_self _)
    · exact Equiv.Ops.FloatCands.fpext_nan_mem fp.nan (fmfTr []) rfl rfl g hn
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    exact ⟨_, _, rfl, .poison _ (.fp .double) rfl, stepC_pick fp hfp (hrun _) (.inl ⟨rfl, rfl, rfl⟩)⟩

theorem fptrunc_step (ι : PtrMap) (fp : FpCfg) (hfp : fp.reads = .several) (v1 : dvalue)
    (x1 : Val) (h1 : ValRel ι dtD v1 x1) :
    ∃ v w, Vellvm.Semantics.Operations.Conversion.convert_pure (.Fptrunc []) dtD v1 dtF = raise_ret v ∧
      ValRel ι dtF v w ∧
      StepC (H := H) (fptruncReq fp [] v1)
        (LLVM2Lean.IR.fcastVal fp .fptrunc (fmfTr []) false (.fp .double) (.fp .float) x1) w := by
  have hrun := fun x => fun o s => Equiv.Ops.FOracle.fcastVal_fp_run_pick (H := H) fp .fptrunc (.inl rfl)
    (fmfTr []) false .double .float rfl rfl x o s
  cases h1 with
  | double g =>
    refine ⟨_, _, rfl, .float _, stepC_pick fp hfp (hrun _) (.inr ⟨_, rfl, ?_, rfl⟩)⟩
    show _ ∈ LLVM2Lean.IR.fpcastCands fp.nan (fmfTr []) .double .float (toBits64 g)
    cases hn : Binary.is_nan 53 1024 g
    · exact Equiv.Ops.FConv.mem_fpcastCands_gen fp.nan (fmfTr []) rfl rfl .double .float _
        (by rw [Equiv.Ops.FConv.fptrunc_bits fp.nan g hn]; exact List.mem_singleton_self _)
    · exact Equiv.Ops.FloatCands.fptrunc_nan_mem fp.nan (fmfTr []) rfl rfl g hn
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?, Option.map_some, Option.some.injEq] at ht; subst ht
    exact ⟨_, _, rfl, .poison _ (.fp .float) rfl, stepC_pick fp hfp (hrun _) (.inl ⟨rfl, rfl, rfl⟩)⟩


section Det
open Equiv.Sim.InstrFloat (BcPair)
open Equiv.Ops.FConv (dtFP fty vFptoi lFptoi vItofp lItofp)
variable [Who]

omit [LHeap H] [Who] in
theorem strict_ok {ι : PtrMap} {dt : dtyp} {r : EOU dvalue} {w : Val}
    (h : ResultRel.Strict ι dt r (.ok w)) : ∃ v, r = raise_ret v ∧ ValRel ι dt v w := by
  cases h with
  | val v _ hv => exact ⟨v, rfl, hv⟩

omit [Who] in
theorem runMG_of_run {α : Type} {m : MG H α} {o : FVM.Orc} {s s' : StG H} {a : α}
    (h : m.run o s = .ret [] (.ok a, s')) : runMG o m s = .ok a := by
  unfold runMG; rw [h]

omit [LHeap H] [Who] in
theorem fp_shape {ι : PtrMap} {dbl : Bool} {v : dvalue} {x : Val} (h : ValRel ι (dtFP dbl) v x) :
    ∃ p, x = .int (fty dbl).width p := by
  cases dbl <;> simp only [dtFP, fty, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> cases h <;>
    first | exact ⟨_, rfl⟩ | (rename_i ht; simp only [Equiv.Bridge.toTy?, Equiv.Bridge.fpTy?,
      Option.map_some, Option.some.injEq] at ht; subst ht; exact ⟨_, rfl⟩)

omit [Who] in
theorem fcmpVal_run' (p : LLVM2Lean.IR.FCmpPred) (fl : LLVM2Lean.IR.FFlags) (f : LLVM2Lean.IR.FTy)
    (hf : f.arith = true) (x y : PVal f.width) (o : FVM.Orc) (s : StG H) :
    (LLVM2Lean.IR.fcmpVal p fl f (.int f.width x) (.int f.width y) : MG H Val).run o s =
      .ret [] (.ok (.int 1 (Equiv.Ops.fcmpRes p fl f x y)), s) := by
  have hf' : (!f.arith) = false := by simp [hf]
  simp only [LLVM2Lean.IR.fcmpVal, hf', LLVM2Lean.IR.Val.asInt_int, Bool.false_eq_true, ite_false, pure_bind]
  cases x <;> cases y <;> rfl

theorem fcmp_step (ι : PtrMap) (c : Vellvm.Syntax.LLVMAst.fcmp) (dbl : Bool) (v1 v2 : dvalue) (x1 x2 : Val)
    (h1 : ValRel ι (dtFP dbl) v1 x1) (h2 : ValRel ι (dtFP dbl) v2 x2) :
    ∃ v w, eval_fcmp c (dtFP dbl) v1 v2 = raise_ret v ∧ ValRel ι (.DTYPE_Base (.DTYPE_I 1)) v w ∧
      StepC (H := H) [] (LLVM2Lean.IR.fcmpVal (Equiv.Ops.FOps.cmpPred c) (Equiv.Sim.InstrFloat.fcmpTr [])
        (fty dbl) x1 x2) w := by
  obtain ⟨p1, rfl⟩ := fp_shape h1
  obtain ⟨p2, rfl⟩ := fp_shape h2
  have har : (fty dbl).arith = true := by cases dbl <;> rfl
  have hM := fcmpVal_run' (H := LLVM2Lean.IR.Mem) (Equiv.Ops.FOps.cmpPred c) (Equiv.Sim.InstrFloat.fcmpTr [])
    (fty dbl) har p1 p2 FVM.Orc.zero { mem := default }
  have hs : ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I 1)) (eval_fcmp c (dtFP dbl) v1 v2)
      (runMG FVM.Orc.zero (LLVM2Lean.IR.fcmpVal (Equiv.Ops.FOps.cmpPred c) (Equiv.Sim.InstrFloat.fcmpTr [])
        (fty dbl) (.int (fty dbl).width p1) (.int (fty dbl).width p2) : MG LLVM2Lean.IR.Mem Val)
        { mem := default }) := by
    cases dbl
    · exact Equiv.Ops.FOps.fcmp_agree32 ι c _ rfl rfl v1 v2 _ _ h1 h2 _ _
    · exact Equiv.Ops.FOps.fcmp_agree64 ι c _ rfl rfl v1 v2 _ _ h1 h2 _ _
  rw [runMG_of_run hM] at hs
  obtain ⟨v, hv, hr⟩ := strict_ok hs
  exact ⟨v, _, hv, hr, stepC_det rfl (fun o s => fcmpVal_run' _ _ _ har p1 p2 o s)⟩

omit [Who] in
theorem fptoiVal_run' (fp : FpCfg) (signed : Bool) (fl : LLVM2Lean.IR.FFlags) (nneg : Bool)
    (src : LLVM2Lean.IR.FTy) (w : Nat) (hs : src.arith = true) (x : PVal src.width) (o : FVM.Orc) (s : StG H) :
    (LLVM2Lean.IR.fcastVal fp (lFptoi signed) fl nneg (.fp src) (.int w) (.int src.width x) : MG H Val).run o s
      = .ret [] (.ok (.int w (match x with
          | .val x => match LLVM2Lean.IR.FP.fptoi signed w src x with
            | some r => .val r
            | none => .poison
          | .poison => .poison)), s) := by
  have hf' : (!src.arith) = false := by simp [hs]
  cases signed <;>
  · simp only [lFptoi, ↓reduceIte, LLVM2Lean.IR.fcastVal, hf', LLVM2Lean.IR.Val.asInt_int,
      Bool.false_eq_true, ite_false, pure_bind]
    cases x <;> rfl

theorem fptoi_step (ι : PtrMap) (fp : FpCfg) (signed dbl : Bool) (sz : positive) (v1 : dvalue) (x1 : Val)
    (h1 : ValRel ι (dtFP dbl) v1 x1) :
    ∃ v w, Vellvm.Semantics.Operations.Conversion.convert_pure (vFptoi signed) (dtFP dbl) v1
        (.DTYPE_Base (.DTYPE_I sz)) = raise_ret v ∧ ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w ∧
      StepC (H := H) [] (LLVM2Lean.IR.fcastVal fp (lFptoi signed) {} false (.fp (fty dbl)) (.int sz.toNat) x1) w := by
  obtain ⟨p1, rfl⟩ := fp_shape h1
  have har : (fty dbl).arith = true := by cases dbl <;> rfl
  have hM := fptoiVal_run' (H := LLVM2Lean.IR.Mem) fp signed {} false (fty dbl) sz.toNat har p1 FVM.Orc.zero
    { mem := default }
  have hs := Equiv.Ops.FConv.fptoi_agree (H := LLVM2Lean.IR.Mem) ι fp {} signed dbl sz v1 _ h1 FVM.Orc.zero
    { mem := default }
  rw [runMG_of_run hM] at hs
  obtain ⟨v, hv, hr⟩ := strict_ok hs
  exact ⟨v, _, hv, hr, stepC_det rfl (fun o s => fptoiVal_run' _ _ _ _ _ _ har p1 o s)⟩

omit [Who] in
theorem itofpVal_run' (fp : FpCfg) (signed : Bool) (nneg : Bool) (dst : LLVM2Lean.IR.FTy) (w : Nat)
    (hd : dst.arith = true) (x : PVal w) (o : FVM.Orc) (s : StG H) :
    (LLVM2Lean.IR.fcastVal fp (lItofp signed) {} nneg (.int w) (.fp dst) (.int w x) : MG H Val).run o s
      = .ret [] (.ok (.int dst.width (match x with
          | .val x => LLVM2Lean.IR.itofpVal signed (nneg && !signed) {} dst x
          | .poison => .poison)), s) := by
  have hf' : (!dst.arith) = false := by simp [hd]
  cases signed <;>
  · simp only [lItofp, ↓reduceIte, LLVM2Lean.IR.fcastVal, hf', LLVM2Lean.IR.Val.asInt_int,
      Bool.false_eq_true, ite_false, pure_bind]
    cases x <;> rfl

theorem itofp_step (ι : PtrMap) (fp : FpCfg) (signed nneg dbl : Bool) (sz : positive) (v1 : dvalue) (x1 : Val)
    (h1 : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v1 x1) (hw : sz.toNat ≤ (if dbl then 64 else 32)) :
    ∃ v w, Vellvm.Semantics.Operations.Conversion.convert_pure (vItofp signed nneg) (.DTYPE_Base (.DTYPE_I sz)) v1
        (dtFP dbl) = raise_ret v ∧ ValRel ι (dtFP dbl) v w ∧
      StepC (H := H) [] (LLVM2Lean.IR.fcastVal fp (lItofp signed) {} nneg (.int sz.toNat) (.fp (fty dbl)) x1) w := by
  have hfit : Equiv.Sim.InstrFloat.ItofpFits signed nneg dbl v1 := by
    cases h1 with
    | int _ i => exact Equiv.Whole.GlueF5.itofpFits_of_width signed nneg dbl sz i hw
    | poison => trivial
  obtain ⟨p1, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape h1
  have har : (fty dbl).arith = true := by cases dbl <;> rfl
  have hM := itofpVal_run' (H := LLVM2Lean.IR.Mem) fp signed nneg (fty dbl) sz.toNat har p1 FVM.Orc.zero
    { mem := default }
  have hs := (Equiv.Sim.InstrFloat.itofp_both (H := LLVM2Lean.IR.Mem) ι fp {} signed nneg dbl sz v1 _ h1 hfit).1
    rfl FVM.Orc.zero { mem := default }
  rw [runMG_of_run hM] at hs
  obtain ⟨v, hv, hr⟩ := strict_ok hs
  exact ⟨v, _, hv, hr, stepC_det rfl (fun o s => itofpVal_run' _ _ _ _ _ har p1 o s)⟩

theorem bitcast_step (ι : PtrMap) (p : BcPair) (ρ : LLVM2Lean.IR.Env) (sl : LLVM2Lean.IR.I2PSlice)
    (v1 : dvalue) (x1 : Val) (h1 : ValRel ι p.dfrom v1 x1) :
    ∃ v w, Equiv.Sim.VInstrFloat.bitcastV p.dfrom v1 p.dto = raise_ret v ∧ ValRel ι p.dto v w ∧
      StepC (H := H) [] (do LLVM2Lean.IR.provRes ρ sl (← LLVM2Lean.IR.castVal .bitcast {} p.lfrom p.lto x1)) w := by
  have hrun : ∀ {H : Type} [LHeap H] (o : FVM.Orc) (s : StG H),
      (do LLVM2Lean.IR.provRes ρ sl (← LLVM2Lean.IR.castVal .bitcast {} p.lfrom p.lto x1) : MG H Val).run o s
        = .ret [] (.ok x1, s) := by
    intro H _ o s
    cases p <;> simp only [Equiv.Sim.InstrFloat.BcPair.lfrom, Equiv.Sim.InstrFloat.BcPair.lto,
      Equiv.Sim.InstrFloat.BcPair.dfrom] at h1 ⊢
    case i2f64 =>
      obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 64) h1
      erw [FVM.SemM.run_bind, Equiv.Sim.InstrFloat.castVal_bitcast_run 64 _ _ {} b o s (.inl ⟨rfl, rfl, rfl⟩)]
      simp only [FVM.T.ret_bind]
      erw [Equiv.Ops.FCast.provRes_int]; rfl
    case i2f32 =>
      obtain ⟨b, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape (sz := 32) h1
      erw [FVM.SemM.run_bind, Equiv.Sim.InstrFloat.castVal_bitcast_run 32 _ _ {} b o s
        (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))]
      simp only [FVM.T.ret_bind]
      erw [Equiv.Ops.FCast.provRes_int]; rfl
    case f2i64 =>
      obtain ⟨b, rfl⟩ := fp_shape (dbl := true) h1
      erw [FVM.SemM.run_bind, Equiv.Sim.InstrFloat.castVal_bitcast_run 64 _ _ {} b o s
        (.inr (.inl ⟨rfl, rfl, rfl⟩))]
      simp only [FVM.T.ret_bind]
      erw [Equiv.Ops.FCast.provRes_int]; rfl
    case f2i32 =>
      obtain ⟨b, rfl⟩ := fp_shape (dbl := false) h1
      erw [FVM.SemM.run_bind, Equiv.Sim.InstrFloat.castVal_bitcast_run 32 _ _ {} b o s
        (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))]
      simp only [FVM.T.ret_bind]
      erw [Equiv.Ops.FCast.provRes_int]; rfl
  have hs := Equiv.Sim.InstrFloat.bitcast_sim (H := LLVM2Lean.IR.Mem) ι p ρ sl v1 x1 h1 FVM.Orc.zero
    { mem := default }
  rw [runMG_of_run (hrun _ _)] at hs
  obtain ⟨v, hv, hr⟩ := strict_ok hs
  exact ⟨v, _, hv, hr, stepC_det rfl (fun o s => hrun o s)⟩

end Det

end

section Main
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.InstrF5Op (opValF5 reqF)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Sim.InstrFloat (FExpInstRel)
open Equiv.Ops.FConv (dtFP fty)
open LLVM2Lean.IR (Env Ctx Inst Module I2PSlice)
variable {H : Type} [LHeap H] [Who]

theorem finish {ι : PtrMap} {fp : FpCfg} {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {e : exp dtyp} {i : Inst} {ρ : Env} {sl : I2PSlice} {rq : List Req} {m : MG H Val} {v : dvalue} {w : Val}
    {dt : dtyp} (hreq : reqF fp l genv e = rq) (hexec : (Inst.exec ρ i [] fp sl : MG H Val) = m)
    (hval : opValF5 l genv e = some (raise_ret v)) (hty : TyRel dt i.resultTy) (hr : ValRel ι dt v w)
    (hst : StepC rq m w) :
    ∃ (v : dvalue) (w : Val) (dt : dtyp), opValF5 l genv e = some (raise_ret v) ∧
      TyRel dt i.resultTy ∧ ValRel ι dt v w ∧
      (∀ r ∈ reqF fp l genv e, r.Ok) ∧
      ∀ (o : FVM.Orc) (s : StG H) (rest : List Req), OracleAt o s (ansList (reqF fp l genv e ++ rest)) →
        ∃ s', (Inst.exec ρ i [] fp sl : MG H Val).run o s = .ret [] (.ok w, s') ∧ TicksOnly s s' ∧
          FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (reqF fp l genv e).length ∧
          OracleAt o s' (ansList rest) := by
  subst hreq hexec
  exact ⟨v, w, dt, hval, hty, hr, hst.1, hst.2⟩

end Main

end StepAux

/-! ## The step -/

section Step
open Equiv.Ops.FConv (dtFP fty)
open Equiv.Ops.FOps (dtD dtF)
variable {H : Type} [LHeap H] [Who]

/-- **F5's float operation step, at the run's oracle** (module docstring). Vellvm's result is a
value `v`, related to LLVM2Lean's `w`, both fixed before the oracle; the reads `reqF` are well
formed; and from any oracle and state whose next internal answers are `reqF`'s followed by `rest`,
the instruction returns `w`, quietly (no event, only the counters change), consumes exactly
`reqF`'s answers and leaves `rest`. -/
theorem instrF5_step {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {e : exp dtyp} {i : Inst} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {fr : Bool} {gl : List global_id}
    (fp : FpCfg) (hfp : fp.reads = .several) (sl : I2PSlice)
    (hE : EnvRel ι sc Γ l ρ) (hI : FExpInstRel m sc e i) (hO : Equiv.Corr.opOkD5 fr gl e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    ∃ (v : dvalue) (w : Val) (dt : dtyp), opValF5 l genv e = some (raise_ret v) ∧
      TyRel dt i.resultTy ∧ ValRel ι dt v w ∧
      (∀ r ∈ reqF fp l genv e, r.Ok) ∧
      ∀ (o : Orc) (s : StG H) (rest : List Req), OracleAt o s (ansList (reqF fp l genv e ++ rest)) →
        ∃ s', (Inst.exec ρ i [] fp sl : MG H Val).run o s = .ret [] (.ok w, s') ∧ TicksOnly s s' ∧
          FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (reqF fp l genv e).length ∧
          OracleAt o s' (ansList rest) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have opd := fun {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
      (h : Equiv.Corr.OpdRel m sc dt e a) (ha : Equiv.Corr.atomD5 gl e = true)
      (ht5 : Equiv.Corr.tyD5 dt = true) (hpf : Equiv.Corr.ptrFreeD dt = true) (ht : TyRel dt t)
      (hc : LLVM2Lean.IR.Opd.check m Γ a t = .ok ()) =>
    Equiv.Sim.OpdF5.opd_sim5_pf (H := H) (genv := genv) (gl := gl) hE h
      (by simp [Equiv.Corr.tatomD5, ht5, ha]) hpf ht hc
  have ht5 : ∀ dbl, Equiv.Corr.tyD5 (dtFP dbl) = true := fun dbl => by cases dbl <;> rfl
  have hpf : ∀ dbl, Equiv.Corr.ptrFreeD (dtFP dbl) = true := fun dbl => by cases dbl <;> rfl
  cases hI with
  | @fbin op fm dbl e1 e2 a b cs _ hcs h1 h2 =>
    have hO' : fm = [] ∧ Equiv.Corr.atomD5 gl e1 = true ∧ Equiv.Corr.atomD5 gl e2 = true := by
      cases op <;> cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD,
        Equiv.Ops.FloatRound.AOp.v, dtFP, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1, ha2⟩ := hO'
    obtain rfl := hcs (by simp)
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd h2 ha2 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (b, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    have hexec : (Inst.exec ρ (.fbin op.l (fmfTr []) (fty dbl) a b []) [] fp sl : MG H Val) =
        LLVM2Lean.IR.fbinVal fp op.l (fmfTr []) (fty dbl) x1 x2 := by
      simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind, Equiv.Sim.InstrFloat.fbinCVal_nil]
    have htr : Equiv.Corr.fbinopTr op.v = some op.l := by cases op <;> rfl
    cases dbl
    · obtain ⟨v, w, hv, hr, hst⟩ := fbin32 (H := H) ι fp hfp op v1 v2 x1 x2 hr1 hr2
      exact finish (by simp only [reqF, htr, hv1, hv2]; rfl) hexec
        (by simp only [dtFP, if_true, if_false, Bool.false_eq_true] at hv1 hv2 ⊢; simp [opValF5, hv1, hv2, hv]) (Equiv.Sim.InstrFloat.tyFP false) hr hst
    · obtain ⟨v, w, hv, hr, hst⟩ := fbin64 (H := H) ι fp hfp op v1 v2 x1 x2 hr1 hr2
      exact finish (by simp only [reqF, htr, hv1, hv2]; rfl) hexec
        (by simp only [dtFP, if_true, if_false, Bool.false_eq_true] at hv1 hv2 ⊢; simp [opValF5, hv1, hv2, hv]) (Equiv.Sim.InstrFloat.tyFP true) hr hst
  | @fneg fm dbl e0 a _ h1 =>
    have hO' : fm = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtFP, dtD, dtF,
        and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    have hexec : (Inst.exec ρ (.fneg (fmfTr []) (fty dbl) a) [] fp sl : MG H Val) =
        LLVM2Lean.IR.fnegVal fp (fmfTr []) (fty dbl) x1 := by
      simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind]
    cases dbl
    · obtain ⟨v, w, hv, hr, hst⟩ := fneg32 (H := H) ι fp hfp v1 x1 hr1
      exact finish (by simp only [reqF, hv1]) hexec
        (by simp only [dtFP, if_true, if_false, Bool.false_eq_true] at hv1 ⊢; simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.tyFP false) hr hst
    · obtain ⟨v, w, hv, hr, hst⟩ := fneg64 (H := H) ι fp hfp v1 x1 hr1
      exact finish (by simp only [reqF, hv1]) hexec
        (by simp only [dtFP, if_true, if_false, Bool.false_eq_true] at hv1 ⊢; simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.tyFP true) hr hst
  | @fcmp c fm dbl e1 e2 a b _ h1 h2 =>
    have hO' : fm = [] ∧ Equiv.Corr.atomD5 gl e1 = true ∧ Equiv.Corr.atomD5 gl e2 = true := by
      cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtFP, dtD, dtF,
        and_assoc] using hO
    obtain ⟨rfl, ha1, ha2⟩ := hO'
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd h2 ha2 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (b, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := fcmp_step (H := H) ι c dbl v1 v2 x1 x2 hr1 hr2
    exact finish rfl (by simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind])
      (by simp [opValF5, hv1, hv2, hv]) (TyRel.int 1) hr hst
  | @fpext fs e0 a _ h1 =>
    have hO' : fs = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 false) (hpf false) (Equiv.Sim.InstrFloat.tyFP false)
      (hops (a, .fp .float) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := fpext_step (H := H) ι fp hfp v1 x1 hr1
    exact finish (by simp only [reqF, hv1]) (by simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind])
      (by simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.tyFP true) hr hst
  | @fptrunc fs e0 a _ _ h1 =>
    have hO' : fs = [] ∧ Equiv.Corr.atomD5 gl e0 = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD, dtD, dtF, and_assoc] using hO
    obtain ⟨rfl, ha1⟩ := hO'
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 true) (hpf true) (Equiv.Sim.InstrFloat.tyFP true)
      (hops (a, .fp .double) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := fptrunc_step (H := H) ι fp hfp v1 x1 hr1
    exact finish (by simp only [reqF, hv1]) (by simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind])
      (by simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.tyFP false) hr hst
  | @fptoi signed dbl sz e0 a h1 =>
    have ha1 : Equiv.Corr.atomD5 gl e0 = true := by
      cases signed <;> cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpTyD,
        Equiv.Ops.FConv.vFptoi, dtFP, dtD, dtF, Equiv.Ops.FConv.dtI, Equiv.Corr.intTyD] using hO
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 (ht5 dbl) (hpf dbl) (Equiv.Sim.InstrFloat.tyFP dbl)
      (hops (a, .fp (fty dbl)) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := fptoi_step (H := H) ι fp signed dbl sz v1 x1 hr1
    exact finish (by cases signed <;> rfl) (by simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind])
      (by simp [opValF5, hv1, hv]) (TyRel.int sz) hr hst
  | @itofp signed nneg dbl sz e0 a hsn h1 =>
    have hO' : Equiv.Corr.atomD5 gl e0 = true ∧ sz.toNat ≤ (if dbl then 64 else 32) := by
      cases signed <;> cases dbl <;> simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD,
        Equiv.Ops.FConv.vItofp, dtFP, dtD, dtF, Equiv.Ops.FConv.dtI] using hO
    obtain ⟨ha1, hw⟩ := hO'
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 rfl rfl (TyRel.int sz)
      (hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := itofp_step (H := H) ι fp signed nneg dbl sz v1 x1 hr1 hw
    exact finish (by cases signed <;> rfl) (by simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind])
      (by simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.tyFP dbl) hr hst
  | @bitcast p e0 a h1 =>
    have ha1 : Equiv.Corr.atomD5 gl e0 = true := by
      cases p <;> (simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.fpBitcast,
        Equiv.Sim.InstrFloat.BcPair.dfrom, Equiv.Sim.InstrFloat.BcPair.dto, dtD, dtF,
        Equiv.Ops.FConv.dtI] at hO; first | exact hO.2 | exact hO)
    have ht5' : Equiv.Corr.tyD5 p.dfrom = true := by cases p <;> rfl
    have hpf' : Equiv.Corr.ptrFreeD p.dfrom = true := by cases p <;> rfl
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd h1 ha1 ht5' hpf' (Equiv.Sim.InstrFloat.BcPair.tyFrom p)
      (hops (a, p.lfrom) (by simp [LLVM2Lean.IR.Inst.opdTys]))
    obtain ⟨v, w, hv, hr, hst⟩ := bitcast_step (H := H) ι p ρ sl v1 x1 hr1
    exact finish rfl (by simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind])
      (by simp [opValF5, hv1, hv]) (Equiv.Sim.InstrFloat.BcPair.tyTo p) hr hst

end Step

/-! ## Rule 6: instances and mutations -/

namespace Examples

open Equiv.Sim.InstrFloatEx (x0 x1 l2 eL dD vD env2 eAdd iAdd ρN)
open Equiv.Ops.FOps (dtD)

/-- The global environment of the examples: no global. -/
def gE : Vellvm.Semantics.Handlers.Global.global_env := Maps.empty

/-- `snan.ll`'s locals: `sNaN(1)` and `3.14`. -/
def lN : local_env := l2 (dD 0x7FF0000000000001#64) (dD 0x40091EB851EB851F#64)

/-- LLVM2Lean's six candidates for `fadd double sNaN(1), 3.14` (`InstrFloatEx.cands_snan`). -/
def csN : List (BitVec 64) :=
  [0x7FF8000000000000#64, 0xFFF8000000000000#64, 0x7FF8000000000001#64, 0xFFF8000000000001#64,
   0x7FF0000000000001#64, 0xFFF0000000000001#64]

/-- **Instance (one read)**: `fadd double sNaN(1), 3.14` reads once and wants index 4, Vellvm's
unquieted operand `0x7FF0000000000001`. -/
theorem reqF_snan : reqF {} lN gE eAdd = [.nan csN 4] := by
  have h : reqF {} lN gE eAdd = nanReq {} (LLVM2Lean.IR.fbinCands .preferred .fadd {} .double
      (toBits64 (ofBits64 0x7FF0000000000001#64)) (toBits64 (ofBits64 0x40091EB851EB851F#64)))
      (toBits64 (ofBits64 0x7FF0000000000001#64)) := rfl
  rw [h, Equiv.Bridge.Float.toBits64_ofBits64, Equiv.Bridge.Float.toBits64_ofBits64,
    Equiv.Sim.InstrFloatEx.cands_snan]
  rfl

theorem reqF_snan_ok : ∀ r ∈ reqF {} lN gE eAdd, r.Ok := by
  rw [reqF_snan]; intro r hr; simp only [List.mem_singleton] at hr; subst hr
  simp [Req.Ok, csN]

/-- The answer list is `[4]` (`pickAns csN 4 = 4`). -/
theorem ansList_snan : ansList (reqF {} lN gE eAdd) = [4] := by
  rw [reqF_snan]; rfl

theorem opOk_eAdd : Equiv.Corr.opOkD5 false [] eAdd = true := by decide +kernel

/-- **Instance (the step)**: every premise of `instrF5_step` holds on `snan.ll`'s `fadd`, and at the
oracle of its read (`oracleOf`), from a state at internal counter 0, LLVM2Lean returns Vellvm's NaN
`0x7FF0000000000001`. -/
theorem fadd_snan_step {H : Type} [LHeap H] [Who] (sl : I2PSlice) (s : StG H)
    (h0 : FVM.HasTicks.tick s .int = 0) :
    ∃ s', (Inst.exec ρN iAdd [] {} sl : MG H Val).run (oracleOf (reqF {} lN gE eAdd)) s
      = .ret [] (.ok (.int 64 (.val 0x7FF0000000000001#64)), s') := by
  obtain ⟨v, w, dt, hv, -, hr, -, hrun⟩ := instrF5_step (H := H) (ι := PtrMap.empty) (m := {}) (l := lN) (ρ := ρN)
    (e := eAdd) (i := iAdd) (genv := gE) (fr := false) (gl := []) {} rfl sl
    (env2 (TyRel.fp _ _ rfl) (ValRel.double (ofBits64 0x7FF0000000000001#64))
      (ValRel.double (ofBits64 0x40091EB851EB851F#64)))
    (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [Equiv.Sim.InstrFloat.FmfOk])
      (fun _ => rfl) (Equiv.Corr.OpdRel.loc rfl) (Equiv.Corr.OpdRel.loc rfl)) opOk_eAdd rfl
  have hop : opValF5 lN gE eAdd = some (.raise_ret (dD 0x7FF0000000000001#64)) := rfl
  have hvv : v = dD 0x7FF0000000000001#64 := by
    have := hv.symm.trans hop
    simp only [Option.some.injEq] at this
    cases this; rfl
  subst hvv
  obtain ⟨s', hs', -⟩ := hrun (oracleOf (reqF {} lN gE eAdd)) s []
    (by simpa using Equiv.Ops.FOracle.oracleAt_oracleOf (reqF {} lN gE eAdd) s h0)
  cases hr
  exact ⟨s', by rw [hs', Equiv.Bridge.Float.toBits64_ofBits64]⟩

/-- **Mutation (the oracle)**: `Orc.zero` does not answer the read, so `instrF5_step` claims
nothing there; and indeed LLVM2Lean's result there is the preferred NaN, not Vellvm's
(`InstrFloatEx.fadd_snan_zero`). -/
theorem not_oracleAt_zero {H : Type} [LHeap H] (s : StG H) :
    ¬ OracleAt Orc.zero s (ansList (reqF {} lN gE eAdd ++ [])) := by
  intro h
  have := h 0 (by rw [List.append_nil, ansList_snan]; decide)
  simp only [List.append_nil, ansList_snan] at this
  exact absurd this (by simp [Orc.zero])

/-- **Instance (no read)**: `fadd double 1.0, 2.0` (E1) reads nothing. -/
theorem reqF_e1 :
    reqF {} (l2 (dD 0x3FF0000000000000#64) (dD 0x4000000000000000#64)) gE eAdd = [] := by
  have h : reqF {} (l2 (dD 0x3FF0000000000000#64) (dD 0x4000000000000000#64)) gE eAdd =
      nanReq {} (LLVM2Lean.IR.fbinCands .preferred .fadd {} .double
      (toBits64 (ofBits64 0x3FF0000000000000#64)) (toBits64 (ofBits64 0x4000000000000000#64)))
      (toBits64 (ofBits64 0x4008000000000000#64)) := rfl
  rw [h, Equiv.Bridge.Float.toBits64_ofBits64, Equiv.Bridge.Float.toBits64_ofBits64]
  have hc : LLVM2Lean.IR.fbinCands .preferred .fadd {} .double 0x3FF0000000000000#64
      0x4000000000000000#64 = [0x4008000000000000#64] := by
    apply eq_of_beq; decide
  rw [hc]; rfl

/-- `fadd nnan`: excluded by `opOkD5` (`fm.isEmpty`). -/
def eAddN : exp dtyp := .OP_FBinop .FAdd [.Nnan] dtD (eL x0) (eL x1)
def iAddN : Inst := .fbin .fadd { nnan := true } .double (.loc 0) (.loc 1) []

theorem not_opOkD5_nnan : Equiv.Corr.opOkD5 false [] eAddN = false := by decide +kernel

/-- **Mutation (`opOkD5`'s flag exclusion)**: under `nnan`, LLVM2Lean's candidate list for
`snan.ll`'s operands is empty and its result is poison at every oracle, while Vellvm's
(`opValF5`) is the NaN value `0x7FF0000000000001`: no `ValRel` relates them, so the step's
conclusion fails without `opOkD5`. -/
theorem fadd_nnan_poison {H : Type} [LHeap H] [Who] (sl : I2PSlice) (o : Orc) (s : StG H) :
    runMG o (Inst.exec ρN iAddN [] {} sl : MG H Val) s = .ok (.int 64 .poison) ∧
      opValF5 lN gE eAddN = some (.raise_ret (dD 0x7FF0000000000001#64)) := by
  refine ⟨?_, rfl⟩
  simp only [iAddN, LLVM2Lean.IR.Inst.exec, Equiv.Sim.InstrFloat.fbinCVal_nil]
  rw [LLVM2Lean.IR.Opd.eval_loc (show ρN[0]? = some (.int 64 (.val 0x7FF0000000000001#64)) by decide),
    LLVM2Lean.IR.Opd.eval_loc (show ρN[1]? = some (.int 64 (.val 0x40091EB851EB851F#64)) by decide)]
  simp only [pure_bind]
  erw [Equiv.Ops.fbinVal_run (H := H) {} .fadd { nnan := true } .double rfl, Equiv.Ops.runMG_map_pick]
  simp only [Equiv.Ops.fbinCandsP]
  have hc : LLVM2Lean.IR.fbinCands .preferred .fadd { nnan := true } .double 0x7FF0000000000001#64
      0x40091EB851EB851F#64 = [] := by
    apply eq_of_beq; decide
  erw [hc]
  rfl

/-- `frem` is outside F5: Vellvm's `double_op` errors on it. -/
theorem not_opOkD5_frem :
    Equiv.Corr.opOkD5 false [] (.OP_FBinop .FRem [] dtD (eL x0) (eL x1)) = false := by
  decide +kernel

end Examples

end Equiv.Sim.InstrF5Op

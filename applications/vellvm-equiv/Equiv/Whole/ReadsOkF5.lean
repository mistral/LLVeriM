import Equiv.Whole.RqF5
import Equiv.Whole.RelF5Det
import Equiv.Whole.CallPremState
import Equiv.Whole.InF5Facts
import Equiv.Whole.ExamplesRunF5F6

/-!
# every request of F5's run is well formed

`GlueF5Step.oracleF5_spec`'s last clause gives `LibOk` for the witness oracle from
`ReadsOk (S5 q F) Rq x0`: every request that a run of F5's machine makes is well formed
(`Req.Ok`: a NaN request's index is one of LLVM2Lean's candidates). This file proves it for the
request map `RqF5.RqF5` of `equiv_F5`'s lock, from a `Reach4` position of an `InF5D` program:

* `reqF_ok`: an F5 operation (`Corr.opOkD5`) makes well-formed requests (`InstrF5Op.reqF` at
  LLVM2Lean's run configuration `{}`). The core is that Vellvm's result `z` is one of LLVM2Lean's
  candidates `cs` (`FloatCands.fbin64_mem`/`fbin32_mem`/`fneg64_mem`/`fneg32_mem`/`fpext_nan_mem`/
  `fptrunc_nan_mem`, and `FConv.mem_fpcastCands_gen` for a non-NaN conversion), so
  `cs.idxOf z < cs.length` (`nanReq_ok`). `opOkD5` forces the fast-math flags to be empty, so
  `fmfTr []` has `nnan = ninf = false`, the premise of every membership lemma, and it excludes `frem`.
* `reqI5_ok`: an F5 instruction (`Corr.instrOkD5`) makes well-formed requests (`alloca`'s `.free`,
  an operation's `reqF`); `libReq_ok`: a library call's requests (`.free` only) are well formed.
* `rqF5_ok_of_reach`: at a `Reach4` position, the head instruction is an instruction of the program
  (`CallPremState.Reach4.head_mem`), so it is in F5 (`InF5Facts.instrOkD5_of_f5frD`).
* `readsOk_F5`: by induction on `ReadsTo`; every position of an `S5` run from a `Reach4` position is
  a `Reach4` position (`S5.vstep4`, `Reach4.steps`).

`InF5 p` is not needed: `InF5D (lower p)` is the only fragment fact used.

Rule 6 (`Examples`): the instance is `stage0/fidelity/fnan.ll`'s `%x = fadd double %n, 1.0` at
Vellvm's `%n = fdiv double 0.0, 0.0` (`0x7FF8000000000000`), which requests index `0` of two NaN
candidates. Mutations: the same `fadd` with `nnan`, which `opOkD5` rejects and where Vellvm's NaN is
not a candidate (the list is empty); and a hand-made request at index `cs.length`, which is not
well formed, so a machine that makes it is not `ReadsOk`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Ops.FOracle (Req)
open Equiv.Bridge.Float (toBits64 toBits32)
open Equiv.Ops.FloatRound (AOp)
open Equiv.Sim.InstrF5Op (reqF nanReq fbinReq fnegReq fpextReq fptruncReq)
open Equiv.Sim.InstrFloat (fmfTr)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF4 (Reach4 VSteps4)
open Equiv.Whole.RelF5 (S5 ReadsTo ReadsOk)
open Equiv.Whole.RqF5 (RqF5)
open Vellvm.Semantics.Operations.Conversion (float_to_double double_to_float)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.ReadsOkF5

/-! ## One operation -/

/-- A NaN request at a candidate is well formed. -/
theorem nanReq_ok (fp : LLVM2Lean.IR.FpCfg) {w : Nat} {cs : List (BitVec w)} {z : BitVec w}
    (hz : z ∈ cs) : ∀ r ∈ nanReq fp cs z, r.Ok := by
  unfold nanReq
  split
  · intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    exact List.idxOf_lt_length_of_mem hz
  · simp

/-- Vellvm's `fadd`…`fdiv` on two `double`s, at either F5 float type (`eval_fop` reads the type
only for vectors). -/
theorem eval_fop_d (op : AOp) {dt : dtyp} (hdt : Equiv.Corr.fpTyD dt = true) (f g : Bits.binary64) :
    eval_fop op.v dt (.DVALUE_Base (.DVALUE_Double f)) (.DVALUE_Base (.DVALUE_Double g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Double (op.v64 f g))) := by
  match dt, hdt with
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ => cases op <;> rfl
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ => cases op <;> rfl

/-- The same on two `float`s. -/
theorem eval_fop_f (op : AOp) {dt : dtyp} (hdt : Equiv.Corr.fpTyD dt = true) (f g : Bits.binary32) :
    eval_fop op.v dt (.DVALUE_Base (.DVALUE_Float f)) (.DVALUE_Base (.DVALUE_Float g))
      = .raise_ret (.DVALUE_Base (.DVALUE_Float (op.v32 f g))) := by
  match dt, hdt with
  | .DTYPE_Base (.DTYPE_FP .FP_float), _ => cases op <;> rfl
  | .DTYPE_Base (.DTYPE_FP .FP_double), _ => cases op <;> rfl

theorem fbinReq_ok (op : AOp) {dt : dtyp} (hdt : Equiv.Corr.fpTyD dt = true) (v1 v2 : dvalue) :
    ∀ r ∈ fbinReq {} op.l op.v [] dt v1 v2, r.Ok := by
  unfold fbinReq
  split
  · rw [eval_fop_d op hdt]
    exact nanReq_ok _ (Equiv.Ops.FloatCands.fbin64_mem op _ (fmfTr []) rfl rfl _ _)
  · rw [eval_fop_f op hdt]
    exact nanReq_ok _ (Equiv.Ops.FloatCands.fbin32_mem op _ (fmfTr []) rfl rfl _ _)
  · simp

theorem fnegReq_ok (v : dvalue) : ∀ r ∈ fnegReq {} [] v, r.Ok := by
  unfold fnegReq
  split
  · exact nanReq_ok _ (Equiv.Ops.FloatCands.fneg64_mem (fmfTr []) rfl rfl _)
  · exact nanReq_ok _ (Equiv.Ops.FloatCands.fneg32_mem (fmfTr []) rfl rfl _)
  · simp

theorem fpextReq_ok (v : dvalue) : ∀ r ∈ fpextReq {} [] v, r.Ok := by
  unfold fpextReq
  split
  · rename_i g
    refine nanReq_ok _ ?_
    cases hn : Binary.is_nan 24 128 g
    · exact Equiv.Ops.FConv.mem_fpcastCands_gen _ (fmfTr []) rfl rfl .float .double _
        (by rw [Equiv.Ops.FConv.fpext_bits _ g hn]; exact List.mem_singleton_self _)
    · exact Equiv.Ops.FloatCands.fpext_nan_mem _ (fmfTr []) rfl rfl g hn
  · simp

theorem fptruncReq_ok (v : dvalue) : ∀ r ∈ fptruncReq {} [] v, r.Ok := by
  unfold fptruncReq
  split
  · rename_i g
    refine nanReq_ok _ ?_
    cases hn : Binary.is_nan 53 1024 g
    · exact Equiv.Ops.FConv.mem_fpcastCands_gen _ (fmfTr []) rfl rfl .double .float _
        (by rw [Equiv.Ops.FConv.fptrunc_bits _ g hn]; exact List.mem_singleton_self _)
    · exact Equiv.Ops.FloatCands.fptrunc_nan_mem _ (fmfTr []) rfl rfl g hn
  · simp

/-- **An F5 operation makes well-formed requests** (module docstring). -/
theorem reqF_ok {fr : Bool} {gl : List global_id} {e : exp dtyp}
    (h : Equiv.Corr.opOkD5 fr gl e = true) (l : Vellvm.Semantics.Handlers.Local.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    ∀ r ∈ reqF ({} : LLVM2Lean.IR.FpCfg) l genv e, r.Ok := by
  unfold reqF
  split
  · rename_i fop fm dt a b
    have h' : fop ≠ .FRem ∧ fm = [] ∧ Equiv.Corr.fpTyD dt = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.false_or, Bool.and_eq_true,
        bne_iff_ne, ne_eq, List.isEmpty_iff] at h
      exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩
    obtain ⟨hfr, rfl, hdt⟩ := h'
    obtain ⟨op, rfl⟩ : ∃ op : AOp, fop = op.v := by
      cases fop with
      | FAdd => exact ⟨.add, rfl⟩
      | FSub => exact ⟨.sub, rfl⟩
      | FMul => exact ⟨.mul, rfl⟩
      | FDiv => exact ⟨.div, rfl⟩
      | FRem => exact absurd rfl hfr
    have htr : Equiv.Corr.fbinopTr op.v = some op.l := by cases op <;> rfl
    rw [htr]
    generalize Equiv.Sim.OpdF5.atomVal5 l genv (some dt) a = o1
    generalize Equiv.Sim.OpdF5.atomVal5 l genv (some dt) b = o2
    cases o1 <;> cases o2
    · simp
    · simp
    · simp
    · exact fbinReq_ok op hdt _ _
  · rename_i fm dt a
    have hfm : fm = [] := by
      simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at h; exact h.1.1
    subst hfm
    split
    · exact fnegReq_ok _
    · simp
  · rename_i fm dt a t'
    have hfm : fm = [] := by
      simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at h; exact h.1.1.1
    subst hfm
    split
    · exact fpextReq_ok _
    · simp
  · rename_i fm dt a t'
    have hfm : fm = [] := by
      simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at h; exact h.1.1.1
    subst hfm
    split
    · exact fptruncReq_ok _
    · simp
  · simp

/-! ## One instruction -/

/-- **An F5 instruction makes well-formed requests**: `alloca`'s placement (`.free`), an
operation's `reqF` (`reqF_ok`), nothing else. -/
theorem reqI5_ok {fr : Bool} {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {i : instr_id × instr dtyp} (h : Equiv.Corr.instrOkD5 fr names libs gl ha i = true)
    (l : Vellvm.Semantics.Handlers.Local.local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    ∀ r ∈ Equiv.Sim.InstrF5.reqI5 ({} : LLVM2Lean.IR.FpCfg) l genv i, r.Ok := by
  unfold Equiv.Sim.InstrF5.reqI5
  split
  · intro r hr; simp only [List.mem_singleton] at hr; subst hr; trivial
  · rename_i id e
    cases id with
    | IId _ => exact reqF_ok (by simpa [Equiv.Corr.instrOkD5] using h) l genv
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at h
  · simp

/-- **A library call's requests are well formed** (`malloc`'s two placements, else none). -/
theorem libReq_ok (n : string) : ∀ r ∈ Equiv.Whole.WalkLibF5.libReq n, r.Ok := by
  unfold Equiv.Whole.WalkLibF5.libReq
  split <;> simp [Req.Ok]

/-! ## F5's run -/

/-- **The requests of one step from a `Reach4` position are well formed.** -/
theorem rqF5_ok_of_reach {p : Equiv.Fragment.Prog} (hq : Equiv.Corr.InF5D (Equiv.Corr.lower p))
    {F : FTab} {x : VPos} (hx : Reach4 p F x) : ∀ r ∈ RqF5 x, r.Ok := by
  unfold RqF5
  split
  · simp
  · rename_i i c hc
    split
    · exact libReq_ok _
    · split
      · simp
      · obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hc
        obtain ⟨i, md⟩ := i
        exact reqI5_ok (Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hq hd hb hi).1 _ _

/-- **Every request of F5's run from a `Reach4` position is well formed** (`oracleF5_spec`'s
`ReadsOk` premise, at `RqF5`). -/
theorem readsOk_F5 {p : Equiv.Fragment.Prog} (hq : Equiv.Corr.InF5D (Equiv.Corr.lower p))
    {F : FTab} {x0 : VPos} (hx : Reach4 p F x0) :
    ReadsOk (S5 (Equiv.Corr.lower p) F) RqF5 x0 := by
  intro rs z h
  induction h with
  | refl x => simp
  | step hs _ ih =>
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact rqF5_ok_of_reach hq hx r hr
    · exact ih (hx.steps (Equiv.Whole.GlueF4.VSteps4.single (Equiv.Whole.RelF5.S5.vstep4 hs))) r hr

/-! ## Rule 6 -/

namespace Examples

open Equiv.Whole.ExamplesRunF5F6 (s0_fidelity_fnanV)
open Equiv.Sim.InstrFloatEx (dD)
open Equiv.Ops.FOps (dtD)

/-- `fnan.ll`'s `%x = fadd double %n, 1.0`, the second instruction of `@main`'s entry block. -/
def iX : instr_id × instr dtyp :=
  (s0_fidelity_fnanV.m_definitions.head!.df_instrs.blks.head!.blk_code[1]!).1

/-- Its locals: `%n` is Vellvm's `fdiv double 0.0, 0.0`, the quiet NaN `0x7FF8000000000000`. -/
def lX : Vellvm.Semantics.Handlers.Local.local_env := Maps.add (.Name (string.ofString "n")) (dD 0x7FF8000000000000#64) Maps.empty

def gX : Vellvm.Semantics.Handlers.Global.global_env := Maps.empty

/-- LLVM2Lean's candidates for `fadd double qNaN, 1.0`: the quiet NaN with either sign. -/
def csX : List (BitVec 64) := [0x7FF8000000000000#64, 0xFFF8000000000000#64]

/-- `iX` is in F5 (as every instruction of `fnan.ll`). -/
theorem instrOk_iX : Equiv.Corr.instrOkD5 false [] [] [] false iX = true := by decide +kernel

/-- A request as a decidable value: a NaN request at width 64 as its candidates and index. -/
def nan64? : Req → Option (List (BitVec 64) × Nat)
  | @Req.nan w cs i => if h : w = 64 then some (h ▸ cs, i) else none
  | .free => none

/-- **Instance**: the corpus `fadd` makes one NaN request, at index `0` (Vellvm's positive quiet
NaN) of two candidates, and it is well formed (`reqI5_ok`). -/
theorem reqI5_iX : (Equiv.Sim.InstrF5.reqI5 {} lX gX iX).map nan64? = [some (csX, 0)] := by
  decide +kernel

theorem reqI5_iX_ok : ∀ r ∈ Equiv.Sim.InstrF5.reqI5 {} lX gX iX, r.Ok :=
  reqI5_ok instrOk_iX lX gX

/-- `fadd nnan` on the same operands. -/
def eN : exp dtyp :=
  .OP_FBinop .FAdd [.Nnan] dtD (.EXP_Ident (.ID_Local (.Name (string.ofString "n"))))
    (.EXP_Float (.FS_decimal (Decimal.decimal.Decimal (Decimal.Pos Decimal.Nil.D1) Decimal.Nil.D0)))

/-- **Mutation (`nnan`)**: `opOkD5` rejects the flag, and the membership core of `reqF_ok` fails:
Vellvm's result `0x7FF8000000000000` is not among LLVM2Lean's candidates under `nnan` (none). -/
theorem nnan_mutation : Equiv.Corr.opOkD5 false [] eN = false ∧
    (0x7FF8000000000000#64 : BitVec 64) ∉
      LLVM2Lean.IR.fbinCands .preferred .fadd (fmfTr [.Nnan]) .double 0x7FF8000000000000#64
        0x3FF0000000000000#64 := by
  refine ⟨by decide +kernel, ?_⟩
  have hc : LLVM2Lean.IR.fbinCands .preferred .fadd (fmfTr [.Nnan]) .double 0x7FF8000000000000#64
      0x3FF0000000000000#64 = [] := by
    apply eq_of_beq; decide
  rw [hc]; exact List.not_mem_nil

/-- **Mutation (the index)**: a NaN request one past the candidates is not well formed. -/
theorem not_ok_past : ¬ (Req.nan csX csX.length).Ok := by
  simp [Req.Ok]

/-- A one-step machine that makes that request is not `ReadsOk`: the conclusion of `readsOk_F5`
is not vacuous. The machine here is a toy one on `Nat`, so this shows only that `ReadsOk` can
fail; it does not exhibit an F5 position (of `S5`) whose request is ill formed. -/
theorem not_readsOk_past :
    ¬ ReadsOk (fun x y : Nat => x = 0 ∧ y = 1) (fun x => if x = 0 then [.nan csX csX.length] else [])
      0 := by
  intro h
  have hr := h _ _ (.step (y := 1) ⟨rfl, rfl⟩ (.refl 1)) (.nan csX csX.length) (by simp)
  exact not_ok_past hr

end Examples

end Equiv.Whole.ReadsOkF5

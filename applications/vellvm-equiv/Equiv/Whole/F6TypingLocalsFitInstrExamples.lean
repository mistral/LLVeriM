import Equiv.Whole.F6TypingLocalsFitInstr
import Equiv.Whole.F6TypingLocalsFitMineExamples
import Equiv.Whole.F6TypingLoadFits
import Equiv.Ops.MemInvInitF4Mod

/-!
# Rule 6 for `InstrStepFits`

Each piece of `localsFit_of_pieces` has one instance, with every hypothesis met at a real step of
a real `CorrP` pair. For `InstrStepFits` the step is `divzero.ll`'s (llvm2lean corpus
`stage0/fidelity`) first instruction `%z = sub i32 1, 1`, a non-call operation, run from `@main`'s
entry:

* `dz_facts`: `@main` is the only definition, with no parameters and no globals, and its entry
  block starts with `%z = sub i32 1, 1`;
* the entry position is `Reach6` (`F6Mutations.reach6_main0_entry`) and its top frame is `TopOk`
  (`entryFits`), which gives `InstrStepFits`' frame hypotheses (`d ∈ defs`, block map, `liveD`,
  `cur ∈ reachIds`, `EnvFits` of the entry locals);
* the instruction runs (`VRun_instr_op`): `1 - 1` is a value, written to `%z`.

`instrStepFits_hyps_divzero` states all of `InstrStepFits`' hypotheses at that step, and
`instrStepFits_divzero` applies `instrStepFits loadFitsLeaf` to them: the locals after the step
(`%z` bound to `0`) fit `tyEnv _ @main` (`%z : i32`).
-/

namespace Equiv.Whole.F6TypingLocalsFitInstrExamples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Typing
open Equiv.Whole.ExamplesRunF1 (divzeroP divzeroV divzeroM lower_divzero corrP_divzero)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

def dzDf : definition dtyp (cfg dtyp) := divzeroV.m_definitions[0]!
def dzB0 : block dtyp := (blks (df_instrs dzDf))[0]!

abbrev i32D : dtyp := DTYPE_Base (DTYPE_I 32)
abbrev one : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.uint.D1 Decimal.uint.Nil)))
/-- `%z = sub i32 1, 1`. -/
abbrev subOp : exp dtyp := OP_IBinop (ibinop.Sub false false) i32D one one

theorem inF4_divzero : Equiv.Fragment.InF4 divzeroP := by decide +kernel

set_option maxRecDepth 100000 in
theorem tyOk_divzero : TyOkD (lower divzeroP) = true := by rw [lower_divzero]; decide +kernel

set_option maxRecDepth 10000 in
/-- `divzero.ll`'s `@main`: the only definition, no parameters, no globals, and the entry block
starts with `%z = sub i32 1, 1`. -/
theorem dz_facts : divzeroV.m_definitions = [dzDf] ∧ divzeroV.m_globals = [] ∧
    RM.find (init (df_instrs dzDf)) (ocfg_map (blks (df_instrs dzDf))) = some dzB0 ∧
    df_args dzDf = [] ∧
    ∃ md c, dzB0.blk_code = ((IId (Name (string% "z")), INSTR_Op subOp), md) :: c :=
  ⟨by unfold dzDf divzeroV; rfl, rfl, rfl, by unfold dzDf divzeroV; rfl, _, _, rfl⟩

/-- `1 - 1` at `i32` is a value, in any local environment. -/
theorem subOp_val (l : Vellvm.Semantics.Handlers.Local.local_env) :
    ∃ v, opVal l subOp = some (Vellvm.Semantics.EOU.raise_ret v) :=
  ⟨_, rfl⟩

set_option maxRecDepth 100000 in
/-- **Instance** (rule 6): at `divzero.ll`'s `@main` entry, every hypothesis of `InstrStepFits`
holds for the step `%z = sub i32 1, 1`. -/
theorem instrStepFits_hyps_divzero :
    ∃ (F : FTab) (x : VPos) (d : definition dtyp (cfg dtyp)) (i : VInstrT) (c : code dtyp)
      (s' : FusedS), CorrP divzeroP divzeroM ∧
      (Equiv.Fragment.InF4 divzeroP ∨ Equiv.Fragment.InF5 divzeroP) ∧
      TyOkD (lower divzeroP) = true ∧ Reach6 divzeroP F x ∧ d ∈ (lower divzeroP).m_definitions ∧
      x.top.bmap = ocfg_map (blks (df_instrs d)) ∧ liveD (lower divzeroP) d = true ∧
      x.top.cur ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧
      EnvFits (tyEnv (lower divzeroP) d) (locals x.st) ∧
      x.top.code = i :: c ∧ isCall i = false ∧
      RunsTo F (denote_instr i x.top.va) x.st () s' := by
  obtain ⟨hdf, hgl, hfind, hargs, md, c, hcode⟩ := dz_facts
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_divzero corrP_divzero
  obtain ⟨F, x, hR, -⟩ := Equiv.Whole.F6Mutations.reach6_main0_entry divzeroP divzeroM dzDf dzB0
    hM (by rw [lower_divzero]; decide +kernel) (by rw [lower_divzero]; decide +kernel)
    (by rw [lower_divzero, hgl]; decide) (by rw [lower_divzero, hgl]; decide)
    (by rw [lower_divzero, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold dzDf divzeroV; rfl) hargs hfind
  obtain ⟨fv, a, s0, x0, hR0, he, ha⟩ :=
    Equiv.Whole.F6TypingLocalsFitMineExamples.entry_of_reach6 hR
  obtain ⟨d, hd, hbm, hlive, hcur, hE⟩ := entryFits divzeroP divzeroM F fv a s0 x0 corrP_divzero
    (.inl inF4_divzero) tyOk_divzero he ha
  obtain ⟨df, b0, bs, vs', σ1, σ2, va, hdf', -, -, hb0, -, -, -, rfl⟩ := he
  rw [lower_divzero, hdf, List.mem_singleton] at hdf'
  subst hdf'
  rw [hfind] at hb0
  cases hb0
  let x0 : VPos := ⟨entryFrm dzDf dzB0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩
  have hc0 : x0.top.code = ((IId (Name (string% "z")), INSTR_Op subOp), md) :: c := hcode
  obtain ⟨v, hv⟩ := subOp_val (locals x0.st)
  have hrun : RunsTo F (denote_instr ((IId (Name (string% "z")), INSTR_Op subOp), md) x0.top.va)
      x0.st () (withLocals x0.st (Maps.add (Name (string% "z")) v (locals x0.st))) :=
    fun r _ k => VRun_instr_op r _ subOp md _ k x0.st v hv
  exact ⟨F, x0, d, _, c, _, corrP_divzero, .inl inF4_divzero, tyOk_divzero, hR0, hd, hbm, hlive,
    hcur, hE, hc0, rfl, hrun⟩

/-- **`InstrStepFits` at the instance**: after `%z = sub i32 1, 1` at that `Reach6` position, the
locals fit `tyEnv _ @main`. -/
theorem instrStepFits_divzero :
    ∃ (F : FTab) (x : VPos) (d : definition dtyp (cfg dtyp)) (s' : FusedS), Reach6 divzeroP F x ∧
      EnvFits (tyEnv (lower divzeroP) d) (locals s') := by
  obtain ⟨F, x, d, i, c, s', hC, hp, hty, hR, hd, hbm, hlive, hcur, hE, hcode, hcall, hrun⟩ :=
    instrStepFits_hyps_divzero
  exact ⟨F, x, d, s', hR, instrStepFits loadFitsLeaf divzeroP divzeroM F x d i c s' hC hp hty hR hd
    hbm hlive hcur hE hcode hcall hrun⟩

end Equiv.Whole.F6TypingLocalsFitInstrExamples

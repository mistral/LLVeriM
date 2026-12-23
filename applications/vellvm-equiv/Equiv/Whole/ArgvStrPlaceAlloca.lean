import Equiv.Whole.ArgvStrPlaceTick
import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.AllocaSimGlueF6
import Equiv.Whole.GlueF6Step

/-!
# F4's `alloca` arm at one block position

`StrPlace.alloca` (`ArgvStrLock`, F4) asks, at a function frame whose head instruction is
`alloca t cw count al sd`, that for every count `n` the operand evaluates to (with
`n * t.allocSize < Mem.maxAlloc`), the oracle's answer at the current internal tick is `PlaceAt` the
frame's memory at size `n * t.allocSize` and alignment `max (alignOr t al) 1`. This file proves it
**per position**, from one `R_F6` mid-block position (`MidBlockF6At`, `ArgvStrAccInst`) whose next
L-side instruction is that `alloca`. Chain (C) normalises every function-frame entry
to a mid-block position (block entries through `isp = []`), so there is no `AtBlockF6At` arm.

* `strPlace_alloca_of_mid`: at any standard request map `Rq` (`RqStd`) and any excluded set `Bx`
  containing `BadPlace`'s `alloca` arm (`AllocaSimGlueF6.BadPlaceAlloca`), at a position `x` outside
  `Bx`. The route is `AllocaSimGlueF6.alloca_sim6'_at`'s: the `alloca` is F6's, so its count is the
  constant `i32 1`; `¬ BadPlaceAlloca` gives `PlaceOk` at Vellvm's next address; Vellvm's `alloca`
  steps `x` (`VStep6`); `Rq x = [.place c]`; and `ArgvStrPlaceTick.placeAt_tick` at `j = 0`.
* `strPlace_alloca_of_mid_rq6`: the corollary C calls, at `Rq6`, from `Reach6 p F x` and
  `RunHypF6 p` (`¬ Bad6` by `GlueF6Step.runHypF6_not_bad6`; `BadPlaceAlloca ⊆ Bad6`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (MemMap VState TyRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.AllocaSimGlueF6 (BadPlaceAlloca)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The count `i32 1` evaluates to `1`, and only to `1`. -/
theorem opdVal_const_one {o : Orc} {s : St} {ρ : Env} {n : BitVec 32}
    (h : OpdVal o s ρ (.const (.int 32 1)) (.int 32 (.val n))) : n = 1#32 := by
  obtain ⟨l, s', h⟩ := h
  have h1 : (letI : Who := Who.main; (Opd.eval ρ (.const (.int 32 1)) : M Val)).run o s =
      .ret [] (.ok (.int 32 (.val 1#32)), s) := by
    simp only [Opd.eval_const, Const.eval_int]; rfl
  rw [h1] at h
  simp at h
  exact h.2.1.symm

/-- **The `alloca` LLVM2Lean runs next, at a mid-block position whose Vellvm head is an `alloca`**:
the block `lb`'s instruction after the executed prefix `isp` is the related `alloca` (`CodeRel`'s
head, `InstRel.alloca`): a related type, and, without a `num_elements` annotation (F6), the count
`i32 1`. This supplies `strPlace_alloca_of_mid`'s `hb`/`hi` from the position's code alone. -/
theorem mid_alloca_inst {q : Vellvm.Syntax.CFG.mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x : VPos} {wild : Bool}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF6At q μ F m o genv w d dead cv cl Tr inv (some x) wild lb isp ρ s)
    {x0 : raw_id} {dt : dtyp} {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {c : code dtyp}
    (hx : x.top.code = ((IId x0, INSTR_Alloca dt anns), md) :: c) :
    ∃ b t cw count al, cl.fn.blocks[lb]? = some b ∧
      b.insts[isp.length]? = some (.alloca t cw count al false) ∧ Equiv.Bridge.TyRel dt t ∧
      (Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none →
        cw = 32 ∧ count = .const (.int 32 1)) := by
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, -, -, -, -, hins, hCR, -, -, -, -, -, -, -, -, -, -,
    -, hPos, -, -, -, -, -, -⟩ := hM
  obtain ⟨-, hcode, -, -⟩ := hPos x rfl
  rw [hx] at hcode
  subst hcode
  cases hCR with
  | @cons _ _ _ _ _ i is hI _ _ =>
  cases hI with
  | @alloca _ _ _ _ t cw count al ht _ hcount _ =>
  refine ⟨b, t, cw, count, al, hb, ?_, ht, fun hne => ?_⟩
  · rw [hins, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [hne] at hcount; cases hcount; exact ⟨rfl, rfl⟩

/-- **F4's `alloca` arm at a mid-block position**. At an `R_F6`
mid-block position at label `lb`, executed prefix `isp`, registers `ρ` and state `s`, whose tick fact
is the oracle's answer to F6's runs from `x` (`OracleFrom6 (VStep6 (lower p) F) Rq o x`), and whose
next LLVM2Lean instruction is `alloca t cw count al sd`: if `Rq` is standard and `x` is outside an
excluded set `Bx` that contains `BadPlaceAlloca F`, then for every count `n` the operand evaluates to
with `n * t.allocSize < Mem.maxAlloc`, the oracle's answer at the tick is `PlaceAt s.mem` at
`StrPlace.alloca`'s size and alignment. -/
theorem strPlace_alloca_of_mid {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {μ : MemMap} {o : Orc} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {x : VPos} {wild : Bool}
    {Rq : VPos → List F6.Req6} {Bx : VPos → Prop}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    {b : Block} {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d dead cv cl
      (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) Rq o x) inv (some x) wild lb isp ρ s)
    (hRq : F6.RqStd Rq) (hBx : ∀ y, BadPlaceAlloca F y → Bx y) (hB : ¬ Bx x)
    (hb : cl.fn.blocks[lb]? = some b) (hi : b.insts[isp.length]? = some (.alloca t cw count al sd)) :
    ∀ n, OpdVal o s ρ count (.int cw (.val n)) → n.toNat * t.allocSize < Mem.maxAlloc →
      PlaceAt s.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) (o.int s.ticks.int) := by
  intro n hn _hmax
  obtain ⟨b', vb, sc0, pre, rest, isr, st, hb', hvb, -, -, hcodeV, hins, hCR, -, -, -, -, hMF, -, -,
    -, -, -, -, hPos, -, -, -, -, -, hT⟩ := hM
  rw [hb] at hb'; cases hb'
  obtain ⟨-, hcode, -, hst⟩ := hPos x rfl
  -- the `alloca` is the head of the rest of the block, on both sides
  rw [hins, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
  cases hCR with
  | nil => simp at hi
  | @cons _ id ins md c iL isr' hI _ _ =>
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
  subst hi
  cases hI with
  | op h => cases h
  | @alloca x0 dt anns _ _ _ _ _ ht hann hcount hal =>
  -- F6's `alloca`: the count is the constant `i32 1`
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hF := Equiv.Whole.AllocaSimGlueF6.alloca_facts6 hp hdm hbm him
  have hne := Equiv.Corr.numElems_none hF.2.1
  rw [hne] at hcount
  cases hcount
  have hn1 := opdVal_const_one hn
  subst hn1
  -- LLVM2Lean's shape: a power-of-two alignment, a sized type
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hsh := (Equiv.Sim.Instr.Inst.wf_ok hw).2
  simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  obtain ⟨hsized, hpow⟩ := hsh
  have hvoid : t ≠ .void := by rintro rfl; simp [LLVM2Lean.IR.Ty.sized] at hsized
  have hpos : al ≠ 0 := by rintro rfl; simp [LLVM2Lean.IR.isPow2] at hpow
  have hv := Equiv.Ops.AllocaAux.dtyp_eqb_void ht hvoid
  -- `¬ BadPlaceAlloca`: Vellvm's next address is `PlaceOk`
  have hcnt1 : Equiv.Whole.RunHypF3.AllocaCount F anns x.st 1 := by
    unfold Equiv.Whole.RunHypF3.AllocaCount; rw [hne]
  have hAl := Equiv.Whole.AllocaSimGlueF6.allocaAlignL_eq ht hal hpos
  have hTy := Equiv.Bridge.toTy?_eq_some_iff.mpr ht
  have hok : F6.PlaceOk x.st.1 (N.toNat 1 * t.allocSize) (alignOr t al)
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 (Equiv.Whole.RunHypF3.declAlign dt anns).toNat) := by
    refine Classical.byContradiction fun hcon => ?_
    exact hB (hBx x ⟨x0, dt, anns, md, c, 1, t, alignOr t al, hcode, hcnt1, hTy, hAl, .inr hcon⟩)
  -- Vellvm's `alloca` steps `x`
  obtain ⟨σ', v, hr⟩ : ∃ σ' v, Equiv.Ops.runMemE (handle_memoryM
      (Alloca dt 1 (Vellvm.Semantics.Attributes.explicit_alignment anns))) x.st.1 = .raise_ret (σ', v) :=
    ⟨_, _, Equiv.Whole.AllocaF6.alloca_run6 dt 1 _ x.st.1 hv⟩
  have hrunV : Equiv.Whole.RunHypF3.RunsTo F (denote_instr ((IId x0, INSTR_Alloca dt anns), md) x.top.va)
      x.st () (Equiv.Sim.VInstr.withLocals (σ', x.st.2) (Maps.add x0 v (Equiv.Sim.VInstr.locals x.st))) := by
    intro T O r _ k
    exact Equiv.Sim.InstrF3.VRun_alloca1 r x0 dt anns md _ k x.st σ' v hne hr
  obtain ⟨log', hlog⟩ := Equiv.Whole.RelF3.logAfter_exists F ((IId x0, INSTR_Alloca dt anns), md) x.top.va
    x.st _ x.log hrunV (fun y t' anns' h => by
      simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at h
      obtain ⟨-, -, rfl⟩ := h; exact hne)
  have hVS : F6.VStep6 (Equiv.Corr.lower p) F x
      ⟨{ x.top with code := c }, x.callers,
        Equiv.Sim.VInstr.withLocals (σ', x.st.2) (Maps.add x0 v (Equiv.Sim.VInstr.locals x.st)), log'⟩ :=
    Equiv.Whole.F6Mutations.vstep6_instr x.top _ c x.callers x.st _ x.log log' hcode rfl hrunV hlog
      ⟨rfl, rfl⟩ rfl
  -- the request at `x` is the placement at Vellvm's next address
  have hRqx : Rq x = [.place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat).toNat] := by
    rw [hRq x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode])]
    unfold F6.Rq6; rw [hcode]
  have hj : (Rq x)[0]? = some (.place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      (Equiv.Whole.RunHypF3.declAlign dt anns).toNat).toNat) := by rw [hRqx]; rfl
  rw [← hst] at hMF
  have hP := placeAt_tick hT hVS hj hMF hok
  have h1 : N.toNat 1 = 1 := rfl
  have h1' : (1#32 : BitVec 32).toNat = 1 := rfl
  rw [max_one_of_placeOk hok, h1', Nat.one_mul]
  rw [h1, Nat.one_mul] at hP
  exact hP

/-- **F4's `alloca` arm at a reached mid-block position, at `Rq6`** (the form C calls): at the
default request map `Rq6` and any `wild`, a reached position (`Reach6 p F x`) of a program meeting
`RunHypF6 p` is not `Bad6` (`GlueF6Step.runHypF6_not_bad6`), so not `BadPlaceAlloca`
(`AllocaSimGlueF6.bad6_of_badPlaceAlloca`). -/
theorem strPlace_alloca_of_mid_rq6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {μ : MemMap} {o : Orc} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop} {x : VPos} {wild : Bool}
    {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    {b : Block} {t : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    (hp : Equiv.Fragment.InF6 p) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hRH : F6.RunHypF6 p) (hR : F6.Reach6 p F x)
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d dead cv cl
      (F6.OracleFrom6 (F6.VStep6 (Equiv.Corr.lower p) F) F6.Rq6 o x) inv (some x) wild lb isp ρ s)
    (hb : cl.fn.blocks[lb]? = some b) (hi : b.insts[isp.length]? = some (.alloca t cw count al sd)) :
    ∀ n, OpdVal o s ρ count (.int cw (.val n)) → n.toNat * t.allocSize < Mem.maxAlloc →
      PlaceAt s.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) (o.int s.ticks.int) :=
  strPlace_alloca_of_mid hp hC hH hM F6.rqStd_rq6
    (Bx := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F)
    (fun _ h => Equiv.Whole.AllocaSimGlueF6.bad6_of_badPlaceAlloca h)
    (Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hRH hR) hb hi

end Equiv.Whole.ArgvStrEq

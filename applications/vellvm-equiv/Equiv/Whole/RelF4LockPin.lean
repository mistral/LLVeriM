import Equiv.Whole.RelF4WalkPin
import Equiv.Whole.RelF4Lock
import Equiv.Whole.LibOkExactLockGlue

/-!
# The pinned F4 walk over a call-free stretch

LibOk' .f4 (iii): `RelF4LockAt.walk_step4_P` and `blk_walk4_P` with the segment's cursor kept at
pinned witnesses: `MidBlockF4At … lb b isp isr ρ s ∧ CurL … ρ isr s` before each step, and the
successor's `MidBlockF4At ∧ CurL` after it (`WalkOut4At`). One step dispatches on `libIntr?`, as
`walk_step4_P`: the straight-line instruction goes to `PinWalk4` (`RelF4WalkPin.walk_step4_instr_pin`),
the library intrinsic to `PinWalkLib4`. The stretch is the same induction as `blk_walk4_P`.

The leaf statements (`WalkOut4At`, `PinWalk4`, `PinWalkLib4`, `PinBlkWalk4`, `CurOk`) are
`LibOkExactLockGlue`'s; `pinBlkWalk4` proves its `PinBlkWalk4` from the two
walk leaves, and `pinWalk4_of_instrSim` its `PinWalk4` from `InstrSim4AP`.
-/

namespace Equiv.Whole.RelF4LockPin

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (MidBlockF4At CurL midBlockF4_iff LibCallOkAt)
open Equiv.Whole.LibOkExactLockGlue (WalkOut4At PinWalk4 PinWalkLib4 PinBlkWalk4 CurOk)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `PinWalk4` from `InstrSim4AP` (`RelF4WalkPin.walk_step4_instr_pin`; the no-`freeze` premise
from `nofrz_walk4`). -/
theorem pinWalk4_of_instrSim (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : Equiv.Corr.InF4aL m)
    (hP : Equiv.Whole.RelF4WalkPin.InstrSim4AP)
    (f : FnId) (args : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    PinWalk4 q ws m F genv o f args w d cv cl := by
  intro μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos i c hcode hnc hli
  have hM' : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) :=
    (midBlockF4_iff q μ F m o genv w d _ cv cl _ _).2 ⟨lb, b, isp, isr, ρ, s, hM⟩
  exact Equiv.Whole.RelF4WalkPin.walk_step4_instr_pin q ws m F genv o hC (fr := false) hD hL hH hS hG
    hGLog hLib hP hH.1 hM hCur hos i c hcode hnc hli (nofrz_walk4 hD hH hM' hcode)

/-- **One code step at a pinned cursor** (`RelF4LockAt.walk_step4_P` at pinned witnesses): the
straight-line case by `PinWalk4`, the library intrinsic by `PinWalkLib4`. -/
theorem walk_step4_PP (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {f : FnId} {args : M (List Val)} {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV}
    {cl : SegL} (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hCur : CurL m f args o cl lb b ρ isr s) (hos : s.os.started = false)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (hcode : x.top.code = i :: c)
    (hnc : isUCall i = false)
    (hP : PinWalk4 q ws m F genv o f args w d cv cl)
    (hW : PinWalkLib4 q ws m F genv o f args w d cv cl) (hOk : CurOk m f args o) :
    WalkOut4At q m F genv o f args μ x w d cv cl lb b c := by
  cases hli : GlueF4.libIntr? i with
  | none => exact hP μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos i c hcode hnc hli
  | some n =>
    exact hW μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos (hOk cl lb b ρ isr s hH.1 hCur) i c hcode
      hnc n hli

/-- **A call-free stretch at a pinned cursor** (`RelF4LockAt.blk_walk4_P` at pinned witnesses; the
same induction): from `MidBlockF4At ∧ CurL` at `x` with `x.top.code = pre ++ rest` and no user call
in `pre`, the walk reaches `rest` in block `lb` with the cursor pinned there, or ends in UB or an
excuse. -/
theorem blk_walk4_PP (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {f : FnId} {args : M (List Val)} {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV}
    {cl : SegL} (hH : HeadF1 q ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ q genv cl.s0) (hGLog : GlueF4.GlobalsLogInv μ q genv cl.s0.mem)
    (hLib : LibTable q F genv)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s)
    (hCur : CurL m f args o cl lb b ρ isr s) (hos : s.os.started = false)
    (pre rest : code dtyp) (hcode : x.top.code = pre ++ rest) (hnc : nUCalls pre = 0)
    (hP : PinWalk4 q ws m F genv o f args w d cv cl)
    (hW : PinWalkLib4 q ws m F genv o f args w d cv cl) (hOk : CurOk m f args o) :
    WalkOut4At q m F genv o f args μ x w d cv cl lb b rest := by
  induction pre generalizing μ x isp isr ρ s with
  | nil =>
    exact .inl ⟨μ, x, isp, isr, ρ, s, Equiv.Bridge.MemMap.Le.refl μ, .refl x, rfl, .refl _,
      by simpa using hcode, hS, hM, hCur, hos⟩
  | cons i pre ih =>
    have hi : isUCall i = false := by
      cases h : isUCall i with
      | false => rfl
      | true => simp [nUCalls, h] at hnc
    have hpre : nUCalls pre = 0 := by
      simpa [nUCalls, List.filter_cons, hi] using hnc
    rcases walk_step4_PP q ws m F genv o hH hS hG hGLog hLib hM hCur hos i (pre ++ rest)
        (by simpa using hcode) hi hP hW hOk with
      ⟨μ1, x1, isp1, isr1, ρ1, s1, hμ1, hx1, hc1, hl1, hcode1, hS1, hM1, hCur1, hos1⟩ | hub | hex
    · rcases ih hS1 (globalsInv_mono hμ1 hG) (GlueF4.globalsLogInv_mono hμ1 hGLog) hM1 hCur1 hos1
          hcode1 hpre with
        ⟨μ', x', isp', isr', ρ', s', hμ', hx', hc', hl', hcode', hS', hM', hCur', hos'⟩ | hub |
          ⟨y, hy, hSy, hb⟩
      · exact .inl ⟨μ', x', isp', isr', ρ', s', hμ1.trans hμ', hx1.trans hx', hc'.trans hc1,
          hl1.trans hl', hcode', hS', hM', hCur', hos'⟩
      · exact .inr (.inl hub)
      · exact .inr (.inr ⟨y, hx1.trans hy, hSy, hb⟩)
    · exact .inr (.inl hub)
    · exact .inr (.inr hex)

/-- **`PinBlkWalk4`** (`LibOkExactLockGlue`) from the straight-line leaf `PinWalk4`, the
library-intrinsic leaf `PinWalkLib4` and `CurOk` (`blk_walk4_PP`). -/
theorem pinBlkWalk4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : FnId) (args : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL)
    (hP : PinWalk4 q ws m F genv o f args w d cv cl)
    (hW : PinWalkLib4 q ws m F genv o f args w d cv cl) (hOk : CurOk m f args o) :
    PinBlkWalk4 q ws m F genv o f args w d cv cl :=
  fun _ _ hH hS hG hGLog hLib _ _ _ _ _ _ hM hCur hos pre rest hcode hnc =>
    blk_walk4_PP q ws m F genv o hH hS hG hGLog hLib hM hCur hos pre rest hcode hnc hP hW hOk

end Equiv.Whole.RelF4LockPin

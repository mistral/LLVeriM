import Equiv.Whole.LibOkExactF4Stmt

/-!
# The callee's entry pair at pinned witnesses

`RelF4.R_F4_callee_entry` with `R_F4`'s `AtBlockF4` disjunct given at the witnesses its proof uses
(`LibOkExactF4Stmt.AtBlockF4At` at block 0, `enterFn`'s environment `vs.toArray`, and the state
`enterSt {} g (fng.attrs.meet {}) s1`), which are the ones `LibOkExactReachCurL.curL_enter` (and
`curL_start`) pin LLVM2Lean's cursor at. Needed by the pinned closure of
`R_F4I (PinF4 …)`: the lock's argc entry pair, and leaf (i)
`LockCallF4.call_step4_def_pin`'s callee entry.

* `R_F4_callee_entry_atBlock` (in `RelF4`, beside `R_F4_callee_entry`, which is derived from it):
  the proof, concluding the pinned `AtBlockF4At` (with `SegAt` and
  the head facts);
* `R_F4_callee_entry_at`: `∃ n d w b, HeadF1 … ∧ fng.blocks[0]? = some b ∧
  AtBlockF4At … 0 b vs.toArray (enterSt …) ∧ R_F4 …`.

Same premises as `R_F4_callee_entry`; its rule-6 instances apply (`RelF4fr`, `FnF4Lock` discharge
them at corpus programs), and `LockCallF4Examples` uses this one.
-/

namespace Equiv.Whole.RelF4

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF3 (mainPos0 mainPosArgc PadG)
open Equiv.Whole.RelF3 (AtBlockF3 MidBlockF3 LocalsLive)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelEntry (ArgsRel)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The callee's entry at named witnesses -/


/-- **`RelF4.R_F4_callee_entry_at`** (for the lock's argc entry and
`LockCallF4.call_step4_def_pin`): `RelF4.R_F4_callee_entry`'s premises, and its conclusion `R_F4` kept alongside
the pinned `AtBlockF4At` at block 0 (`fng.blocks[0]? = some b`), `enterFn`'s environment `vs.toArray`
and the state `enterSt {} g (fng.attrs.meet {}) s1`. -/
theorem R_F4_callee_entry_at (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (hG : GlobalsInv μ q genv s1) (hGLog : GlueF4.GlobalsLogInv μ q genv s1.mem)
    (hLib : LibTable q F genv)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : RelF3.LogMatch μ x s1.mem) (hAL : ArgsLiveF4 μ x s1.mem args vs)
    (hSL : RelF3.StackLogged μ x s1.mem) (hHL : HeapLogged μ x s1.mem)
    (hAO : ArgvOnly4 μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : RelF3.AlignInv μ x s1.mem) (hGL : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s1)
    (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hLG : LocalsInLogG q x (Equiv.Corr.argvOf dfg)) (hMLG : GlueF4.MemInLogG q x)
    (hCG : GlueF4.ConstGlobals μ q genv s1.mem)
    (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s1 (Equiv.Corr.argvOf dfg) (locals x.st))
    (hAc : ActsF4 s1) (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ s1.mem)
    (hos : s1.os.started = false) :
    ∃ (n : Nat) (d : VDef) (w : FnWit) (b : Block),
      HeadF1 q ws m F genv w d (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) ∧
      fng.blocks[0]? = some b ∧
      AtBlockF4At q μ m o genv w d (Equiv.Corr.deadF4 q d) (entryV dfg b0 dt args st1)
        (GlueF4.entryL4 m o g fng vs s1 n) (InvF4 μ (Equiv.Corr.argvOf d) x (GlueF4.entryL4 m o g fng vs s1 n))
        (some x) 0 b vs.toArray (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1) ∧
      R_F4 q ws m F genv o μ x (entryV dfg b0 dt args st1) (GlueF4.entryL4 m o g fng vs s1 n) := by
  obtain ⟨n, hSA, d, w, b, hH, hG', hGL', hLib', hAt⟩ :=
    R_F4_callee_entry_atBlock q ws m F genv o μ hC hT hg hd hb0 dt hty args vs hA st1 hgl s1 ha hMF hfa hAF hG
      hGLog hLib x hx hxs hLM hAL hSL hHL hAO hPG hAI hGL hPd hLG hMLG hCG hNF hAc hBK
  have hb : fng.blocks[0]? = some b := by
    obtain ⟨-, -, -, hb, -⟩ := hAt; exact hb
  exact ⟨n, d, w, b, hH, hb, hAt, hSA, d, w, hH, hG', hGL', hLib',
    Or.inl ⟨0, b, _, _, hAt, hos⟩⟩

end Equiv.Whole.RelF4

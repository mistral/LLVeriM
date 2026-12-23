import Equiv.Whole.LibOkExactLockGlue

/-!
# The library-call leaf by callee

`LibOkExactLockGlue.PinLibCall4` (leaf (ii), a call of a declaration at a pinned cursor) split by
callee. At an F4 program, a declared callee that is not a Vellvm intrinsic is `puts` or `putchar`
(`RelF4.libName_of_decl`: `declOkD` admits only `libDecls`' names, and `malloc`, `free` and
`llvm.mem*` are intrinsics, so they are walked by `PinWalkLib4`, not called here). So
`PinLibCall4` is assembled from one pinned leaf per callee:

* `PinPutchar4`, `PinPuts4`: `PinLibCall4`'s statement at `f = putchar` / `f = puts` (the same
  binders, in the same order, with `f ∈ declNamesD q` kept). These are the per-callee leaves
  (`callAt4_pin`).
* `pinLibCall4_of`: `PinLibCall4` from the two, by `libName_of_decl`.
* `leafPinLibCall4_of`: the same at `LeafF4` (the family `pinLeavesF4_of` consumes).

The leaves take `LibCallOkAt` at the cursor, which gives the output answers at the cursor's own
witnesses (`OutOkPin.envOkPin_of_libCallOkAt`). Free of `sorry`.
Rule 6: `pinLibCall4_of` has no premise about the program or the oracle beyond the two leaves and
`InF4D q`. It changes no hypothesis and adds no assumption to the statement it proves. Its
non-vacuity is that of `PinLibCall4`'s cursor premises (`LibOkExactLockGlueExamples`).
-/

namespace Equiv.Whole.LibCallPin4

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L)
open Equiv.Ops (MemInv PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 StepF4' GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4
open Equiv.Whole.LibOkExactF4Stmt (CurL AtBlockF4At MidBlockF4At PinF4 LibCallOkAt)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.LibOkExactLockGlue (RPin PinLibCall4 LeafF4)

set_option autoImplicit false

/-- **The library-call leaf at one callee `g`**: `PinLibCall4`'s statement at `f = g`. -/
def PinLibCallAt4 (g : function_id) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (fL : FnId) (argsL : M (List Val)) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∀ (μ : MemMap) (x : VPos), HeadF1 q ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ q genv cl.s0 → GlueF4.GlobalsLogInv μ q genv cl.s0.mem → LibTable q F genv →
    ∀ (lb : Label) (b : Block) (isp isr : List Inst) (ρ : Env) (s : St),
    MidBlockF4At q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl
      (InvF4 μ (Equiv.Corr.argvOf d) x cl) (some x) lb b isp isr ρ s →
    CurL m fL argsL o cl lb b ρ isr s → s.os.started = false →
    LibCallOkAt m o cl.fn ρ isr s →
    ∀ (id : instr_id) (dt : dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global g)) args anns obs), md) :: rest' →
      g ∈ Equiv.Corr.declNamesD q →
      StepF4' F m o q (RPin q ws m F genv o fL argsL) μ x cv cl

/-- **(ii.a) `putchar`** at a pinned cursor. -/
abbrev PinPutchar4 := PinLibCallAt4 (Equiv.FragX.nm "putchar")

/-- **(ii.b) `puts`** at a pinned cursor. -/
abbrev PinPuts4 := PinLibCallAt4 (Equiv.FragX.nm "puts")

/-- **The assembly**: `PinLibCall4` from its `putchar` and `puts` leaves, by `libName_of_decl`. -/
theorem pinLibCall4_of {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {fL : FnId} {argsL : M (List Val)} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF4D q) (hPc : PinPutchar4 q ws m F genv o fL argsL w d cv cl)
    (hPs : PinPuts4 q ws m F genv o fL argsL w d cv cl) :
    PinLibCall4 q ws m F genv o fL argsL w d cv cl := by
  intro μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos hLC id dt f args anns obs md rest'
    hcode hni hf
  rcases libName_of_decl hD hf hni with rfl | rfl
  · exact hPs μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos hLC id dt args anns obs md rest'
      hcode hf
  · exact hPc μ x hH hS hG hGLog hLib lb b isp isr ρ s hM hCur hos hLC id dt args anns obs md rest'
      hcode hf

/-- **The assembly at `LeafF4`**: the family `LibOkExactLockGlue.pinLeavesF4_of` consumes. -/
theorem leafPinLibCall4_of (hPc : LeafF4 PinPutchar4) (hPs : LeafF4 PinPuts4) :
    LeafF4 PinLibCall4 :=
  fun q ws m hC hD hL F genv o fL argsL hOk w d cv cl hH =>
    pinLibCall4_of hD (hPc q ws m hC hD hL F genv o fL argsL hOk w d cv cl hH)
      (hPs q ws m hC hD hL F genv o fL argsL hOk w d cv cl hH)

end Equiv.Whole.LibCallPin4

import Equiv.Sim.InstrF5Mem
import Equiv.Sim.InstrF3AllocaSimExamples
import Equiv.Corr.FragmentF5Examples

/-!
# Rule-6 instances and mutations of `InstrF5Mem`

**Instances.**
* The fragment bridges `hF_alloca5`, `hF_store5` and `hF_load5` on the three memory instructions
  of `data/f5-corr/double_mem_call.ll`'s `@f` (`dblMemV`, in `InF5D`: `alloca double, align 8`,
  `store double %x, ptr %p, align 8`, `load double, ptr %p, align 8`; `code_f` reads them off the
  dump).
* `alloca_sim5`, `load_sim5A` and `store_sim5A`, each applied with every premise discharged at the
  function entry state of `InstrF3.AllocaSimExamples` (`σE`, `sE`, `μE`: empty map and locals, one
  frame; `MemF3` by `memF3_empty … |>.push`):
  - `%p = alloca double, align 8`;
  - `%v = load double, ptr null, align 8` (the address an F3 atom, `null`);
  - `store double 2.0, ptr null, align 8`: the stored value is a float literal, an F5 atom that
    F4's `store_sim4A` (`atomD3 v`) does not admit (`not_atomD3_two`).
* `atomVal5` reads the literal `2.0` at `double` (`atomVal5_two`: the bits `0x4000000000000000`),
  where `atomVal3` has no value (`atomVal3_two`).

**Mutations** (one token each, `hF` then fails):
* `double` → `x86_fp80`, `half`, `<2 x float>` in memory: not `memTyD5` (and `instrOkD5` rejects
  `vec_mem_call.ll`'s `alloca <2 x float>`, `not_instrOkD5_vecAlloca`);
* F4's premise at `double`: `memTyD double = false` (`not_memTyD_double`), so `memTyD5` is what
  admits the F5 instances;
* the stored literal at `x86_fp80`: `atomVal5` has no value (`atomVal5_fp80`).

Every proof is `decide +kernel`, `rfl` or an application, with the 3 standard axioms.
-/

namespace Equiv.Sim.InstrF5MemExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Bridge (TyRel)
open Equiv.Sim.InstrF3.AllocaSimExamples (σE sE μE mE fnE cfgE hM hL hA hVf hfr)
open Equiv.Sim.InstrF5Mem
open Equiv.Corr.FragmentF5Examples (dblMemV vecMemV)
open LLVM2Lean.IR (Inst Who)
open FVM (Orc)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

local instance : Who := Who.main

/-! ## The instructions of `double_mem_call.ll` -/

def xp : raw_id := .Name (string% "p")
def xx : raw_id := .Name (string% "x")
def xy : raw_id := .Name (string% "y")
def xv : raw_id := .Name (string% "v")
def dblT : dtyp := .DTYPE_Base (.DTYPE_FP .FP_double)
def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
/-- `align 8`. -/
def al8 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))

/-- `%p = alloca double, align 8`. -/
def allocaD : instr_id × instr dtyp := (.IId xp, .INSTR_Alloca dblT [al8])
/-- `store double %x, ptr %p, align 8`. -/
def storeD : instr_id × instr dtyp :=
  (.IVoid 0, .INSTR_Store (dblT, .EXP_Ident (.ID_Local xx)) (ptrT, .EXP_Ident (.ID_Local xp)) [al8])
/-- `%y = load double, ptr %p, align 8`. -/
def loadD : instr_id × instr dtyp :=
  (.IId xy, .INSTR_Load dblT (ptrT, .EXP_Ident (.ID_Local xp)) [al8])

set_option maxRecDepth 10000 in
/-- They are the first three instructions of `@f` in the dump of `double_mem_call.ll`. -/
theorem code_f : (dblMemV.m_definitions.head?.bind fun d => d.df_instrs.blks.head?.map fun b =>
    (b.blk_code.take 3).map Prod.fst) = some [allocaD, storeD, loadD] := by rfl

theorem instrOk_allocaD : Equiv.Corr.instrOkD5 false [] [] [] true allocaD = true := by decide +kernel
theorem instrOk_storeD : Equiv.Corr.instrOkD5 false [] [] [] true storeD = true := by decide +kernel
theorem instrOk_loadD : Equiv.Corr.instrOkD5 false [] [] [] true loadD = true := by decide +kernel

/-- `%p` is a local of slot 1 (as in `@f`: `%x` at 0, `%p` at 1). -/
theorem opdRel_p : Equiv.Corr.OpdRel {} [some xx, some xp] ptrT (.EXP_Ident (.ID_Local xp)) (.loc 1) :=
  .loc rfl

/-! ### Instances of the bridges -/

theorem hF_allocaD : Equiv.Corr.memTyD5 dblT = true ∧ [al8].all Equiv.Corr.allocaAnnD = true :=
  hF_alloca5 instrOk_allocaD

theorem hF_storeD : ptrT = .DTYPE_Base .DTYPE_Pointer ∧
    (Equiv.Corr.memTyD5 dblT = true ∧ Equiv.Corr.atomD5 [] (.EXP_Ident (.ID_Local xx)) = true ∧
      Equiv.Sim.LocalsLive4.atomD4 (.EXP_Ident (.ID_Local xp)) = true ∧
      Equiv.Corr.accessAnnOkD [al8] = true) :=
  hF_store5 instrOk_storeD opdRel_p

theorem hF_loadD : ptrT = .DTYPE_Base .DTYPE_Pointer ∧
    (Equiv.Corr.memTyD5 dblT = true ∧ Equiv.Sim.LocalsLive4.atomD4 (.EXP_Ident (.ID_Local xp)) = true ∧
      Equiv.Corr.accessAnnOkD [al8] = true) :=
  hF_load5 instrOk_loadD opdRel_p

theorem ptrFree_double : Equiv.Corr.ptrFreeD dblT = true := ptrFreeD_of_memTyD5 _ hF_allocaD.1

/-! ## The code steps at the entry state

The state is `InstrF3.AllocaSimExamples`'s function entry (`σE`, `sE`, `μE`, empty locals and
scope, the module `mE` with no entity). -/

/-- The literal `2.0`. -/
def two : float_syntax := .FS_decimal (Decimal.decimal.Decimal
  (Decimal.signed_int.Pos (Decimal.uint.D2 Decimal.uint.Nil)) (Decimal.uint.D0 Decimal.uint.Nil))

/-- LLVM2Lean's `alloca double, align 8`. -/
def iA : Inst := .alloca (.fp .double) 32 (.const (.int 32 1)) 8 false
/-- LLVM2Lean's `load double, ptr null, align 8`. -/
def iL : Inst := .load (.fp .double) (.const (.null 0)) 8 false
/-- LLVM2Lean's `store double 2.0, ptr null, align 8`: the literal is the bitcast of its bits. -/
def iS : Inst := .store (.fp .double)
  (.const (.cast .bitcast {} (.int 64) (.fp .double) (.int 64 0x4000000000000000#64)))
  (.const (.null 0)) 8 false

theorem hIA : Equiv.Corr.InstRel mE [] (.IId xp) (.INSTR_Alloca dblT [al8]) [] iA :=
  Equiv.Corr.inst?_sound (by decide +kernel)
theorem hIL : Equiv.Corr.InstRel mE [] (.IId xv) (.INSTR_Load dblT (ptrT, .EXP_Null) [al8]) [] iL :=
  Equiv.Corr.inst?_sound (by decide +kernel)
theorem hIS : Equiv.Corr.InstRel mE [] (.IVoid 0)
    (.INSTR_Store (dblT, .EXP_Float two) (ptrT, .EXP_Null) [al8]) [] iS :=
  Equiv.Corr.inst?_sound (by decide +kernel)

theorem hwA : LLVM2Lean.IR.Inst.wf mE #[] iA = .ok () := by decide +kernel
theorem hwL : LLVM2Lean.IR.Inst.wf mE #[] iL = .ok () := by decide +kernel
theorem hwS : LLVM2Lean.IR.Inst.wf mE #[] iS = .ok () := by decide +kernel

theorem hL4 : Equiv.Sim.LocalsLive4.LocalsLive4 μE sE.mem none Maps.empty #[] :=
  Equiv.Sim.LocalsLive4.LocalsLive4.of3 hL

/-- `mE` has no global, so `GlobalsLive4` holds of any `genv`. -/
theorem hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μE mE Maps.empty sE := by
  intro g gl h; simp [mE] at h

theorem hgo : Equiv.Sim.InstrF4Mem.GlobalOpd mE .EXP_Null := by
  intro h; cases h

/-- `sE`'s memory has no byte, so no fragment byte. -/
theorem hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μE sE none Maps.empty := by
  intro b o q j as h
  exact absurd h (by simp [sE, LLVM2Lean.IR.Mem.byteAt, LLVM2Lean.IR.Mem.pushFrame,
    LLVM2Lean.IR.Mem.empty]; intro h; cases h)

theorem hxa : Equiv.Sim.InstrF3.NotArgv none .EXP_Null := by
  intro y h; cases h

/-- **`alloca_sim5` at the entry**: `%p = alloca double, align 8`. -/
theorem allocaD_sim5 :
    Equiv.Sim.InstrF4Mem.CodeSim4A cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca dblT [al8]), [])] [iA] :=
  alloca_sim5 cfgE 0 fnE 0 Orc.zero Maps.empty rfl (Equiv.Sim.Instr.EnvRel.nil _ _) hIA hF_allocaD
    (by simp) hwA hM hL4 hA hVf hfr

/-- **`load_sim5A` at the entry**: `%v = load double, ptr null, align 8`. -/
theorem loadNull_sim5 :
    Equiv.Sim.InstrF4Mem.CodeSim4A cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IId xv, .INSTR_Load dblT (ptrT, .EXP_Null) [al8]), [])] [iL] :=
  load_sim5A cfgE 0 fnE 0 Orc.zero Maps.empty (Equiv.Sim.Instr.EnvRel.nil _ _) hIL
    ⟨rfl, rfl, by decide +kernel⟩ (by simp) hwL hL4 hxa hG hgo hM hNF hA hVf hfr

/-- **`store_sim5A` at the entry**: `store double 2.0, ptr null, align 8`, the stored value a
float literal (`atomD5`). -/
theorem storeNull_sim5 :
    Equiv.Sim.InstrF4Mem.CodeSim4A cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IVoid 0, .INSTR_Store (dblT, .EXP_Float two) (ptrT, .EXP_Null) [al8]), [])] [iS] :=
  store_sim5A (gl := []) cfgE 0 fnE 0 Orc.zero Maps.empty (Equiv.Sim.Instr.EnvRel.nil _ _) hIS
    ⟨rfl, rfl, rfl, by decide +kernel⟩ hwS hL4 hxa hG hgo hM hA hVf hfr

/-- F4's `store_sim4A` does not take this store: `2.0` is not an F3 atom. -/
theorem not_atomD3_two : Equiv.Corr.atomD3 (.EXP_Float two) = false := by decide +kernel

/-! ## Vellvm's value of the stored literal -/

theorem atomVal5_two : Equiv.Sim.OpdF5.atomVal5 Maps.empty Maps.empty (some dblT) (.EXP_Float two) =
    some (DVALUE_Base (DVALUE_Double (Equiv.Bridge.Float.ofBits64 0x4000000000000000#64))) := by
  rfl

theorem atomVal3_two : Equiv.Sim.InstrF3.atomVal3 Maps.empty (some dblT) (.EXP_Float two) = none := by
  decide +kernel

/-! ## Mutations -/

theorem not_memTyD5_fp80 : Equiv.Corr.memTyD5 (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80)) = false := rfl
theorem not_memTyD5_half : Equiv.Corr.memTyD5 (.DTYPE_Base (.DTYPE_FP .FP_half)) = false := rfl
theorem not_memTyD5_vec :
    Equiv.Corr.memTyD5 (.DTYPE_Array true (N.ofNat 2) (.DTYPE_Base (.DTYPE_FP .FP_float))) = false := rfl
theorem not_memTyD_double : Equiv.Corr.memTyD dblT = false := rfl

/-- `allocaD` with `double` → `x86_fp80`: rejected by `instrOkD5`. -/
theorem not_instrOkD5_fp80Alloca : Equiv.Corr.instrOkD5 false [] [] [] true
    (.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80)) [al8]) = false := by decide +kernel

set_option maxRecDepth 10000 in
/-- `vec_mem_call.ll`'s first instruction of `@f`, `%p = alloca <2 x float>, align 8`, is rejected by
`instrOkD5`. -/
theorem not_instrOkD5_vecAlloca : (vecMemV.m_definitions.head?.bind fun d =>
    d.df_instrs.blks.head?.bind fun b => b.blk_code.head?.map fun i =>
      Equiv.Corr.instrOkD5 false [] [] [] true i.1) = some false := by decide +kernel

theorem atomVal5_fp80 : Equiv.Sim.OpdF5.atomVal5 Maps.empty Maps.empty
    (some (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80))) (.EXP_Float two) = none := by decide +kernel

end Equiv.Sim.InstrF5MemExamples

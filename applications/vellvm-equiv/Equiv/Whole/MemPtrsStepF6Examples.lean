import Equiv.Whole.MemPtrsStepF6
import Equiv.Whole.F6PtrMixRun
import Equiv.Whole.RelF1ArgcExamples

/-!
# Rule 6 for `MemPtrsStepF6`'s position premises: `StoreOk6`, `CopyOk6`, `ArgvFrame`

Each premise of
`MemPtrsStepF6.memPtrsLive6_step` / `memPtrsLive6_step'` that is stated per position gets an
instance and a mutation.

* **`StoreOk6`** at a position whose head is `store i32 %v, ptr %s`:
  - instance `storeOk6_int`: `%v` holds an integer, which has no `DVALUE_B` leaf, no pointer and no
    allocation id;
  - mutation `not_storeOk6_byteLeaf`: `%v` holds a `DVALUE_B` value (a pointer byte), so the
    `noBV` conjunct fails.
* **`CopyOk6`** at a position whose head is F6PtrMixRun's
  `call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)`, under `MemPtrsF6Defs.μv`
  (allocations 1 and 6 are Vellvm-only, the `i32 @main(i32, ptr)` entry's `argv` array and varargs
  block):
  - instance `copyOk6_mapped`: `%s` points into allocation 3, which `μv` maps;
  - mutation `not_copyOk6_argv`: `%s` points into allocation 1, `argv`'s array, which is Vellvm-only.
* **`ArgvFrame`** at `stage0/fidelity/mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv)`), at a
  position whose frame runs `@main`'s body:
  - instance `argvFrame_mainargs`: the exception is `argvOf` of `@main`, which is `%argv`;
  - mutation `not_argvFrame_mainargs_argc`: the exception `%argc` is not the `argv` parameter of any
    definition of the program.

The positions are built from an arbitrary `x0 : VPos` by replacing the head and one local, as
`MemPtrsF6Defs`' memory-level examples do; `ArgvFrame` reads only the frame's block map.
-/

namespace Equiv.Whole.MemPtrsStepF6Examples

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.F6MemTyping (StoreSrc CopySrc)
open Equiv.Whole.MemPtrsStepF6 (StoreOk6 CopyOk6 ArgvFrame)
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4)
open Equiv.Whole.F6Mutations (sId)
open Equiv.Whole.F6PtrMixRun (memcpyS cpArgs memcpy_lookup locE)
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A local's value is its `EvalTo` value. -/
theorem evalTo_local {F : FTab} {t : Option dtyp} {x : raw_id} {s : FusedS} {v : dvalue}
    (h : Maps.lookup x (locals s) = some v) : EvalTo F t (EXP_Ident (ID_Local x)) s v :=
  fun r _ k => VRun_atom r _ _ k s v h

/-- `x0` with head `c` and local `i` bound to `v`. -/
def atPos (x0 : VPos) (c : code dtyp) (i : raw_id) (v : dvalue) : VPos :=
  ⟨{ x0.top with code := c }, x0.callers, withLocals x0.st (Maps.add i v (locals x0.st)), x0.log⟩

theorem atPos_lookup (x0 : VPos) (c : code dtyp) (i : raw_id) (v : dvalue) :
    Maps.lookup i (locals (atPos x0 c i v).st) = some v :=
  Equiv.Sim.RMLaw.lookup_add_eq _ _ _

/-! ## `StoreOk6` -/

abbrev vId : raw_id := Name (string% "v")

/-- `store i32 %v, ptr %x, align 4`. -/
def storeCode : code dtyp :=
  [((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local vId)) (ptrT, EXP_Ident (ID_Local xId)) [al4]), [])]

/-- The stored value at `atPos x0 storeCode vId v` is `v`. -/
theorem storeSrc_val {F : FTab} {x0 : VPos} {v : dvalue} {t : dtyp} {ev : exp dtyp} {w : dvalue}
    (h : StoreSrc F (atPos x0 storeCode vId v) t ev w) : t = i32 ∧ ev = EXP_Ident (ID_Local vId) ∧ w = v := by
  obtain ⟨id, pa, anns, md, c, hc, hev⟩ := h
  simp only [atPos, storeCode, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hc
  obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -, -⟩, -⟩, -⟩ := hc
  exact ⟨rfl, rfl, Equiv.Whole.RunHypF3Reach.EvalTo.det hev (evalTo_local (atPos_lookup _ _ _ _))⟩

/-- `i32 7`. -/
def int7 : dvalue := DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 7))

/-- **Instance**: storing an integer meets `StoreOk6` (no `DVALUE_B` leaf, no pointer, no
allocation id), at every memory map and memory. -/
theorem storeOk6_int (μ : Equiv.Bridge.MemMap) (F : FTab) (x0 : VPos) (mem : Mem) :
    StoreOk6 μ F (atPos x0 storeCode vId int7) mem := by
  intro t ev w h
  obtain ⟨-, -, rfl⟩ := storeSrc_val h
  exact ⟨rfl, fun p hp => by simp [int7, Equiv.Whole.RelF3.dvPtrs] at hp,
    fun aid ha => by simp [int7, Equiv.Whole.RelF3.dvAids] at ha⟩

/-- A byte value holding byte 0 of a pointer into allocation 3. -/
def ptrByteV : dvalue := DVALUE_Base (DVALUE_B 8 (BYTE_Pointer ((Z.ofInt 4096, some [3]) : Equiv.Bridge.VPtr) 0))

/-- **Mutation**: storing a `DVALUE_B` value (a pointer byte) fails `StoreOk6`'s `noBV`
conjunct, at every memory map and memory. -/
theorem not_storeOk6_byteLeaf (μ : Equiv.Bridge.MemMap) (F : FTab) (x0 : VPos) (mem : Mem) :
    ¬ StoreOk6 μ F (atPos x0 storeCode vId ptrByteV) mem := by
  intro h
  have := (h i32 (EXP_Ident (ID_Local vId)) ptrByteV
    ⟨IVoid 0, (ptrT, EXP_Ident (ID_Local xId)), [al4], [], [], rfl,
      evalTo_local (atPos_lookup _ _ _ _)⟩).1
  cases this

/-! ## `CopyOk6` -/

/-- `call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 false)`. -/
def copyCode : code dtyp :=
  [((IVoid 2, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name memcpyS))) cpArgs [] []), [])]

/-- `%s` points at 4096 into allocation `ow`. -/
def srcV (ow : N) : dvalue := Equiv.Ops.vptr (Z.ofInt 4096, some [ow])

/-- The source pointer at `atPos x0 copyCode sId (srcV ow)` is `%s`'s. -/
theorem copySrc_val {F : FTab} {x0 : VPos} {ow : N} {sp : Equiv.Bridge.VPtr}
    (h : CopySrc F (atPos x0 copyCode sId (srcV ow)) sp) : sp = (Z.ofInt 4096, some [ow]) := by
  obtain ⟨id, dt, n, args, anns, md, c, a, hc, -, ha, ht⟩ := h
  simp only [atPos, copyCode, List.cons.injEq, Prod.mk.injEq, instr.INSTR_Call.injEq] at hc
  obtain ⟨⟨⟨-, -, rfl, -, -⟩, -⟩, -⟩ := hc
  simp only [cpArgs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  have hev : EvalTo F (some ptrT) (locE sId) (atPos x0 copyCode sId (srcV ow)).st (srcV ow) :=
    evalTo_local (atPos_lookup _ _ _ _)
  have := Equiv.Whole.GlueExamples.TauTo_ret_det (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev) ht
  simp only [Prod.mk.injEq, srcV, Equiv.Ops.vptr, dvalue.DVALUE_Base.injEq,
    dvalue_base.DVALUE_Pointer.injEq] at this
  exact this.2.symm

open Equiv.Whole.MemPtrsF6Defs (μv) in
/-- **Instance**: a copy whose source points into allocation 3, which `μv` maps, meets `CopyOk6`. -/
theorem copyOk6_mapped (F : FTab) (x0 : VPos) : CopyOk6 μv F (atPos x0 copyCode sId (srcV 3)) := by
  intro sp h
  rw [copySrc_val h]
  refine .inr ⟨3, rfl, fun hv => ?_⟩
  have h3 : μv.ι.blockOf 3 = some (1, Z.ofInt 4096) := by decide +kernel
  rw [hv.2] at h3; cases h3

open Equiv.Whole.MemPtrsF6Defs (μv) in
/-- **Mutation**: a copy whose source points into allocation 1 (`argv`'s array at the
`i32 @main(i32, ptr)` entry, Vellvm-only in `μv`) fails `CopyOk6`. -/
theorem not_copyOk6_argv (F : FTab) (x0 : VPos) : ¬ CopyOk6 μv F (atPos x0 copyCode sId (srcV 1)) := by
  intro h
  have hs : CopySrc F (atPos x0 copyCode sId (srcV 1)) (Z.ofInt 4096, some [1]) :=
    ⟨IVoid 2, _, memcpyS, cpArgs, [], [], [], _, rfl, .inl memcpy_lookup, rfl,
      Equiv.Whole.RunHypF3Reach.RunsTo.vrun
        (evalTo_local (F := F) (t := some ptrT) (atPos_lookup x0 copyCode sId (srcV 1)))⟩
  rcases h _ hs with h | ⟨aid, ha, hn⟩
  · cases h
  · cases ha
    exact hn ⟨rfl, by decide +kernel⟩

/-! ## `ArgvFrame` at `mainargs.ll` -/

open Equiv.Whole.ExamplesRunF1 (mainargsP lower_mainargs)
open Equiv.Whole.RelF1ArgcExamples (mainargsV argcDef argcDef_get argcB0 mainargs_defs_length)

/-- `x0` in a frame running `@main`'s body (`entryFrm`'s block map). -/
def inMain (x0 : VPos) : VPos := ⟨entryFrm argcDef argcB0 none, x0.callers, x0.st, x0.log⟩

theorem argvOf_argcDef : argvOf argcDef = some (Name (string% "argv")) := by decide +kernel

/-- **Instance**: at `mainargs.ll`, a position whose frame runs `@main` meets `ArgvFrame` with the
exception `%argv`, `argvOf` of `@main`. -/
theorem argvFrame_mainargs (x0 : VPos) :
    ArgvFrame mainargsP (inMain x0) (some (Name (string% "argv"))) := by
  intro i hi
  cases hi
  refine ⟨argcDef, ?_, rfl, argvOf_argcDef⟩
  rw [lower_mainargs]; exact List.mem_of_getElem? argcDef_get

/-- **Mutation**: `%argc` is no definition's `argv` parameter, so `ArgvFrame` fails with it as the
exception. -/
theorem not_argvFrame_mainargs_argc (x0 : VPos) :
    ¬ ArgvFrame mainargsP (inMain x0) (some (Name (string% "argc"))) := by
  intro h
  obtain ⟨d, hd, -, ha⟩ := h _ rfl
  have hdefs : (lower mainargsP).m_definitions = [argcDef] := by
    have hg : (lower mainargsP).m_definitions[0]? = some argcDef := by
      rw [lower_mainargs]; exact argcDef_get
    have hl : (lower mainargsP).m_definitions.length = 1 := by
      rw [lower_mainargs]; exact mainargs_defs_length
    obtain ⟨d0, hd0⟩ := List.length_eq_one_iff.1 hl
    rw [hd0] at hg ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
    rw [hg]
  rw [hdefs, List.mem_singleton] at hd
  subst hd
  rw [argvOf_argcDef] at ha
  revert ha; decide +kernel

end Equiv.Whole.MemPtrsStepF6Examples

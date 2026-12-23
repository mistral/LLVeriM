import Equiv.Sim.VIntr
import Equiv.Sim.MemIntrSite

/-!
# Vellvm's side of an F4 `malloc`/`free` call site

In F4, `call ptr @malloc(i64 n)` and `call void @free(ptr p)` are in-block code steps on Vellvm's side:
`denote_instr` raises the intrinsic event (`VRun_intr_to_event`), the runner's `intr` field runs
`handle_intrinsicM`, and `callPost` writes the result (`VRun_call_post`).

* `runMemE_intr_malloc` / `runMemE_intr_free`: `handle_intrinsicM`'s `Intr_malloc` / `Intr_free` arms
  are `handle_malloc bs 8` (returning the pointer) and `handle_free bs` (returning `NONE`).
* `VRun_malloc` / `VRun_free`: the whole instruction, from the handler's `raise_ret` to the next code.
* `VRun_malloc_ub` / `VRun_free_ub`: the handler's UB, through the runner's `IntrUbLaw`.
-/

namespace Equiv.Sim.HeapCallVRun

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr
open Equiv.Bridge (VState)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `MemIntrSite.map_monad_base` (dedupe). -/
theorem map_monad_base (bs : List dvalue_base) :
    Vellvm.Utils.ListUtil.map_monad dvalue_to_dvalue_base (bs.map .DVALUE_Base) = (pure bs : EOU _) :=
  Equiv.Sim.MemIntrSite.map_monad_base bs

theorem zip_snd (ts : List dtyp) (bs : List dvalue_base) (hl : ts.length = bs.length) :
    (ts.zip (bs.map DVALUE_Base)).map Prod.snd = bs.map DVALUE_Base := by
  rw [List.map_snd_zip]; simp [hl]

/-- `handle_intrinsicM` on `malloc` with base-value arguments is `handle_malloc bs 8`, returning the
pointer. -/
theorem runMemE_intr_malloc (t : dtyp) (f : string) (ts : List dtyp) (bs : List dvalue_base) (va)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some .Intr_malloc)
    (hl : ts.length = bs.length) (σ : VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f (ts.zip (bs.map .DVALUE_Base)) va)) σ =
      (Equiv.Ops.runMemE (handle_malloc bs 8) σ >>= fun (σ', p) =>
        .raise_ret (σ', (Sum.inr (DVALUE_Base (DVALUE_Pointer p)) : exc ⊕ dvalue))) := by
  simp only [handle_intrinsicM, zip_snd ts bs hl, map_monad_base, hf]
  rw [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.runMemE_lift]
  show Equiv.Ops.runMemE (handle_malloc bs 8 >>= fun _ => pure _) σ = _
  rw [Equiv.Ops.AllocaAux.runMemE_bind']
  rfl

/-- `handle_intrinsicM` on `free` with base-value arguments is `handle_free bs`, returning `NONE`. -/
theorem runMemE_intr_free (t : dtyp) (f : string) (ts : List dtyp) (bs : List dvalue_base) (va)
    (hf : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic f = some .Intr_free)
    (hl : ts.length = bs.length) (σ : VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic t f (ts.zip (bs.map .DVALUE_Base)) va)) σ =
      (Equiv.Ops.runMemE (handle_free bs) σ >>= fun (σ', _) =>
        .raise_ret (σ', (Sum.inr Vellvm.Semantics.Implementations.Memory.NONE : exc ⊕ dvalue))) := by
  simp only [handle_intrinsicM, zip_snd ts bs hl, map_monad_base, hf]
  rw [Equiv.Ops.AllocaAux.runMemE_bind', Equiv.Ops.runMemE_lift]
  show Equiv.Ops.runMemE (handle_free bs >>= fun _ => pure _) σ = _
  rw [Equiv.Ops.AllocaAux.runMemE_bind']
  rfl

/-- **Vellvm's `%x = call ptr @malloc(…)`** (any runner `r`): the argument base values `bs`, and
`handle_malloc bs 8` returning `(σ', p)`: the instruction goes on from `σ'` with `%x := p`. -/
theorem VRun_malloc {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_malloc)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (σ' : VState) (p) (h : Equiv.Ops.runMemE (handle_malloc bs 8) st.1 = .raise_ret (σ', p)) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (k ()) (callWrite id (DVALUE_Base (DVALUE_Pointer p)) (σ', st.2))) := by
  refine VRun_intrCall r id dt s args anns md va _ hint (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hpa hfa
    hra hmd k st _ hdvs σ' _ ?_
  rw [callArgs, runMemE_intr_malloc _ _ _ _ _ hint (by simp [hl]), h]
  rfl

/-- **Vellvm's `call void @free(ptr p)`** (any runner `r`): `handle_free bs` returning `σ'`: the
instruction goes on from `σ'`, the locals unchanged. -/
theorem VRun_free {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (σ' : VState) (u : Unit) (h : Equiv.Ops.runMemE (handle_free bs) st.1 = .raise_ret (σ', u)) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (σ', st.2)) := by
  refine VRun_intrCall r (.IVoid n) dt s args anns md va _ hint (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    hpa hfa hra hmd k st _ hdvs σ' Vellvm.Semantics.Implementations.Memory.NONE ?_
  rw [callArgs, runMemE_intr_free _ _ _ _ _ hint (by simp [hl]), h]
  rfl

/-- `VRun_free` when `handle_free` raises undefined behaviour (a runner with `IntrUbLaw`). -/
theorem VRun_free_ub {R O : Type} (r : Runner R O) (hr : IntrUbLaw r) (id : instr_id) (dt : dtyp)
    (s : string) (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (msg : string) (h : Equiv.Ops.runMemE (handle_free bs) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine VRun_intrCall_ub r hr id dt s args anns md va _ hint (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    hpa hfa k st _ hdvs msg ?_
  rw [callArgs, runMemE_intr_free _ _ _ _ _ hint (by simp [hl]), h]
  rfl

/-- `VRun_malloc` when `handle_malloc` raises undefined behaviour (a runner with `IntrUbLaw`). -/
theorem VRun_malloc_ub {R O : Type} (r : Runner R O) (hr : IntrUbLaw r) (id : instr_id) (dt : dtyp)
    (s : string) (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_malloc)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some (bs.map .DVALUE_Base))
    (msg : string) (h : Equiv.Ops.runMemE (handle_malloc bs 8) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine VRun_intrCall_ub r hr id dt s args anns md va _ hint (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    hpa hfa k st _ hdvs msg ?_
  rw [callArgs, runMemE_intr_malloc _ _ _ _ _ hint (by simp [hl]), h]
  rfl

end Equiv.Sim.HeapCallVRun

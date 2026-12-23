import Equiv.Sim.InstrF3
import LLVM2Lean.IR.Sem.RunSimp
import Equiv.Corr.GepSizeF3

/-!
# F3's `load` and `getelementptr`

The cores of `InstrF3.load_sim3'` and `InstrF3.gep_sim3'`
(`InstrF3Code.instr_sim3`'s `load`/`gep` arms dispatch here):
* the type side: an F3 memory type (`memTyD`) has `LoadLeaves` and its `TyRel` image `PsnTy`
  (`loadLeaves_of_memTyD`, `psnTy_of_memTyD`), so `Ops.load_agree_leaves` applies;
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrOkD3 opOkD3)
open Equiv.Ops (MemInv)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St instsB Who SemCfg CallTarget Term
  Byte)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.InstrF3
open Equiv.Bridge (TyRelList)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Ops (LoadLeaves LoadLeavesList PsnTy PsnTyList) in
mutual
/-- An F3 memory type's leaves are whole-byte integers. -/
theorem loadLeaves_of_memTyD : ∀ {dt : dtyp}, Equiv.Corr.memTyD dt = true → LoadLeaves dt
  | .DTYPE_Base (.DTYPE_I sz), h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
      simp only [LoadLeaves]; omega
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I sz)), h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
      simp only [LoadLeaves]; omega
  | .DTYPE_Array false _ t, h => by
      simp only [LoadLeaves]; exact loadLeaves_of_memTyD (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
  | .DTYPE_Struct false ts, h => by
      simp only [LoadLeaves]; exact loadLeavesL_of_memTyDL (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
  | .DTYPE_Base (.DTYPE_B _), h | .DTYPE_Base .DTYPE_Pointer, h | .DTYPE_Base .DTYPE_Void, h
  | .DTYPE_Base (.DTYPE_FP _), h | .DTYPE_Base .DTYPE_Metadata, h | .DTYPE_Base .DTYPE_Label, h
  | .DTYPE_Base .DTYPE_Token, h | .DTYPE_Struct true _, h => by simp [Equiv.Corr.memTyD] at h
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_B _)), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Pointer), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Void), h | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_FP _)), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Metadata), h | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Label), h
  | .DTYPE_Array true _ (.DTYPE_Base .DTYPE_Token), h | .DTYPE_Array true _ (.DTYPE_Struct _ _), h
  | .DTYPE_Array true _ (.DTYPE_Array _ _ _), h => by simp [Equiv.Corr.memTyD] at h
theorem loadLeavesL_of_memTyDL : ∀ {dts : List dtyp}, Equiv.Corr.memTyDL dts = true → LoadLeavesList dts
  | [], _ => trivial
  | _ :: _, h => by
      simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at h
      exact ⟨loadLeaves_of_memTyD h.1, loadLeavesL_of_memTyDL h.2⟩
end

open Equiv.Ops (PsnTy PsnTyList) in
mutual
/-- An F3 memory type's `TyRel` image has no byte type and only byte-sized vector elements. -/
theorem psnTy_of_memTyD : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → Equiv.Corr.memTyD dt = true →
    PsnTy t
  | _, _, .int sz, h => by
      have := Equiv.Ops.LayoutMemTy.bw_cases (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
      simp only [PsnTy]; omega
  | _, _, .vec _ _ _ he, h => by
      cases he with
      | int sz =>
        have := Equiv.Ops.LayoutMemTy.bw_cases (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
        simp only [PsnTy, LLVM2Lean.IR.Ty.bits, LLVM2Lean.IR.Ty.layout]; omega
      | _ => simp [Equiv.Corr.memTyD] at h
  | _, _, .arr _ _ _ he, h => by
      simp only [PsnTy]; exact psnTy_of_memTyD he (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
  | _, _, .struct p _ _ hs, h => by
      cases p
      · simp only [PsnTy]; exact psnTyL_of_memTyDL hs (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at h; first | exact h | exact h.2)
      · simp [Equiv.Corr.memTyD] at h
  | _, _, .byte _, h | _, _, .ptr, h | _, _, .void, h | _, _, .fp _ _ _, h => by
      simp [Equiv.Corr.memTyD] at h
theorem psnTyL_of_memTyDL : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    Equiv.Corr.memTyDL dts = true → PsnTyList ts
  | _, _, .nil, _ => trivial
  | _, _, .cons h hs, hd => by
      simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at hd
      exact ⟨psnTy_of_memTyD h hd.1, psnTyL_of_memTyDL hs hd.2⟩
end


/-! ## Vellvm's `load` step -/


theorem load_eq (t : dtyp) (a : dvalue) : (load t a : CFGtop dvalue) = Vis (memE (Load t a)) Ret := rfl

theorem apply_value_attrs_nil (msg : string) (dt : dtyp) (v : dvalue) :
    Vellvm.Semantics.Attributes.apply_value_attrs [] msg dt v = raise_ret v := by
  simp only [Vellvm.Semantics.Attributes.apply_value_attrs, Vellvm.Semantics.Attributes.value_attrs_poison,
    Vellvm.Semantics.Attributes.value_attr_nofpclass, Vellvm.Semantics.Attributes.value_attr_range,
    Vellvm.Semantics.Attributes.value_attr_align, Vellvm.Semantics.Attributes.value_attr_nonnull,
    Vellvm.Utils.ListUtil.find_option, List.any_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> split <;> simp_all <;> split <;> rfl

/-- Vellvm's message for a misaligned `load` at the metadata `md`. -/
def loadAlignMsg (md : List (metadata dtyp)) : string :=
  set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++
    string% ": Load with overestimated alignment."

theorem denote_instr_load (id : raw_id) (dt du : dtyp) (e : exp dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option _) (hmd : Equiv.Corr.loadMdNone md = true) :
    denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va =
      ITree.bind (denote_exp' (some du) e) (fun a =>
        ITree.bind (EOU_to_itree (Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md))) (fun _ =>
        ITree.bind (load dt a) (fun v => ITree.bind (lwrite id v) (fun _ => Ret ())))) := by
  simp only [Equiv.Corr.loadMdNone, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at hmd
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmd
  simp only [denote_instr, ITree.bind_eq, h1, h2]
  congr 1; funext a; congr 1; funext _; congr 1; funext v
  simp only [Vellvm.Semantics.Attributes.value_metadata_range, apply_value_attrs_nil, EOU_to_itree,
    ITree.pure_eq, bind_ret_l, Vellvm.Semantics.Attributes.assert_load_dereferenceable, h3]
  exact (bind_ret_r _).symm

/-- Vellvm's `load` step, its address an F3 atom `a`, the alignment check passed, the handler
returning `v` at `σ'`. -/
theorem VRun_load_ok {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a v : dvalue) (σ' : state)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : atomVal3 (locals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (hm : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = Ret (σ', v)) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (r.run (k ()) (withLocals (σ', s.2) (Maps.add id v (locals s)))) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ret, bind_bind, load_eq, bind_vis]
  refine (r.mem _ _ s σ' v hm).trans ?_
  rw [bind_ret_l, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ _).trans (.of_eq ?_)
  simp only [bind_ret_l]; rfl

theorem VRun_load_misaligned {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (msg : string)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : atomVal3 (locals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ub]; exact .refl _

theorem VRun_load_ub {R O : Type} (r : Runner R O) (id : raw_id) (dt du : dtyp) (e : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (msg : string)
    (hmd : Equiv.Corr.loadMdNone md = true) (ha : atomVal3 (locals s) (some du) e = some a)
    (hal : Vellvm.Semantics.Attributes.assert_alignment a anns (loadAlignMsg md) = raise_ret ())
    (hm : memM_interp (E := MCFGEbot) (handle_memoryM (Load dt a)) s.1 = raiseUB msg) (hU : MemUbLaw r) :
    TauTo (r.run (ITree.bind (denote_instr ((IId id, INSTR_Load dt (du, e) anns), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_load id dt du e anns md va hmd, bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans ?_
  rw [hal, bind_bind, VRun_EOU_ret, bind_bind, load_eq, bind_vis]
  exact hU _ _ s msg hm

/-! ## LLVM2Lean's `load` step -/

section LStep
open LLVM2Lean.IR
variable [Who]

theorem run_checkLoad_free (ρ : Env) (t : Ty) (p : Opd) (a : Nat) (o : Orc) (s : St)
    (hA : s.accessFree = true) :
    (checkInstEffect ρ (.load t p a false {} none {}) : M _).run o s = .ret [] (.ok ([], none), s) := by
  simp only [checkInstEffect]
  rw [run_bind_ret (run_get o s)]
  simp [hA]

omit [Who] in
/-- **A load that `loadU` refuses, `loadUB` refuses the same way**: `loadUB` runs `loadU`'s checks
first and adds only the address-capture refusal after them (`Mem.loadUB`, v0.3.1
`IR/Memory/Mem.lean:1368-1376`). -/
theorem loadUB_of_loadU_error {m : Mem} {bar : List (Nat × Nat)} {t : Ty} {p : PPtr} {a : Nat}
    {e : Outcome} (h : m.loadU t p a = .error e) : m.loadUB bar t p a = .error e := by
  revert h
  unfold Mem.loadUB Mem.loadU
  cases Mem.deref p t.storeSize a with
  | error e' => exact id
  | ok q =>
    cases t.storable <;> simp only [Bind.bind, Except.bind] <;> try exact id
    cases m.check q t.storeSize a .read with
    | error e' => exact id
    | ok k =>
      simp only
      cases Fixed.loadRefusal m.fixedOf t (m.bytesOf k q t.storeSize) with
      | some e' => exact id
      | none => simp [pure, Except.pure]

omit [Who] in
/-- **The load step at a state where it reads no barred address** (`IntReadOK`): `loadU`. -/
theorem run_loadStep (t : Ty) (q : PPtr) (a : Nat) (o : Orc) (s : St) (hR : IntReadOK s t q a) :
    (loadStep t q a).run o s = .ret [] (s.mem.loadU t q a, s) := by
  unfold loadStep
  split
  · rw [M.run_get_bind, run_memRead, hR]
  · rw [run_memRead]

omit [Who] in
/-- **The load step where `loadU` fails**: the same error, whatever `addrBarSet` is. -/
theorem run_loadStep_error (t : Ty) (q : PPtr) (a : Nat) (o : Orc) (s : St) (e : Outcome)
    (h : s.mem.loadU t q a = .error e) :
    (loadStep t q a).run o s = .ret [] (.error e, s) := by
  unfold loadStep
  split
  · rw [M.run_get_bind, run_memRead, loadUB_of_loadU_error h]
  · rw [run_memRead, h]

omit [Who] in
/-- **A read of bytes that hold no pointer fragment reads no barred address** (`IntReadOK` from
`Own.loadAddrBarred_of_unbarred`): F3's stack bytes (`MemF3.nofrag`). -/
theorem intReadOK_of_noFrag {s : St} {t : Ty} {q : Ptr} {a : Nat}
    (hnf : ∀ p i as, Byte.frag p i as ∉ s.mem.readBytes q.blk q.off.toNat t.storeSize) :
    IntReadOK s t (.val q) a :=
  IntReadOK.of_unbarred fun r k hd _ => by
    cases hd
    refine Own.loadAddrBarred_of_unbarred _ _ fun b hb => ?_
    cases b with
    | frag p i as => exact absurd hb (Equiv.Ops.frag_not_mem_bytesOf _ k q _ hnf p i as)
    | bits => rfl
    | unspec => rfl

/-- **`load`'s step** (v0.3.1 `Sem/Inst.lean:650-657`): the resolved pointer, then `loadStep`
(`Spec/Inst.lean:1139`: `Mem.loadUB` at the step's `addrBarSet` where the type reads address bits,
otherwise `Mem.loadU`), then the value metadata. -/
theorem exec_load_eq (ρ : Env) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (fp : FpCfg)
    (hp : (p.eval ρ : M Val) = pure (.ptr (.val q))) :
    (Inst.exec ρ (.load t p a false {} none {}) [] fp : M Val) =
      (do let v ← loadStep t (.val q) (alignOr t a); ValMd.apply {} v) := by
  cases h : t.readsAddrBits <;>
    simp [Inst.exec, hp, Val.asPtr, PPtr.resolveR, LHeap.access, loadStep, h]

theorem blockStep_load (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : Orc) (s : St)
    (hA : s.accessFree = true) (hp : (p.eval ρ : M Val) = pure (.ptr (.val q))) (v : Val)
    (hR : IntReadOK s t (.val q) (alignOr t a))
    (hv : s.mem.loadU t (.val q) (alignOr t a) = .ok v) (hmd : (ValMd.apply {} v : M Val) = pure v) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      (blockStep (instsB cfg m call f fn lb tm (ρ.push v) rest)).run o s := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq ρ t p a q cfg.fp hp, bind_assoc, run_bind_ret (by rw [run_loadStep _ _ _ o s hR, hv]), run_bind_ret (by rw [hmd]; rfl)]
  simp [poisonInits, nosyncLate, Inst.syncAtomic?]

theorem blockStep_load_err (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (q : Ptr) (o : Orc) (s : St)
    (hA : s.accessFree = true) (hp : (p.eval ρ : M Val) = pure (.ptr (.val q))) (e : Outcome)
    (hv : s.mem.loadU t (.val q) (alignOr t a) = .error e) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_eq ρ t p a q cfg.fp hp, bind_assoc]
  exact FVM.SemM.run_bind_error (run_loadStep_error _ _ _ o s e hv)

theorem applyLeaf_empty (v : Val) (hv : ∀ q, v ≠ .ptr q) : (ValMd.applyLeaf {} v : M Val) = pure v := by
  cases v with
  | ptr q => exact absurd rfl (hv q)
  | int w x => cases x <;> rfl
  | _ => rfl

/-- A value's top level and vector lanes hold no pointer. -/
def NoPtrTop : Val → Prop
  | .ptr _ => False
  | .vec vs => ∀ w ∈ vs, ∀ q, w ≠ .ptr q
  | _ => True

theorem apply_empty (v : Val) (hv : NoPtrTop v) : (ValMd.apply {} v : M Val) = pure v := by
  unfold ValMd.apply
  simp only [Val.noFPClass_none]
  cases v with
  | ptr q => exact hv.elim
  | vec vs =>
    have : (vs.mapM (ValMd.applyLeaf {}) : M (List Val)) = pure vs := by
      have h : ∀ w ∈ vs, (ValMd.applyLeaf {} w : M Val) = pure w := fun w hw => applyLeaf_empty w (hv w hw)
      clear hv
      induction vs with
      | nil => rfl
      | cons w ws ih =>
        rw [List.mapM_cons, h w (by simp), ih (fun x hx => h x (by simp [hx]))]
        simp
    simp [this]
  | int w x => cases x <;> simp [ValMd.applyLeaf]
  | _ => simp [ValMd.applyLeaf]

end LStep

/-! ## The memory core -/

/-- `layAgree_ofS`' first half (`InstrF3.layAgree_ofS`). -/
theorem layAgree_of {dt : dtyp} {t : LLVM2Lean.IR.Ty} (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true)
    (hs : t.sized = true) : Equiv.Ops.LayoutAgree dt t :=
  (layAgree_ofS ht hd hs).1

/-- **The core of F3's `load`**: through a live stack pointer, an access `BlockExcused` does not
excuse is `load_agree_leaves`' strict agreement (states unchanged, values `ValRel`). -/
theorem load_core3 {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta} {al : Nat}
    (hM : MemF3 μ σ m) (ht : TyRel dt t) (hd : Equiv.Corr.memTyD dt = true) (hs : t.sized = true)
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : m.meta? b = some k) (hst : k.kind = .stack)
    (hpad : ∀ o, μ.pad b o = false)
    (hx : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat al false) :
    Equiv.Ops.MemResultRel.Strict (fun (s', v) (w, m') => s' = σ ∧ m' = m ∧ Equiv.Bridge.ValRel μ.ι dt v w)
      (Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ)
      ((LLVM2Lean.IR.Mem.loadU m t (.val (Equiv.Ops.blockPtr b addr base)) al).map (·, m)) := by
  obtain ⟨hle, hstor⟩ := layEq_of ht hd hs
  rw [hle.1] at hx
  obtain ⟨hoff, hpos, hacc⟩ := accessOk_of_not_blockExcused hk hx
  refine Equiv.Ops.load_agree_leaves μ σ m hM.inv.rel dt t (layAgree_of ht hd hs)
    (loadLeaves_of_memTyD hd) (psnTy_of_memTyD ht hd) hstor hpos addr aid b base hι hoff al hacc
    (fun _ _ => hpad _) ?_
  intro p i as hm
  simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
  obtain ⟨j, -, hj⟩ := hm
  exact hM.nofrag b k hk hst _ p i as hj

/-- Vellvm's `Read_byte` at an address with no byte raises UB, whatever the provenance. -/
theorem read_byte_none_ub (s : VState) (a : Z) (pr)
    (h : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory a = none) :
    ∃ e, Equiv.Ops.runMemE (Read_byte (a, pr)) s = .raise_ub e := by
  simp only [read_byte_raw_mem] at h
  simp [Read_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, h,
    Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
    Vellvm.Semantics.Interfaces.Memory.state_get_memory,
    Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]

/-- **Vellvm's load through `null` is UB** when no byte sits at address 0 (`MemInv`'s `vab.zero`)
and the type has a positive store size. -/
theorem load_null_ub (dt : dtyp) (σ : VState)
    (hz : read_byte_raw_mem σ.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none)
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat) :
    ∃ e, Equiv.Ops.runMemE (handle_memoryM (Load dt
      (DVALUE_Base (DVALUE_Pointer Vellvm.Semantics.Interfaces.Pointer.null)))) σ = .raise_ub e := by
  obtain ⟨k, hk⟩ : ∃ k, (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  simp only [handle_memoryM, read_dvalue, read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
    Equiv.Ops.runMemE_lift]
  rw [show Vellvm.Semantics.Interfaces.Pointer.null = ((Z.ofInt 0 : Z), (some [] : Option (List N))) from rfl, Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq]
  have hk' : (Vellvm.Semantics.Implementations.Sizeof.SizeofV.2 dt).toNat = k + 1 := hk
  rw [hk', List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := read_byte_none_ub σ (Z.ofInt ((Z.ofInt 0).toInt + ((0:Nat):Int))) (some [])
    (by rw [show ((0:Nat):Int) = 0 from rfl, Int.add_zero, Equiv.Bridge.Num.Z_ofInt_toInt]; exact hz)
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  show (do let x ← Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (read_byte _) _) σ; _) = _
  rw [Equiv.Ops.runMemE_bind]
  show (do let x ← (do let y ← Equiv.Ops.runMemE (Read_byte _) σ; _); _) = _
  rw [he]; rfl

/-- Vellvm's `Read_byte` through a pointer with empty provenance raises UB (delta 6): an absent
byte is UB, and every present byte has some allocation id (`MemRel.bytesV_aid`), which `some []`
may not access. -/
theorem read_byte_noprov_ub (s : VState) (a : Z) {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hrel : Equiv.Bridge.MemRel μ s m) :
    ∃ e, Equiv.Ops.runMemE (Read_byte (a, some [])) s = .raise_ub e := by
  cases h : read_byte_raw_mem s.state_memory_stack.Memory_stack_memory a with
  | none => exact read_byte_none_ub s a (some []) h
  | some p =>
    obtain ⟨mb, aid'⟩ := p
    obtain ⟨aid, rfl⟩ := hrel.bytesV_aid h
    simp only [read_byte_raw_mem] at h
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, h,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Provenance.access_allowed,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    exact ⟨_, rfl⟩

/-- **Vellvm's load through a pointer with empty provenance is UB** (delta 6: `null`, or a
`getelementptr` off it), for a type with a positive store size (`read_byte_noprov_ub`). -/
theorem load_noprov_ub (dt : dtyp) (σ : VState) (addr : Z) {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hrel : Equiv.Bridge.MemRel μ σ m)
    (hn : 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat) :
    ∃ e, Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [])))) σ = .raise_ub e := by
  obtain ⟨k, hk⟩ : ∃ k, (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  simp only [handle_memoryM, read_dvalue, read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
    Equiv.Ops.runMemE_lift]
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq]
  have hk' : (Vellvm.Semantics.Implementations.Sizeof.SizeofV.2 dt).toNat = k + 1 := hk
  rw [hk', List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := read_byte_noprov_ub σ (Z.ofInt (addr.toInt + ((0:Nat):Int))) hrel
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  show (do let x ← Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (read_byte _) _) σ; _) = _
  rw [Equiv.Ops.runMemE_bind]
  show (do let x ← (do let y ← Equiv.Ops.runMemE (Read_byte _) σ; _); _) = _
  rw [he]; rfl

/-! ### Small load facts: no `oom` on a storable load, alignment checks -/

section LS
open LLVM2Lean.IR

theorem check_ne_oom (m : Mem) (q : Ptr) (n al : Nat) (acc : Mem.Access) :
    m.check q n al acc ≠ .error .oom := by
  intro h
  unfold Mem.check Mem.checkZero Mem.zeroRefusal at h
  repeat' split at h
  all_goals simp [Mem.ub, Mem.hiddenRead, Mem.reusedRead, Mem.zeroSizeAccess, Except.map] at h

theorem loadU_val_ne_oom (m : Mem) (t : Ty) (q : Ptr) (al : Nat) (hst : t.storable = true) :
    m.loadU t (.val q) al ≠ .error .oom := by
  rw [Equiv.Ops.loadU_val _ _ _ _ hst]
  intro h
  cases hc : m.check q t.storeSize al .read with
  | error e => rw [hc] at h; cases h; exact check_ne_oom m q _ _ _ hc
  | ok k =>
    rw [hc] at h
    simp only [Except.bind] at h
    split at h
    · cases h; rename_i hr; simp only [Fixed.loadRefusal] at hr; repeat' split at hr
      all_goals simp [Mem.unspecRead, Mem.addrRead] at hr
    · cases h

end LS

mutual
/-- LLVM2Lean's poison value of a type has no provenance-free pointer (`valNoprov`). -/
theorem fill_noprov (i : (w : Nat) → LLVM2Lean.IR.PVal w) : ∀ t : LLVM2Lean.IR.Ty,
    Equiv.Whole.RelF3.valNoprov (LLVM2Lean.IR.Val.fill ⟨i, .poison⟩ t) = false
  | .void => rfl
  | .int _ => rfl
  | .byte _ => rfl
  | .fp _ => rfl
  | .ptr _ => rfl
  | .vec n t => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprov i t, ih]
  | .arr n t => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprov i t, ih]
  | .struct _ ts => by
    simp only [LLVM2Lean.IR.Val.fill, Equiv.Whole.RelF3.valNoprov]; exact fillList_noprov i ts
theorem fillList_noprov (i : (w : Nat) → LLVM2Lean.IR.PVal w) : ∀ ts : List LLVM2Lean.IR.Ty,
    Equiv.Whole.RelF3.valNoprov.valNoprovL (LLVM2Lean.IR.Val.fillList ⟨i, .poison⟩ ts) = false
  | [] => rfl
  | t :: ts => by
    simp only [LLVM2Lean.IR.Val.fillList, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprov i t, fillList_noprov i ts,
      Bool.false_or]
end

mutual
/-- **A value at a memory type has no provenance-free pointer** (delta 6; `memTyD` has no `ptr`):
the loaded value of an F3 `load` keeps `LocalsLive.NoNoprov`. -/
theorem valNoprov_of_memTyD {ι : PtrMap} : ∀ {dt : dtyp} {v : dvalue} {w : Val}, ValRel ι dt v w →
    Equiv.Corr.memTyD dt = true → Equiv.Whole.RelF3.valNoprov w = false
  | _, _, _, .int .., _ => rfl
  | _, _, _, .float .., _ => rfl
  | _, _, _, .double .., _ => rfl
  | _, _, _, .ptr .., hd => by simp [Equiv.Corr.memTyD] at hd
  | _, _, _, .none, _ => rfl
  | _, _, _, .poison _ t _, _ => fill_noprov _ t
  | _, _, _, .struct pk _ _ _ hf, hd => by
    cases pk
    · simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at hd
      simp only [Equiv.Whole.RelF3.valNoprov]; exact valNoprovL_of_fields hf hd.2
    · simp [Equiv.Corr.memTyD] at hd
  | _, _, _, .arr _ _ _ _ _ _ _ he, hd => by
    simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at hd
    simp only [Equiv.Whole.RelF3.valNoprov]; exact valNoprovL_of_elts he hd.2
  | _, _, _, .vec _ dt _ _ _ _ _ he, hd => by
    simp only [Equiv.Whole.RelF3.valNoprov]
    refine valNoprovL_of_elts he ?_
    match dt, hd with
    | .DTYPE_Base (.DTYPE_I sz), hd => simp [Equiv.Corr.memTyD] at hd ⊢; first | exact hd.2 | exact hd
theorem valNoprovL_of_fields {ι : PtrMap} : ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelFields ι dts vs ws → Equiv.Corr.memTyDL dts = true →
    Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons hv hr, hd => by
    simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at hd
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, valNoprov_of_memTyD hv hd.1,
      valNoprovL_of_fields hr hd.2, Bool.false_or]
theorem valNoprovL_of_elts {ι : PtrMap} : ∀ {dt : dtyp} {vs : List dvalue} {ws : List Val},
    Equiv.Bridge.ValRelElts ι dt vs ws → Equiv.Corr.memTyD dt = true →
    Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons hv hr, hd => by
    simp only [Equiv.Whole.RelF3.valNoprov.valNoprovL, valNoprov_of_memTyD hv hd,
      valNoprovL_of_elts hr hd, Bool.false_or]
end

/-! ## `load_sim3`'s pieces: a poison or null address, the excused case -/

section LS2
open LLVM2Lean.IR

theorem memM_interp_ub_of {X : Type} (mm : memM X) (σ : VState) (msg : string)
    (h : Equiv.Ops.runMemE mm σ = .raise_ub msg) :
    memM_interp (E := MCFGEbot) mm σ = raiseUB msg := by
  rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl

theorem load_nonptr_ub (dt : dtyp) (a : dvalue) (σ : VState)
    (h : ∀ p, a ≠ DVALUE_Base (DVALUE_Pointer p)) :
    ∃ e, Equiv.Ops.runMemE (handle_memoryM (Load dt a)) σ = .raise_ub e := by
  cases a with
  | DVALUE_Base b =>
    cases b
    case DVALUE_Pointer p => exact absurd rfl (h p)
    all_goals exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

variable [Who]

/-- A pointer that `resolveR` leaves alone and `deref` rejects as UB: poison, or address 0 without
provenance. -/
def BadPtr (w : PPtr) : Prop := w = .poison ∨ ∃ res sole, w = .noprov 0 res sole

theorem exec_load_bad (ρ : Env) (t : Ty) (p : Opd) (a : Nat) (w : PPtr) (fp : FpCfg)
    (hp : (p.eval ρ : M Val) = pure (.ptr w)) (hw : BadPtr w) :
    (Inst.exec ρ (.load t p a false {} none {}) [] fp : M Val) =
      (do let v ← loadStep t w (alignOr t a); ValMd.apply {} v) := by
  rcases hw with rfl | ⟨res, sole, rfl⟩
  · cases h : t.readsAddrBits <;>
      simp [Inst.exec, hp, Val.asPtr, PPtr.resolveR, LHeap.access, loadStep, h]
  · cases res <;> cases h : t.readsAddrBits <;>
      simp [Inst.exec, hp, Val.asPtr, PPtr.resolveR, LHeap.access, Mem.noprovAccess, loadStep, h]

omit [Who] in
theorem loadU_bad (m : Mem) (t : Ty) (w : PPtr) (al : Nat) (hw : BadPtr w) :
    ∃ why, m.loadU t w al = .error (.ub why) := by
  rcases hw with rfl | ⟨res, sole, rfl⟩
  · exact ⟨_, by simp [Mem.loadU, Mem.deref]; rfl⟩
  · exact ⟨_, by simp [Mem.loadU, Mem.deref, Mem.noprovAccess]; rfl⟩

theorem blockStep_load_bad (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (t : Ty) (p : Opd) (a : Nat) (w : PPtr) (o : Orc)
    (s : St) (hA : s.accessFree = true) (hp : (p.eval ρ : M Val) = pure (.ptr w)) (hw : BadPtr w)
    (e : Outcome) (hv : s.mem.loadU t w (alignOr t a) = .error e) :
    (blockStep (instsB cfg m call f fn lb tm ρ (.load t p a false {} none {} :: rest))).run o s =
      .ret [] (.error e, s) := by
  simp only [instsB, stepI, execMemK, FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_checkLoad_free ρ t p a o s hA)]
  dsimp only
  rw [exec_tgt_load, exec_load_bad ρ t p a w cfg.fp hp hw, bind_assoc]
  exact FVM.SemM.run_bind_error (run_loadStep_error _ _ _ o s e hv)

omit [Who] in
theorem loadU_null (m : Mem) (t : Ty) (al : Nat) (hst : t.storable = true) :
    ∃ why, m.loadU t (.val Ptr.null) al = .error (.ub why) := by
  rw [Equiv.Ops.loadU_val _ _ _ _ hst]
  exact ⟨_, by simp [Mem.check, Ptr.null]; rfl⟩

omit [Who] in
/-- LLVM2Lean's load through block 0 (its null block), at any offset, is UB. -/
theorem loadU_blk0 (m : Mem) (t : Ty) (a : BitVec 64) (al : Nat) (hst : t.storable = true) :
    ∃ why, m.loadU t (.val ⟨0, a, []⟩) al = .error (.ub why) := by
  rw [Equiv.Ops.loadU_val _ _ _ _ hst]
  exact ⟨_, by simp [Mem.check]; rfl⟩

omit [Who] in
theorem not_ptr_of_int {ι : PtrMap} {sz : positive} {v : dvalue} {w : Val}
    (hv : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w) : ∀ q, w ≠ .ptr q := by
  cases hv with
  | int => intro q h; cases h
  | poison _ t htt =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htt
    subst htt; intro q h; cases h

omit [Who] in
theorem not_ptr_elts {ι : PtrMap} {sz : positive} :
    ∀ {vs : List dvalue} {ws : List Val}, Equiv.Bridge.ValRelElts ι (.DTYPE_Base (.DTYPE_I sz)) vs ws →
      ∀ w ∈ ws, ∀ q, w ≠ .ptr q
  | _, _, .nil _ => by simp
  | _, _, .cons hv hr => by
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact not_ptr_of_int hv
    · exact not_ptr_elts hr w hw

omit [Who] in
theorem noPtrTop_of {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val} (hv : ValRel ι dt v w)
    (hd : Equiv.Corr.memTyD dt = true) : NoPtrTop w := by
  cases hv with
  | int => trivial
  | float => simp [Equiv.Corr.memTyD] at hd
  | double => simp [Equiv.Corr.memTyD] at hd
  | ptr => simp [Equiv.Corr.memTyD] at hd
  | none => simp [Equiv.Corr.memTyD] at hd
  | struct => trivial
  | arr => trivial
  | poison dt t htt =>
    match dt, hd, htt with
    | .DTYPE_Base (.DTYPE_I _), _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at htt; subst htt; trivial
    | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)), _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_some, Option.some.injEq] at htt; subst htt
      simp [LLVM2Lean.IR.Val.poisonOf, LLVM2Lean.IR.Val.fill, NoPtrTop]
    | .DTYPE_Array false n dt', _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
      obtain ⟨t', -, rfl⟩ := htt; trivial
    | .DTYPE_Struct false ts, _, htt =>
      simp only [Equiv.Bridge.toTy?, Option.map_eq_some_iff] at htt
      obtain ⟨t', -, rfl⟩ := htt; trivial
  | vec n dt t vs ws ht hl he =>
    cases dt with
    | DTYPE_Base b =>
      cases b <;> simp [Equiv.Corr.memTyD] at hd
      exact not_ptr_elts he
    | _ => simp [Equiv.Corr.memTyD] at hd

omit [Who] in
theorem memTyDL_mem {ts : List dtyp} {t : dtyp} (h : Equiv.Corr.memTyDL ts = true) (ht : t ∈ ts) :
    Equiv.Corr.memTyD t = true := by
  induction ts with
  | nil => cases ht
  | cons t0 ts ih =>
    simp only [Equiv.Corr.memTyDL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1
    · exact ih h.2 ht

omit [Who] in
theorem fields_mem {ι : PtrMap} {v : dvalue} :
    ∀ {dts : List dtyp} {vs : List dvalue} {ws : List Val}, Equiv.Bridge.ValRelFields ι dts vs ws →
      v ∈ vs → ∃ dt w, dt ∈ dts ∧ ValRel ι dt v w
  | _, _, _, .nil => by simp
  | _, _, _, .cons hv hr => by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, _, List.mem_cons_self .., hv⟩
    · obtain ⟨dt, w, hd, hw⟩ := fields_mem hr hm
      exact ⟨dt, w, List.mem_cons_of_mem _ hd, hw⟩

omit [Who] in
theorem elts_mem {ι : PtrMap} {v : dvalue} {dt : dtyp} :
    ∀ {vs : List dvalue} {ws : List Val}, Equiv.Bridge.ValRelElts ι dt vs ws →
      v ∈ vs → ∃ w, ValRel ι dt v w
  | _, _, .nil _ => by simp
  | _, _, .cons hv hr => by
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, hv⟩
    · exact elts_mem hr hm

omit [Who] in
/-- **A value at a memory type has no pointer leaf** (`memTyD` has no `ptr`): the loaded value of
an F3 `load` keeps `LocalsLive` (delta 5). -/
theorem noPtrIn_of {ι : PtrMap} {p : Equiv.Bridge.VPtr} {v : dvalue} (hp : PtrIn p v) :
    ∀ {dt : dtyp} {w : Val}, ValRel ι dt v w → Equiv.Corr.memTyD dt = true → False := by
  induction hp with
  | base => intro dt w hv hd; cases hv; simp [Equiv.Corr.memTyD] at hd
  | @struct pk fs v0 hm _ ih =>
    intro dt w hv hd
    cases hv with
    | struct _ dts vs ws hf =>
      revert hd; cases pk <;> intro hd
      · simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at hd
        obtain ⟨dt', w', hd', hv'⟩ := fields_mem hf hm
        exact ih hv' (memTyDL_mem hd.2 hd')
      · simp [Equiv.Corr.memTyD] at hd
  | array hm _ ih =>
    intro dt w hv hd
    cases hv with
    | arr n dt' t vs ws _ _ he =>
      simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at hd
      obtain ⟨w', hv'⟩ := elts_mem he hm
      exact ih hv' hd.2
    | vec n dt' t vs ws _ _ he =>
      obtain ⟨w', hv'⟩ := elts_mem he hm
      match dt', hd, hv' with
      | .DTYPE_Base (.DTYPE_I sz), hd, hv' =>
        exact ih hv' (by simp only [Equiv.Corr.memTyD, Bool.and_eq_true] at hd ⊢; first | exact hd | exact hd.2)

end LS2

section GV
open Vellvm.Semantics.Operations.Gep (eval_gep)
open Vellvm.Utils.ListUtil (map_monad)

/-- Vellvm's `getelementptr` expression: the base, then the indices, then `eval_gep`. -/
theorem denote_exp'_gep (fl : gep_flags) (dt dt2 : dtyp) (e : exp dtyp) (idxs : List (dtyp × exp dtyp)) :
    denote_exp' none (OP_GetElementPtr fl dt (dt2, e) idxs) =
      ITree.bind (denote_exp' (some dt2) e) (fun vp =>
        ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) idxs) (fun vs =>
          EOU_to_itree (eval_gep fl dt vp vs))) := by
  rw [← Equiv.Sim.InstrF2.withCall_map_monad]
  simp only [denote_exp', denote_exp, ITree.bind_eq, withCall_bind, withCall_EOU]

theorem VRun_atom3L {R O : Type} (r : Runner R O) (es : List (dtyp × exp dtyp)) (k : List dvalue → CFGtop R)
    (s : FusedS) (vs : List dvalue) (h : es.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) = some vs) :
    TauTo (r.run (ITree.bind (map_monad (fun te => denote_exp' (some te.1) te.2) es) k) s) (r.run (k vs) s) := by
  induction es generalizing vs k with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    simp only [map_monad, ITree.pure_eq, bind_ret_l]; exact .refl _
  | cons te es ih =>
    obtain ⟨t, x⟩ := te
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    rcases hv : atomVal3 (locals s) (some t) x with _ | v <;> rw [hv] at h
    · cases h
    rcases hvs : es.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) with _ | vs' <;>
      simp only [hvs, Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    simp only [map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind]
    refine (VRun_atom3 r _ x _ s v hv).trans ?_
    refine (ih _ vs' hvs).trans (.of_eq ?_)
    rw [bind_ret_l]


theorem VRun_gep_ok {R O : Type} (r : Runner R O) (x : raw_id) (fl : gep_flags) (dt : dtyp) (e : exp dtyp)
    (idxs : List (dtyp × exp dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a v : dvalue) (vs : List dvalue)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) = some vs)
    (hg : eval_gep fl dt a vs = raise_ret v) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va) k) s)
      (r.run (k ()) (withLocals s (Maps.add x v (locals s)))) := by
  rw [denote_instr_op, denote_exp'_gep, bind_bind, bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans ?_
  rw [bind_bind]
  refine (VRun_atom3L r idxs _ s vs hvs).trans ?_
  rw [hg, VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem VRun_gep_ub {R O : Type} (r : Runner R O) (x : raw_id) (fl : gep_flags) (dt : dtyp) (e : exp dtyp)
    (idxs : List (dtyp × exp dtyp)) (md : List (metadata dtyp)) (va : Option _) (k : Unit → CFGtop R)
    (s : FusedS) (a : dvalue) (vs : List dvalue) (msg : string)
    (ha : atomVal3 (locals s) (some (.DTYPE_Base .DTYPE_Pointer)) e = some a)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 (locals s) (some t) x) = some vs)
    (hg : eval_gep fl dt a vs = raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((IId x, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va) k) s)
      (raiseUB msg) := by
  rw [denote_instr_op, denote_exp'_gep, bind_bind, bind_bind]
  refine (VRun_atom3 r _ e _ s a ha).trans ?_
  rw [bind_bind]
  refine (VRun_atom3L r idxs _ s vs hvs).trans ?_
  rw [hg, VRun_EOU_ub]; exact .refl _

end GV

section GS
/-! ### LLVM2Lean side of `gep`: `gep` is inert (no event, state kept), so `blockStep` of a
`gep` instruction is the pure `runMG` result (`blockStep_gep`); the index operands (`gep_idxs3`). -/
open LLVM2Lean.IR
open Equiv.Bridge (PtrMap TyRel ValRel)

/-- `x` runs with no event and keeps the state. -/
structure Inert {α : Type} (x : M α) : Prop where
  run : ∀ o s, ∃ r, x.run o s = .ret [] (r, s)

theorem Inert.pure' {α : Type} (a : α) : Inert (pure a : M α) := ⟨fun _ _ => ⟨_, rfl⟩⟩
theorem Inert.throw' {α : Type} (e : Outcome) : Inert (throw e : M α) := ⟨fun _ _ => ⟨_, rfl⟩⟩
theorem Inert.bind' {α β : Type} {x : M α} {f : α → M β} (hx : Inert x) (hf : ∀ a, Inert (f a)) :
    Inert (x >>= f) := ⟨fun o s => by
  obtain ⟨r, hr⟩ := hx.run o s
  rw [FVM.SemM.run_bind, hr]
  cases r with
  | ok a => obtain ⟨r', hr'⟩ := (hf a).run o s; exact ⟨r', by simp [FVM.T.ret_bind, hr']⟩
  | error e => exact ⟨.error e, by simp [FVM.T.ret_bind]⟩⟩

instance : FVM.SemM.Closed (ε := Outcome) (σ := St) (E := Event) (fun _ x => Inert x) where
  pure a := Inert.pure' a
  bind hx hf := Inert.bind' hx hf

theorem Inert.mapM' {α β : Type} {f : α → M β} (hf : ∀ a, Inert (f a)) (l : List α) :
    Inert (l.mapM f) := FVM.SemM.Closed.mapM (Φ := fun _ x => Inert x) hf l
theorem Inert.liftExcept' {α : Type} (x : Except Outcome α) : Inert (LLVM2Lean.IR.liftExcept x : M α) := by
  cases x <;> exact ⟨fun _ _ => ⟨_, rfl⟩⟩
theorem Inert.getMem' : Inert (getMem : M Mem) := ⟨fun _ _ => ⟨_, rfl⟩⟩

variable [Who]
theorem inert_gepWalk (t : Ty) (is : List Int) : Inert (gepWalk t is : M (List Int)) := by
  rw [Equiv.Ops.gepWalk_eq]; exact Inert.liftExcept' _
theorem inert_gepTerms (t : Ty) (is : List Int) : Inert (gepTerms t is : M (List Int)) := by
  rw [Equiv.Ops.gepTerms_eq]; exact Inert.liftExcept' _

theorem inert_blockSize (b : BlockId) : Inert (blockSize? b : M (Option Nat)) := by
  rw [blockSize?_mem]; exact Inert.bind' Inert.getMem' fun _ => Inert.pure' _
theorem inert_blockAddr (b : BlockId) : Inert (blockAddr? b : M (Option (BitVec 64))) := by
  unfold blockAddr?; rw [access_fixedOf_mem]
  exact Inert.bind' (Inert.bind' Inert.getMem' fun _ => Inert.pure' _) fun _ => Inert.pure' _

theorem inert_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Inert (gep fl t base idxs as : M PPtr) := by
  unfold gep
  simp only [access_fixedOf_mem]
  repeat' (first
    | (exact Inert.pure' _) | (exact Inert.throw' _) | (exact inert_gepTerms _ _)
    | (exact inert_blockSize _) | (exact inert_blockAddr _) | (exact Inert.getMem')
    | (refine Inert.bind' ?_ ?_) | (refine fun _ => ?_) | split)


omit [Who] in
theorem run_inert {α : Type} {x : M α} (hx : Inert x) (o : FVM.Orc) (s : St) :
    x.run o s = .ret [] (Equiv.Ops.runMG o x s, s) := by
  obtain ⟨r, hr⟩ := hx.run o s
  simp [Equiv.Ops.runMG, hr]


theorem blockStep_gep (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) (lb : Label)
    (tm : Term) (ρ : Env) (rest : List Inst) (fl : GepFlags) (t : Ty) (p : Opd) (is : List (Nat × Opd))
    (w : PPtr) (js : List ((w : Nat) × PVal w)) (o : FVM.Orc) (s : St)
    (hp : (p.eval ρ : M Val) = pure (.ptr w))
    (his : (is.mapM (fun (x : Nat × Opd) => do
        return (⟨x.1, ← (← x.2.eval ρ).asInt x.1⟩ : (w : Nat) × PVal w)) : M _) = pure js) :
    (FVM.blockStep (instsB cfg m call f fn lb tm ρ (.gep fl t p is 0 :: rest))).run o s =
      match Equiv.Ops.runMG o (gep fl t w js 0) s with
      | .ok q => (FVM.blockStep (instsB cfg m call f fn lb tm (ρ.push (.ptr q)) rest)).run o s
      | .error e => .ret [] (.error e, s) := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  simp only [Inst.exec, hp, his, bind_assoc, pure_bind, Val.asPtr]
  rw [FVM.SemM.run_bind, run_inert (inert_gep fl t w js 0) o s]
  cases Equiv.Ops.runMG o (gep fl t w js 0) s with
  | ok q => simp [FVM.T.ret_bind]
  | error e => simp [FVM.T.ret_bind]

omit [Who] in
theorem atomD2_of_constRel_int {m : Module} {sz : positive} {e : exp dtyp} {c : Const}
    (h : Equiv.Corr.ConstRel m (.DTYPE_Base (.DTYPE_I sz)) e c) (ha : Equiv.Corr.atomD3 e = true) :
    Equiv.Corr.atomD2 e = true := by
  cases h <;> simp_all [Equiv.Corr.atomD2, Equiv.Corr.atomD3, Equiv.Corr.atomD]

theorem gep_idxs3 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    (hE : EnvRel ι sc Γ l ρ) :
    ∀ {idxs : List (dtyp × exp dtyp)} {is : List (Nat × Opd)},
    Equiv.Corr.GepIdxsRel m sc idxs is →
    idxs.all (fun (ti, i) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 i) = true →
    (∀ p ∈ is, Opd.check m Γ p.2 (.int p.1) = .ok ()) →
    ∃ vs js, idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs ∧
      (is.mapM (fun (x : Nat × Opd) => do
        return (⟨x.1, ← (← x.2.eval ρ).asInt x.1⟩ : (w : Nat) × PVal w)) : M _) = pure js ∧
      LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js
  | [], [], .nil, _, _ => ⟨[], [], rfl, rfl, .nil⟩
  | _ :: _, _ :: _, .cons hO hr, ha, hc => by
    rename_i es os sz e o
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨vs, js, h1, h2, h3⟩ := gep_idxs3 hE hr ha.2 (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    have ha2 : Equiv.Corr.atomD2 e = true := by
      cases hO with
      | loc => rfl
      | const hK => exact atomD2_of_constRel_int hK ha.1.2
    obtain ⟨dv, w, hv1, hv2, hv3⟩ := Equiv.Sim.InstrF2.opd_sim2 (H := Mem) hE hO ha2 rfl (.int sz)
      (hc _ List.mem_cons_self)
    have hv1' : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e = some dv := by
      cases hO with
      | loc => exact hv1
      | const hK => cases hK <;> exact hv1
    have hrel : ∃ jv : PVal sz.toNat, (w.asInt sz.toNat : M _) = pure jv ∧
        Equiv.Ops.GepIdxRel dv ⟨sz.toNat, jv⟩ := by
      cases hv3 with
      | int _ x => exact ⟨_, Val.asInt_int _ _, .int sz x⟩
      | poison _ t ht =>
        simp [Equiv.Bridge.toTy?] at ht
        subst ht
        exact ⟨.poison, by simp [Val.poisonOf, Val.fill], .poison sz⟩
    obtain ⟨jv, hj1, hj3⟩ := hrel
    refine ⟨dv :: vs, ⟨sz.toNat, jv⟩ :: js, ?_, ?_, .cons hj3 h3⟩
    · simp only [List.mapM_cons, hv1', h1]; rfl
    · simp only [bind_pure_comp] at h2
      simp only [List.mapM_cons, hv2, hj1, bind_pure_comp, pure_bind, map_pure, h2]
end GS

section LB
variable [Who]

/-- **`load_sim3`, proved**. The address operand
(`addr_opd3`) is poison (UB on both sides: Vellvm's `Load` of a non-pointer, LLVM2Lean's `deref`),
`null` (UB: Vellvm reads no byte at address 0, `VAddrBound.zero`; LLVM2Lean's block 0 or `noprovAccess 0`),
or a live stack pointer: then a zero-byte, `AccessExcused` or `VAlignFails` access is excused
(`ExcusedRest`, alternative 3), and every other one is `load_core3`'s strict agreement (ok with a
`ValRel` value, or UB on both sides; no `oom`, `loadU_val_ne_oom`). -/
theorem load_sim3' {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : ∀ defs ha,
      instrOkD3 false defs ha (.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (_hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  cases hI with
  | @load _ _ _ _ _ t p a ht hacc hO hal hmd => ?_
  have hok : Equiv.Corr.memTyD dt = true ∧ Equiv.Corr.atomD3 e = true ∧
      Equiv.Corr.accessAnnOkD anns = true := by
    have h := hF [] false
    simp only [instrOkD3, Equiv.Corr.ptrD, Bool.and_true, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo _ (by simp [LLVM2Lean.IR.Inst.opdTys]; rfl)
  have hsz : t.sized = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact hsh.1.1
  obtain ⟨hlay, hst⟩ := layEq_of ht hok.1 hsz
  obtain ⟨hacc', ha0⟩ := accAlign_eqS (dt := dt) hok.2.2 hal
  have hao : LLVM2Lean.IR.alignOr t a = a := by simp [LLVM2Lean.IR.alignOr, ha0]
  obtain ⟨av, w, hav, hpw, hcase⟩ := addr_opd3 hE hO hok.2.1 hL hxa hc
  by_cases hex : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat = 0 ∨
      AccessExcused μ s.mem av (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat
        (accAlign dt anns) false ∨ VAlignFails av anns
  · exact excused_rest_here hE hM hL hfr ⟨av, hav, hex⟩
  simp only [not_or] at hex
  obtain ⟨hn0, hnae, hnva⟩ := hex
  have halok := fun hp => assert_alignment_okS av anns (loadAlignMsg md) hnva hp
  have hV : ∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l →
      ITree.bind (denote_code [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md) va)
          (fun _ => kv ()) := by
    intro T O r va kv st _ _
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  rcases hcase with ⟨rfl, rfl⟩ | hw0 | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · -- poison address: UB on both sides
    obtain ⟨msg, hm⟩ := load_nonptr_ub dt (.DVALUE_Base .DVALUE_Poison) σ (by intro q h; cases h)
    obtain ⟨why, hv⟩ := loadU_bad s.mem t .poison (LLVM2Lean.IR.alignOr t a) (.inl rfl)
    refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
    · intro T O r hU _hI va kv st h1 h2
      rw [hV r va kv st h1 h2]
      exact VRun_load_ub r x dt _ e anns md va _ st _ msg hmd (by rw [h2]; exact hav)
        (halok (by intro p hp; cases hp)) (memM_interp_ub_of _ _ _ (by rw [h1]; exact hm)) hU
    · intro call tm rest
      simp only [List.singleton_append]
      exact blockStep_load_bad cfg m call f fn lb tm ρ rest t p a _ o s hA hpw (.inl rfl) _ hv
  · -- empty provenance (Vellvm's `null`, or a `getelementptr` off it): UB on both sides;
    -- LLVM2Lean's pointer is in block 0
    obtain ⟨addr, rfl, rfl⟩ := hw0
    obtain ⟨why, hv⟩ := loadU_blk0 s.mem t (BitVec.ofInt 64 addr.toInt) (LLVM2Lean.IR.alignOr t a) hst
    -- (R2) Vellvm's alignment check may fail first: UB too
    rcases assert_alignment_cases (Equiv.Ops.vptr (addr, some [])) anns (loadAlignMsg md) with halok' | halub
    rotate_left
    · refine .inr (.inl ⟨loadAlignMsg md, why, s, ?_, fun call tm rest =>
        blockStep_load_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩)
      intro T O r _hU _hI va kv st _h1 h2
      rw [hV r va kv st _h1 h2]
      exact VRun_load_misaligned r x dt _ e anns md va _ st _ _ hmd (by rw [h2]; exact hav) halub
    obtain ⟨msg, hm⟩ := load_noprov_ub dt σ addr hM.inv.rel (Nat.pos_of_ne_zero hn0)
    refine .inr (.inl ⟨msg, why, s, ?_, fun call tm rest =>
      blockStep_load_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ hv⟩)
    intro T O r hU _hI va kv st h1 h2
    rw [hV r va kv st h1 h2]
    exact VRun_load_ub r x dt _ e anns md va _ st _ msg hmd (by rw [h2]; exact hav) halok'
      (memM_interp_ub_of _ _ _ (by rw [h1]; exact hm)) hU
  · -- a live stack pointer
    obtain ⟨addr', aid', b', base', k, heq, hι', hk, hkst, -, -, -, hpad⟩ := hlive
    simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [hι] at hι'
    simp only [Option.some.injEq, Prod.mk.injEq] at hι'
    obtain ⟨rfl, rfl⟩ := hι'
    have hnbe : ¬ BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat a false := by
      intro hbe; exact hnae ⟨addr, aid, b, base, k, rfl, hι, hk, hacc' ▸ hbe⟩
    have hcore := load_core3 hM ht hok.1 hsz hι hk hkst hpad hnbe
    generalize hr : Equiv.Ops.runMemE (handle_memoryM (Load dt (Equiv.Ops.vptr (addr, some [aid])))) σ = R at hcore
    generalize hLd : LLVM2Lean.IR.Mem.loadU s.mem t (.val (Equiv.Ops.blockPtr b addr base)) a = L at hcore
    have hnoom := loadU_val_ne_oom s.mem t (Equiv.Ops.blockPtr b addr base) a hst
    rw [hLd] at hnoom
    cases L with
    | error e' =>
      simp only [Except.map] at hcore
      generalize hE' : (Except.error e' : Except LLVM2Lean.IR.Outcome _) = E at hcore
      cases hcore with
      | ub msg why =>
        cases hE'
        refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
        · intro T O r hU _hI va kv st h1 h2
          rw [hV r va kv st h1 h2]
          exact VRun_load_ub r x dt _ e anns md va _ st _ msg hmd (by rw [h2]; exact hav) (halok (by intro p hp h; cases hp; cases h))
            (memM_interp_ub_of _ _ _ (by rw [h1]; exact hr)) hU
        · intro call tm rest
          simp only [List.singleton_append]
          exact blockStep_load_err cfg m call f fn lb tm ρ rest t p a _ o s hA hpw _ (by rw [hao]; exact hLd)
      | oom msg => cases hE'; exact absurd rfl hnoom
      | val => cases hE'
    | ok v =>
      simp only [Except.map] at hcore
      generalize hE' : (Except.ok (v, s.mem) : Except LLVM2Lean.IR.Outcome _) = E at hcore
      cases hcore with
      | ub => cases hE'
      | oom => cases hE'
      | val a' b' hab =>
        cases hE'
        obtain ⟨σ', v'⟩ := a'
        obtain ⟨hσ, -, hval⟩ := hab
        simp only at hσ hval; rw [hσ] at hr
        have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx ht hval
        refine .inl ⟨μ, Maps.add x v' l, ρ.push v, σ, s, MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
        · exact hL.add (fun _ p hp => (noPtrIn_of hp hval hok.1).elim) (valNoprov_of_memTyD hval hok.1)
        · exact AllocaNew.refl _ _ _ _
        · exact AllocaFresh.single (fun _ _ h => by cases h)
        · exact CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩)
        · intro fs fr h; exact ⟨fr, h⟩
        · exact LFrameStep.refl hfr
        · intro T O r va kv st h1 h2
          rw [hV r va kv st h1 h2]
          have := VRun_load_ok r x dt _ e anns md va (fun _ => kv ()) st _ v' σ hmd (by rw [h2]; exact hav) (halok (by intro p hp h; cases hp; cases h))
            (by rw [Equiv.Ops.memM_interp_eq_runMemE, h1, hr]; rfl)
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append]
          refine blockStep_load cfg m call f fn lb tm ρ rest t p a _ o s hA hpw v ?_ (by rw [hao]; exact hLd)
            (apply_empty v (noPtrTop_of hval hok.1))
          rw [hao]
          refine intReadOK_of_noFrag fun p' i as hm => ?_
          simp only [LLVM2Lean.IR.Mem.readBytes, List.mem_map, List.mem_range] at hm
          obtain ⟨j, -, hj⟩ := hm
          exact hM.nofrag b k hk hkst _ p' i as hj

end LB

section GP
/-! ### `gep` helpers: provenance of the result, poison and all-zero runs, `gep_setup` -/
open LLVM2Lean.IR

/-- Every successful result of `x` is a pointer with provenance or poison, and `x` is inert. -/
def ProvOut (x : M PPtr) : Prop :=
  Inert x ∧ ∀ o s q, Equiv.Ops.runMG o x s = .ok q → ∀ a r so st, q ≠ .noprov a r so st

theorem ProvOut.pure_val (p : Ptr) : ProvOut (pure (.val p)) :=
  ⟨Inert.pure' _, fun o s q h a r so st hq => by simp at h; subst h; cases hq⟩
theorem ProvOut.pure_poison : ProvOut (pure .poison) :=
  ⟨Inert.pure' _, fun o s q h a r so st hq => by simp at h; subst h; cases hq⟩
theorem ProvOut.throw' (e : Outcome) : ProvOut (throw e) :=
  ⟨Inert.throw' _, fun o s q h => by simp at h⟩
theorem ProvOut.bind' {α : Type} {x : M α} {f : α → M PPtr} (hx : Inert x) (hf : ∀ a, ProvOut (f a)) :
    ProvOut (x >>= f) := ⟨Inert.bind' hx fun a => (hf a).1, fun o s q h => by
  unfold Equiv.Ops.runMG at h
  rw [FVM.SemM.run_bind, run_inert hx] at h
  cases hr : Equiv.Ops.runMG o x s with
  | error e => simp [hr, FVM.T.ret_bind] at h
  | ok a =>
    simp only [hr, FVM.T.ret_bind] at h
    apply (hf a).2 o s q
    unfold Equiv.Ops.runMG
    revert h; cases (f a).run o s <;> simp⟩

variable [Who]
theorem provOut_gep (fl : GepFlags) (t : Ty) (p : Ptr) (js : List ((w : Nat) × PVal w)) :
    ProvOut (gep fl t (.val p) js 0) := by
  unfold gep
  repeat' (first
    | (exact ProvOut.pure_val _) | (exact ProvOut.pure_poison) | (exact ProvOut.throw' _)
    | (exact ⟨Inert.pure' _, fun o s q h => by simp at h⟩)
    | (refine ProvOut.bind' (inert_gepTerms _ _) fun _ => ?_)
    | (refine ProvOut.bind' (inert_blockSize _) fun _ => ?_)
    | (refine ProvOut.bind' (inert_blockAddr _) fun _ => ?_)
    | (refine ProvOut.bind' Inert.getMem' fun _ => ?_)
    | (dsimp only)
    | split)
  done

theorem provOut_gep_poison (fl : GepFlags) (t : Ty) (js : List ((w : Nat) × PVal w)) :
    ProvOut (gep fl t .poison js 0) := by
  unfold gep
  repeat' (first
    | (exact ProvOut.pure_val _) | (exact ProvOut.pure_poison) | (exact ProvOut.throw' _)
    | (refine ProvOut.bind' (inert_gepTerms _ _) fun _ => ?_)
    | (dsimp only)
    | split)

theorem gep_poisonL (o : FVM.Orc) (st : StG Mem) (fl : GepFlags) (t : Ty)
    (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : Equiv.Ops.idxBits idxs = some bits) (hts : Equiv.Ops.termsE t (bits.map (·.1)) = .ok ts)
    (hus : Equiv.Ops.termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us) :
    Equiv.Ops.runMG o (gep fl t .poison idxs) st = .ok .poison := by
  unfold gep
  simp only [Equiv.Ops.gepTerms_eq]
  split
  next bits' h =>
    have e' : Equiv.Ops.idxBits idxs = some bits' := by
      rw [← h]; unfold Equiv.Ops.idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    simp only [hts, hus]
    repeat' split
    all_goals first | rfl | simp_all
  next h =>
    exact (h bits (by rw [← hb]; unfold Equiv.Ops.idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim

theorem gep_poisonL' (o : FVM.Orc) (st : StG Mem) (fl : GepFlags) (t : Ty)
    (idxs : List ((w : Nat) × PVal w)) (hb : Equiv.Ops.idxBits idxs = none) (p : PPtr) :
    Equiv.Ops.runMG o (gep fl t p idxs) st = .ok .poison := by
  unfold gep
  split
  next bits' h =>
    have e' : Equiv.Ops.idxBits idxs = some bits' := by
      rw [← h]; unfold Equiv.Ops.idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    rw [hb] at e'; cases e'
  next h => rfl

theorem gep_allZeroL (o : FVM.Orc) (st : StG Mem) (fl : GepFlags)
    (t : Ty) (p : Ptr) (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : Equiv.Ops.idxBits idxs = some bits)
    (htr1 : (fl.inbounds || fl.nusw) = true → bits.all (·.2.1) = true)
    (htr2 : fl.nuw = true → bits.all (·.2.2) = true)
    (hts : Equiv.Ops.termsE t (bits.map (·.1)) = .ok ts)
    (hus : Equiv.Ops.termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hno : gepNoOverflow fl ts us = true)
    (hz : (bits.map (·.1)).all (· == 0) = true) :
    Equiv.Ops.runMG o (gep fl t (.val p) idxs) st =
      .ok (.val { p with off := BitVec.ofInt 64 ((p.off.toNat : Int) + ts.foldl (· + ·) 0) }) := by
  unfold gep
  simp only [Equiv.Ops.gepTerms_eq]
  split
  next bits' h =>
    have e' : Equiv.Ops.idxBits idxs = some bits' := by
      rw [← h]; unfold Equiv.Ops.idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    have h1 : ((fl.inbounds || fl.nusw) && !(bits.all (·.2.1))) = false := by
      cases h : (fl.inbounds || fl.nusw)
      · rfl
      · simp [htr1 h]
    have h2 : (fl.nuw && !(bits.all (·.2.2))) = false := by
      cases h : fl.nuw
      · rfl
      · simp [htr2 h]
    simp only [hts, hus, h1, h2, hno, hz, Bool.false_eq_true, ite_false, Equiv.Ops.runMG_liftExcept_bind]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.or_true, ite_true]
    rfl
  next h =>
    exact (h bits (by rw [← hb]; unfold Equiv.Ops.idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim

omit [Who] in
theorem psums_take_mem : ∀ (l : List Int) (acc : Int) (j : Nat), j ≤ l.length →
    acc + (l.take j).sum ∈ l.scanl (· + ·) acc
  | [], acc, j, _ => by simp
  | y :: l, acc, 0, _ => by simp
  | y :: l, acc, j+1, hj => by
    rw [List.scanl_cons, List.mem_cons]; right
    have := psums_take_mem l (acc + y) j (by simp at hj; omega)
    simp only [List.take_succ_cons, List.sum_cons]
    rwa [Int.add_assoc] at this

omit [Who] in
theorem partialSums_take (l : List Int) (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ l.length) :
    (l.take j).sum ∈ partialSums l := by
  cases l with
  | nil => simp at h2; omega
  | cons y l =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold partialSums
    rw [List.scanl_cons]
    simp only [List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.sum_cons]
    have := psums_take_mem l (0 + y) j (by simp at h2; omega)
    simpa using this

section GC
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_steps_h gep_offset gep_flags_violated
  gep_trunc_violated gep_index gep_inbounds_null_ok gep_nusw_ok gep_nuw_ok)
open Equiv.Ops (GepOk GepIdxRel LayoutAgree idxBits termsE tterm uterm walk_terms steps_int steps_poison
  gep_index_int idxBits_val idxBits_poison walk_poison)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Syntax.DynamicTypes (dtyp)

omit [Who] in
theorem allZero_rel : ∀ (vs : List dvalue) (is : List ((w : Nat) × PVal w)) bits,
    ListRel GepIdxRel vs is → idxBits is = some bits →
    vs.all (fun w => gep_index w == some 0) = (bits.map (·.1)).all (· == 0)
  | [], [], bits, _, hb => by simp [idxBits] at hb; subst hb; rfl
  | _ :: _, _ :: _, bits, .cons hx hr, hb => by
    cases hx with
    | poison sz => rw [idxBits_poison] at hb; cases hb
    | int sz i =>
      rename_i vs is
      rw [idxBits_val] at hb
      rcases hbr : idxBits is with _ | bits' <;> rw [hbr] at hb <;> cases hb
      obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
      simp only [List.all_cons, List.map_cons, allZero_rel vs is bits' hr hbr, hk]
      congr 1
      have : (k == 0) = ((idx64 (Equiv.Bridge.Int.toBV sz i)).1 == 0) := by
        rw [← hkv]
        cases h : (k == 0)
        · have hne : k ≠ 0 := by simpa using h
          have : k.toInt ≠ 0 := fun h0 => hne (Z.toInt_inj (by rw [h0]; rfl))
          simp [this]
        · have := beq_iff_eq.mp h; subst this; rfl
      simpa using this

omit [Who] in
theorem gep_setup {dt : dtyp} {t : Ty} {vs : List dvalue} {is : List ((w : Nat) × PVal w)}
    (hlay : LayoutAgree dt t) (hidx : ListRel GepIdxRel vs is) (hok : GepOk dt vs) :
    (gep_steps dt vs = .raise_ret none ∧ idxBits is = none) ∨
    ∃ steps bits, gep_steps dt vs = .raise_ret (some steps) ∧ idxBits is = some bits ∧
      termsE t (bits.map (·.1)) = .ok (steps.map tterm) ∧
      termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm) ∧
      (∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1)) ∧
      (∀ s ∈ steps, 0 ≤ s.2.toInt) ∧
      ((bits.map (·.1)).all (· == 0) = true → ∀ s ∈ steps, s.1.toInt = 0 ∨ s.2.toInt = 0) := by
  obtain ⟨hty, hlo⟩ := hlay
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  cases hidx with
  | cons hx hrs =>
  rename_i i0 is'
  cases hx with
  | poison sz => exact .inl ⟨steps_poison _ _, idxBits_poison _ _⟩
  | int sz i =>
  obtain ⟨k0, hk0, hkv⟩ := gep_index_int sz i
  rcases hbr : idxBits is' with _ | bits'
  · left
    rw [steps_int dt sz i vs' k0 hk0, walk_poison dt vs' hpath is' hrs hbr, idxBits_val, hbr]
    exact ⟨rfl, rfl⟩
  obtain ⟨steps', h1, h2, h3, h4, h5, h6⟩ := walk_terms dt vs' hpath t is' bits' hty hlo hrs hbr
  have hn := Equiv.Ops.layoutOk_node dt hlo
  simp only [Equiv.Ops.nodeOk, hty, Bool.and_eq_true, beq_iff_eq] at hn
  have hal : (Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)).toInt = t.allocSize := by
    rw [Equiv.Bridge.Num.Z_of_N_toInt, hn.1]
  have hkr := Equiv.Ops.idx64_range (Equiv.Bridge.Int.toBV sz i)
  right
  refine ⟨(k0, Z.of_N (Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp dt)) :: steps',
    idx64 (Equiv.Bridge.Int.toBV sz i) :: bits', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [steps_int dt sz i vs' k0 hk0, h1]; rfl
  · rw [idxBits_val, hbr]; rfl
  · simp only [List.map_cons, termsE, h2, tterm, hkv, hal]; rfl
  · have hm : (idx64 (Equiv.Bridge.Int.toBV sz i)).1 % 2 ^ 64 =
        (if k0.toInt < 0 then k0.toInt % 2 ^ 64 else k0.toInt) := by
      rw [← hkv]; split
      · rfl
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [List.map_cons, termsE, h3, uterm, hm, hal]; rfl
  · intro s hs
    rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hkv]; exact ⟨hkr.1, .inl hkr.2⟩
    · exact ⟨h4 s hs, (h6 s hs).2⟩
  · intro s hs
    rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [hal]; omega
    · exact (h6 s hs).1
  · intro hz s hs
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
    rw [List.mem_cons] at hs
    rcases hs with rfl | hs
    · left; simp only [hkv, hz.1]
    · have := h5 (fun x hx => by
        have := hz.2; rw [List.all_eq_true] at this; simpa using this x hx) s hs
      rcases Int.mul_eq_zero.mp this with h | h
      · exact .inl h
      · exact .inr h

omit [Who] in
theorem null_ok_zero : ∀ (steps : List (Z × Z)) (off : Z), off.toInt = 0 →
    (∀ s ∈ steps, s.1.toInt * s.2.toInt = 0) → gep_inbounds_null_ok off steps = true
  | [], _, _, _ => by unfold gep_inbounds_null_ok; rfl
  | (k, sz) :: steps, off, h0, hz => by
    unfold gep_inbounds_null_ok
    have hk := hz (k, sz) (by simp)
    simp only at hk
    have e : (off + k * sz).toInt = 0 := by rw [Z.toInt_add', Z.toInt_mul']; omega
    simp only [Bool.and_eq_true, Equiv.Bridge.Num.Z_eqb_toInt, beq_iff_eq, e]
    exact ⟨rfl, null_ok_zero steps _ e (fun s hs => hz s (by simp [hs]))⟩

omit [Who] in
theorem sum_take_zero : ∀ (l : List Int), (∀ x ∈ l, x = 0) → ∀ j, (l.take j).sum = 0
  | [], _, j => by simp
  | y :: l, h, 0 => by simp
  | y :: l, h, j+1 => by
    simp only [List.take_succ_cons, List.sum_cons]
    rw [h y (by simp), sum_take_zero l (fun x hx => h x (by simp [hx])) j]; rfl

open Equiv.Ops in
/-- **A flagged `getelementptr` whose indices are all zero**: both sides return the base pointer
moved by 0 (or poison on both sides when an index's truncation is not exact). -/
theorem gep_allZero_strict (o : FVM.Orc) (st : StG Mem) (ι : Equiv.Bridge.PtrMap) (fl : Vellvm.Syntax.LLVMAst.gep_flags)
    (dt : dtyp) (t : Ty) (a : Equiv.Bridge.VPtr) (q : Ptr) (hp : Equiv.Bridge.PtrRel ι a (.val q))
    (vs : List dvalue) (js : List ((w : Nat) × PVal w)) (hidx : ListRel GepIdxRel vs js)
    (steps : List (Z × Z)) (bits : List (Int × Bool × Bool))
    (hsteps : gep_steps dt vs = .raise_ret (some steps)) (hb : idxBits js = some bits)
    (hts : termsE t (bits.map (·.1)) = .ok (steps.map tterm))
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm))
    (hS4 : ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1))
    (hS6 : ∀ s ∈ steps, 0 ≤ s.2.toInt)
    (hZ : ∀ s ∈ steps, s.1.toInt = 0 ∨ s.2.toInt = 0)
    (hz : (bits.map (·.1)).all (· == 0) = true) :
    ResultRel.Strict ι ptrT (eval_gep fl dt (vptr a) vs)
      ((runMG o (gep (Equiv.Corr.gepTr fl) t (.val q) js 0) st).map .ptr) := by
  have htz : ∀ s ∈ steps, tterm s = 0 := fun s hs => by
    rcases hZ s hs with h | h <;> simp [tterm, h]
  have huz : ∀ s ∈ steps, uterm s = 0 := fun s hs => by
    rcases hZ s hs with h | h <;> simp [uterm, h]
  have htzL : ∀ x ∈ steps.map tterm, x = 0 := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact htz s hs
  have huzL : ∀ x ∈ steps.map uterm, x = 0 := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact huz s hs
  have hvz : ∀ j, vsum (steps.take j) = 0 := fun j => by
    rw [← tterm_take_sum]; exact sum_take_zero _ htzL j
  have htf := trunc_all false _ _ bits hidx hb
  have htt := trunc_all true _ _ bits hidx hb
  simp only [Bool.false_eq_true, ite_false, ite_true] at htf htt
  rw [eval_gep_steps _ dt _ _ steps hsteps]
  cases htv : gep_trunc_violated fl vs
  rotate_left
  · simp only [Bool.or_true, ite_true]
    rw [gep_trunc_poisonL o st _ t _ _ bits hb (by
      simp only [gep_trunc_violated, htf, htt] at htv; exact htv)]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  have hz0 : (0 : Z).toInt = 0 := rfl
  have hA : 0 ≤ (a.1 % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits).toInt ∧
      (a.1 % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits).toInt < 2^64 := by
    have e : a.1 % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits =
        Z.modulo a.1 (Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
    exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hnusw := nusw_ok_true steps (a.1 % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) 0 0 0
    hS4 (fun j _ => by rw [hz0, hvz j]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnuw := nuw_ok_true steps (a.1 % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) 0 0 0
    (fun s hs => ⟨(hS4 s hs).2, hS6 s hs, by rcases hZ s hs with h | h; exact .inl (by omega); exact .inr h⟩)
    (fun j _ => by rw [hz0, hvz j]; omega) (by rw [hz0]; omega) (by omega) (by omega) (by omega)
  have hnull := null_ok_zero steps 0 rfl htz
  have hviol : gep_flags_violated fl a.1 steps = false := by
    simp only [gep_flags_violated, hnusw, hnuw, hnull, Bool.not_true, Bool.and_false, Bool.or_false]
  rw [hviol]
  simp only [Bool.false_or, Bool.false_eq_true, ite_false]
  have hpz : ∀ x ∈ partialSums (steps.map tterm), x = 0 := by
    intro x hx; obtain ⟨j, -, rfl⟩ := partialSums_mem _ x hx; exact sum_take_zero _ htzL j
  have hpuz : ∀ x ∈ partialSums (steps.map uterm), x = 0 := by
    intro x hx; obtain ⟨j, -, rfl⟩ := partialSums_mem _ x hx; exact sum_take_zero _ huzL j
  have hno : gepNoOverflow (Equiv.Corr.gepTr fl) (steps.map tterm) (steps.map uterm) = true := by
    simp only [gepNoOverflow, inI64, inU64, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨.inr ⟨fun x hx => ?_, fun x hx => ?_⟩, .inr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · rw [htzL x hx]; decide
    · rw [hpz x hx]; decide
    · rw [huzL x hx]; decide
    · rw [hpuz x hx]; decide
  have hrun := gep_allZeroL o st (Equiv.Corr.gepTr fl) t q js bits _ _ hb
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, htf, htt] at h'
      simp only [Equiv.Corr.gepTr] at h
      rw [h] at h'
      cases hall : bits.all (·.2.1)
      · rw [hall] at h'; cases h'
      · rfl)
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, htf, htt] at h'
      simp only [Equiv.Corr.gepTr] at h
      rw [h] at h'
      cases hall : bits.all (·.2.2)
      · rw [hall] at h'; simp at h'
      · rfl)
    hts hus hno hz
  rw [hrun]
  refine .val _ _ (.ptr _ _ ?_)
  exact ptrRel_shift ι a (.val q) hp (gep_offset steps) ((steps.map tterm).foldl (· + ·) 0)
    (by rw [foldl_add_sum, gep_offset_toInt]; simp only [vsum, Int.zero_add]; rfl)
end GC

end GP

section GB
/-! ### `gep_sim3'`: the core (`gep_core3`) and the instruction -/
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_steps_h gep_offset gep_flags_violated gep_trunc_violated)
open Vellvm.Semantics.EOU (EOUP)
open Equiv.Ops (GepOk GepPathOk steps_h_nil steps_h_poison steps_h_arr steps_h_struct32 steps_int steps_poison gep_index_int)
open LLVM2Lean.IR (PPtr PVal Outcome)
variable [Who]

omit [Who] in
/-- `LiveStackPtr` does not read the address. -/
theorem LiveStackPtr.readdr {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr addr' : Z} {aid : N}
    (h : LiveStackPtr μ m (addr, some [aid])) : LiveStackPtr μ m (addr', some [aid]) := by
  obtain ⟨a0, aid0, b, base, k, heq, rest⟩ := h
  simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
  obtain ⟨rfl, rfl⟩ := heq
  exact ⟨addr', aid, b, base, k, rfl, rest⟩

omit [Who] in
/-- Vellvm's `eval_gep` on a pointer, by `gep_steps`' result. -/
theorem eval_gep_cases (fl : gep_flags) (dt : dtyp) (a : Equiv.Bridge.VPtr) (vs : List dvalue) :
    eval_gep fl dt (Equiv.Ops.vptr a) vs =
      match gep_steps dt vs with
      | .raise_ret (some steps) =>
        if gep_flags_violated fl a.1 steps || gep_trunc_violated fl vs
        then .raise_ret (.DVALUE_Base .DVALUE_Poison)
        else .raise_ret (Equiv.Ops.vptr (a.1 + gep_offset steps, a.2))
      | .raise_ret none => .raise_ret (.DVALUE_Base .DVALUE_Poison)
      | .raise_error s => .raise_error s
      | .raise_ub s => .raise_ub s
      | .raise_oom s => .raise_oom s := by
  simp only [eval_gep, Vellvm.Semantics.Operations.Gep.handle_gep_ptr]
  rcases gep_steps dt vs with s | s | s | _ | steps
  · rfl
  · rfl
  · rfl
  · rfl
  · have hp : Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a = a.1 := rfl
    simp only [hp]
    dsimp only [Bind.bind]
    cases (gep_flags_violated fl a.1 steps || gep_trunc_violated fl vs)
    · simp only [Bool.false_eq_true, ite_false]; rfl
    · simp only [ite_true]; rfl

omit [Who] in
theorem map_ne_oom {A B : Type} (f : A → B) (r : EOUP A) (msg : string)
    (h : r ≠ .raise_oom msg) : (f <$> r : EOUP B) ≠ .raise_oom msg := by
  rw [Equiv.Ops.eoup_map]
  rcases r with s | s | s | _ | a
  all_goals first
    | (intro h'; cases h'; done)
    | (intro h'; injection h' with e; exact h (by rw [e]))

omit [Who] in
open Equiv.Ops in
theorem path_ne_oom (dt : dtyp) (vs : List dvalue) (hp : GepPathOk dt vs) (msg : string) :
    gep_steps_h dt vs ≠ .raise_oom msg := by
  induction hp with
  | nil dt => rw [steps_h_nil]; intro h; cases h
  | poison dt vs hix _ => rw [steps_h_poison dt vs hix]; intro h; cases h
  | arr vec n e sz i vs hix _ ih =>
    obtain ⟨k, hk, -⟩ := gep_index_int sz i
    rw [steps_h_arr vec n e sz i vs hix k hk]; exact map_ne_oom _ _ _ ih
  | struct p dts i e vs hget _ _ ih =>
    obtain ⟨off, hf⟩ : ∃ off, Vellvm.Semantics.Operations.Gep.gep_struct_field p dts
        (Z.to_nat (Vellvm.Numeric.Integers.unsigned 32 i)) = some (off, e) := by
      unfold Vellvm.Semantics.Operations.Gep.gep_struct_field; rw [hget]; exact ⟨_, rfl⟩
    rw [steps_h_struct32 p dts i vs off e hf]; exact map_ne_oom _ _ _ ih

omit [Who] in
open Equiv.Ops in
theorem steps_ne_oom (dt : dtyp) (vs : List dvalue) (hok : GepOk dt vs) (msg : string) :
    gep_steps dt vs ≠ .raise_oom msg := by
  obtain ⟨v, vs', rfl, hv, hpath⟩ := hok
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  · obtain ⟨k, hk, -⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk]; exact map_ne_oom _ _ _ (path_ne_oom _ _ hpath msg)
  · rw [steps_poison]; intro h; cases h

omit [Who] in
open Equiv.Ops in
/-- Vellvm's `eval_gep` never runs out of memory on indices both sides walk (`gep_steps` has no
`oom`). -/
theorem eval_gep_ne_oom (fl : gep_flags) (dt : dtyp) (a : dvalue) (vs : List dvalue)
    (hok : GepOk dt vs) (msg : string) : eval_gep fl dt a vs ≠ .raise_oom msg := by
  have hs := steps_ne_oom dt vs hok msg
  rcases a with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _
  case DVALUE_Base.DVALUE_Pointer p =>
    rw [show (dvalue.DVALUE_Base (.DVALUE_Pointer p)) = vptr p from rfl, eval_gep_cases]
    generalize gep_steps dt vs = G at hs ⊢
    intro h
    split at h
    · split at h <;> cases h
    · cases h
    · cases h
    · cases h
    · cases h; exact hs rfl
  all_goals (unfold eval_gep; intro h; cases h)

omit [Who] in
/-- `eval_gep` keeps the provenance: its value is poison or the pointer moved. -/
theorem eval_gep_prov {fl : gep_flags} {dt : dtyp} {a : Equiv.Bridge.VPtr} {vs : List dvalue} {v : dvalue}
    (h : eval_gep fl dt (Equiv.Ops.vptr a) vs = .raise_ret v) :
    v = .DVALUE_Base .DVALUE_Poison ∨ ∃ a', v = Equiv.Ops.vptr (a', a.2) := by
  rw [eval_gep_cases] at h
  split at h
  · split at h
    · cases h; exact .inl rfl
    · cases h; exact .inr ⟨_, rfl⟩
  all_goals (cases h; try exact .inl rfl)

/-- The three address cases of `addr_opd3`. -/
def AddrCase (μ : MemMap) (m : LLVM2Lean.IR.Mem) (a : dvalue) (w : PPtr) : Prop :=
  (a = .DVALUE_Base .DVALUE_Poison ∧ w = .poison) ∨
  (∃ addr : Z, a = Equiv.Ops.vptr (addr, some []) ∧ w = .val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) ∨
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
    a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
    w = .val (Equiv.Ops.blockPtr b addr base) ∧ LiveStackPtr μ m (addr, some [aid])

omit [Who] in
/-- The pointer leaves of `gep`'s value are live stack pointers or have empty provenance. -/
theorem gep_ptrIn {μ : MemMap} {m : LLVM2Lean.IR.Mem} {fl : gep_flags} {dt : dtyp} {a : dvalue}
    {w : PPtr} {vs : List dvalue} {v : dvalue} (hc : AddrCase μ m a w)
    (h : eval_gep fl dt a vs = .raise_ret v) :
    ∀ p, PtrIn p v → LiveStackPtr μ m p ∨ p.2 = some [] := by
  intro p hp
  rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -, -, hlive⟩
  · simp only [eval_gep] at h; cases h; cases hp
  · rcases eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact .inr rfl
  · rcases eval_gep_prov h with rfl | ⟨a', rfl⟩
    · cases hp
    · cases hp; exact .inl hlive.readdr

section NF
open LLVM2Lean.IR
open Vellvm.Semantics.Operations.Gep (gep_nusw_ok gep_nuw_ok)
open Equiv.Ops (tterm uterm in_signed_iff in_unsigned_iff)

/-- Partial sums from `acc`. -/
def psFrom (acc : Int) (l : List Int) : List Int := (l.scanl (· + ·) acc).drop 1

theorem psFrom_cons (acc x : Int) (l : List Int) : psFrom acc (x :: l) = (acc + x) :: psFrom (acc + x) l := by
  unfold psFrom; rw [List.scanl_cons]; cases l <;> simp [List.scanl_cons]

theorem psFrom_zero (l : List Int) : psFrom 0 l = partialSums l := rfl

theorem nusw_ok_eq : ∀ (steps : List (Z × Z)) (A off : Z),
    (∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1)) →
    gep_nusw_ok A off steps =
      ((steps.map tterm).all inI64 && (psFrom off.toInt (steps.map tterm)).all inI64 &&
        (psFrom off.toInt (steps.map tterm)).all (fun s => inU64 (A.toInt + s)))
  | [], _, _, _ => by unfold gep_nusw_ok; rfl
  | (k, sz) :: ss, A, off, hk => by
    unfold gep_nusw_ok
    have ih := nusw_ok_eq ss A (off + k * sz) (fun s hs => hk s (by simp [hs]))
    dsimp only
    rw [ih]
    have hk0 := hk (k, sz) (by simp)
    simp only at hk0
    simp only [List.map_cons, psFrom_cons, List.all_cons, in_signed_iff, in_unsigned_iff, Z.toInt_add',
      Z.toInt_mul', tterm]
    generalize (List.map tterm ss).all inI64 = b1
    generalize (psFrom (off.toInt + k.toInt * sz.toInt) (List.map tterm ss)).all inI64 = b2
    generalize (psFrom (off.toInt + k.toInt * sz.toInt) (List.map tterm ss)).all (fun s => inU64 (A.toInt + s)) = b3
    have hk1 : -2^63 ≤ k.toInt * sz.toInt → k.toInt * sz.toInt < 2^63 → k.toInt < 2^63 := by
      intro _ h2; rcases hk0.2 with h | h
      · exact h
      · rw [h, Int.mul_one] at h2; exact h2
    have hk2 := hk0.1
    generalize k.toInt * sz.toInt = o at *
    cases b1 <;> cases b2 <;> cases b3 <;> apply Bool.eq_iff_iff.2 <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_false, Bool.false_eq_true,
        Bool.and_true, and_false, and_true, iff_false, not_and, inI64, inU64, false_and, false_iff] <;> omega

theorem nuw_ok_eq : ∀ (steps : List (Z × Z)) (A off : Z),
    (∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63) →
    gep_nuw_ok A off steps =
      ((steps.map uterm).all inU64 && (psFrom off.toInt (steps.map uterm)).all inU64 &&
        (psFrom off.toInt (steps.map uterm)).all (fun s => inU64 (A.toInt + s)))
  | [], _, _, _ => by unfold gep_nuw_ok; rfl
  | (k, sz) :: ss, A, off, hk => by
    unfold gep_nuw_ok
    have ih := nuw_ok_eq ss A (off + (k % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) * sz)
      (fun s hs => hk s (by simp [hs]))
    dsimp only
    rw [ih]
    have hk0 := hk (k, sz) (by simp)
    simp only at hk0
    have hm : (k % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits).toInt =
        (if k.toInt < 0 then k.toInt % 2 ^ 64 else k.toInt) := by
      have e : k % Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits =
          Z.modulo k (Z.pow 2 Vellvm.Semantics.Operations.Gep.gep_index_bits) := rfl
      rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega),
        Equiv.Ops.pow64_toInt']
      split
      · rfl
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    simp only [List.map_cons, psFrom_cons, List.all_cons, in_unsigned_iff, Z.toInt_add',
      Z.toInt_mul', uterm, hm]
    generalize (List.map uterm ss).all inU64 = b1
    generalize (psFrom (off.toInt + (if k.toInt < 0 then k.toInt % 2 ^ 64 else k.toInt) * sz.toInt)
      (List.map uterm ss)).all inU64 = b2
    generalize (psFrom (off.toInt + (if k.toInt < 0 then k.toInt % 2 ^ 64 else k.toInt) * sz.toInt)
      (List.map uterm ss)).all (fun s => inU64 (A.toInt + s)) = b3
    generalize (if k.toInt < 0 then k.toInt % 2 ^ 64 else k.toInt) * sz.toInt = o
    cases b1 <;> cases b2 <;> cases b3 <;> apply Bool.eq_iff_iff.2 <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_false, Bool.false_eq_true,
        Bool.and_true, not_and, inI64, inU64, false_and, false_iff] <;> omega

section
variable [Who]
open Equiv.Ops (idxBits termsE gepTerms_eq runMG_liftExcept_bind)

/-- LLVM2Lean's flagged `gep` without `inbounds` off the null block, non-zero indices, exact
truncations: poison unless the overflow and address-wrap checks pass. -/
theorem gep_null_noinbL (o : FVM.Orc) (st : StG Mem) (fl : GepFlags) (hin : fl.inbounds = false)
    (hfl : (fl.nusw || fl.nuw) = true)
    (t : Ty) (off : BitVec 64) (idxs : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits idxs = some bits)
    (htr1 : fl.nusw = true → bits.all (·.2.1) = true)
    (htr2 : fl.nuw = true → bits.all (·.2.2) = true)
    (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hz : (bits.map (·.1)).all (· == 0) = false) :
    Equiv.Ops.runMG o (gep fl t (.val ⟨0, off, []⟩) idxs) st =
      if gepNoOverflow fl ts us &&
          (!fl.nusw || (partialSums ts).all (fun s => inU64 ((off.toNat : Int) + s))) &&
          (!fl.nuw || (partialSums us).all (fun s => inU64 ((off.toNat : Int) + s)))
      then .ok (.val ⟨0, BitVec.ofInt 64 ((off.toNat : Int) + ts.foldl (· + ·) 0), []⟩)
      else .ok .poison := by
  unfold gep
  simp only [gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits idxs = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    have h1 : ((fl.inbounds || fl.nusw) && !(bits.all (·.2.1))) = false := by
      rw [hin, Bool.false_or]
      cases h : fl.nusw
      · rfl
      · simp [htr1 h]
    have h2 : (fl.nuw && !(bits.all (·.2.2))) = false := by
      cases h : fl.nuw
      · rfl
      · simp [htr2 h]
    simp only [hts, hus, h1, h2, hz, hin, Bool.false_eq_true, ite_false, runMG_liftExcept_bind,
      Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_and]
    have h1' : (fl.nusw && !(bits.all (·.2.1))) = false := by simpa [hin] using h1
    have hfl' : (!(fl.nusw || fl.nuw) || false) = false := by simp [hfl]
    simp only [h1', hfl', Bool.false_eq_true, ite_false]
    rw [runMG_liftExcept_bind, runMG_liftExcept_bind]
    revert hfl h1'
    rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp only [Bool.false_eq_true] at hin <;> intro hfl h1' <;>
      simp at hfl <;> dsimp only <;>
      cases hA : (partialSums ts).all (fun s => inU64 ((off.toNat : Int) + s)) <;>
      cases hB : (partialSums us).all (fun s => inU64 ((off.toNat : Int) + s)) <;>
      cases hC : gepNoOverflow _ ts us <;> (try simp only [hA, hB, hC]) <;> simp_all
  next h =>
    exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim
end

section
variable [Who]
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_flags_violated gep_trunc_violated gep_index_bits)
open Equiv.Ops (GepIdxRel idxBits termsE trunc_all eval_gep_steps gep_trunc_poisonL ptrT vptr
  pow64_toInt' gep_offset_toInt foldl_add_sum)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Syntax.DynamicTypes (dtyp)

/-- **`nusw`/`nuw` without `inbounds` off the null block**: Vellvm's wrap checks on the address
modulo `2^64` are LLVM2Lean's `gepNoOverflow` plus `addrOk` on the null block's offset, so both sides
give poison, or both move the pointer by the same offset. -/
theorem gep_null_noinb_strict (o : FVM.Orc) (st : StG Mem) (ι : Equiv.Bridge.PtrMap)
    (fl : Vellvm.Syntax.LLVMAst.gep_flags) (hin : fl.gep_inbounds = false)
    (hfl : (fl.gep_nusw || fl.gep_nuw) = true)
    (dt : dtyp) (t : Ty) (addr : Z) (vs : List dvalue)
    (js : List ((w : Nat) × PVal w)) (hidx : ListRel GepIdxRel vs js)
    (steps : List (Z × Z)) (bits : List (Int × Bool × Bool))
    (hsteps : gep_steps dt vs = .raise_ret (some steps)) (hb : idxBits js = some bits)
    (hts : termsE t (bits.map (·.1)) = .ok (steps.map tterm))
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok (steps.map uterm))
    (hS4 : ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ (s.1.toInt < 2^63 ∨ s.2.toInt = 1))
    (hbnd : ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hz : (bits.map (·.1)).all (· == 0) = false) :
    Equiv.Ops.ResultRel.Strict ι ptrT (eval_gep fl dt (vptr (addr, some [])) vs)
      ((Equiv.Ops.runMG o (gep (Equiv.Corr.gepTr fl) t (.val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) js 0) st).map
        .ptr) := by
  have htf := trunc_all false _ _ bits hidx hb
  have htt := trunc_all true _ _ bits hidx hb
  simp only [Bool.false_eq_true, ite_false, ite_true] at htf htt
  rw [eval_gep_steps _ dt _ _ steps hsteps]
  cases htv : gep_trunc_violated fl vs
  rotate_left
  · simp only [Bool.or_true, ite_true]
    rw [gep_trunc_poisonL o st _ t _ _ bits hb (by
      simp only [gep_trunc_violated, htf, htt] at htv; exact htv)]
    exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  have hA : (addr % Z.pow 2 gep_index_bits).toInt = addr.toInt % 2^64 := by
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [pow64_toInt']; omega), pow64_toInt']
  have hoff : ((BitVec.ofInt 64 addr.toInt).toNat : Int) = addr.toInt % 2^64 := by
    rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]; rfl
  have hnusw := nusw_ok_eq steps (addr % Z.pow 2 gep_index_bits) 0 hS4
  have hnuw := nuw_ok_eq steps (addr % Z.pow 2 gep_index_bits) 0 hbnd
  rw [hA] at hnusw hnuw
  have hz0 : (0 : Z).toInt = 0 := rfl
  rw [hz0, psFrom_zero] at hnusw hnuw
  have hrun := gep_null_noinbL o st (Equiv.Corr.gepTr fl) (by simpa [Equiv.Corr.gepTr] using hin)
    (by simpa [Equiv.Corr.gepTr] using hfl) t (BitVec.ofInt 64 addr.toInt) js bits _ _ hb
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, htf, htt, hin, Bool.false_or] at h'
      simp only [Equiv.Corr.gepTr] at h
      rw [h] at h'
      cases hall : bits.all (·.2.1)
      · rw [hall] at h'; cases h'
      · rfl)
    (fun h => by
      have h' := htv
      simp only [gep_trunc_violated, htf, htt] at h'
      simp only [Equiv.Corr.gepTr] at h
      rw [h] at h'
      cases hall : bits.all (·.2.2)
      · rw [hall] at h'; simp at h'
      · rfl)
    hts hus hz
  rw [hrun, hoff]
  have hviol : gep_flags_violated fl addr steps =
      !(gepNoOverflow (Equiv.Corr.gepTr fl) (steps.map tterm) (steps.map uterm) &&
        (!(Equiv.Corr.gepTr fl).nusw ||
          (partialSums (steps.map tterm)).all (fun s => inU64 (addr.toInt % 2^64 + s))) &&
        (!(Equiv.Corr.gepTr fl).nuw ||
          (partialSums (steps.map uterm)).all (fun s => inU64 (addr.toInt % 2^64 + s)))) := by
    simp only [gep_flags_violated, hnusw, hnuw, hin, Bool.false_or, Bool.false_and, Bool.or_false,
      gepNoOverflow, Equiv.Corr.gepTr]
    generalize (steps.map tterm).all inI64 = a1
    generalize (partialSums (steps.map tterm)).all inI64 = a2
    generalize (partialSums (steps.map tterm)).all (fun s => inU64 (addr.toInt % 2^64 + s)) = a3
    generalize (steps.map uterm).all inU64 = b1
    generalize (partialSums (steps.map uterm)).all inU64 = b2
    generalize (partialSums (steps.map uterm)).all (fun s => inU64 (addr.toInt % 2^64 + s)) = b3
    cases fl.gep_nusw <;> cases fl.gep_nuw <;> cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;>
      cases b2 <;> cases b3 <;> rfl
  rw [hviol]
  generalize (gepNoOverflow (Equiv.Corr.gepTr fl) (steps.map tterm) (steps.map uterm) &&
        (!(Equiv.Corr.gepTr fl).nusw ||
          (partialSums (steps.map tterm)).all (fun s => inU64 (addr.toInt % 2^64 + s))) &&
        (!(Equiv.Corr.gepTr fl).nuw ||
          (partialSums (steps.map uterm)).all (fun s => inU64 (addr.toInt % 2^64 + s)))) = c
  cases c
  · exact .val _ _ (.poison ptrT (.ptr 0) rfl)
  · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false, ite_true, Except.map]
    refine .val _ _ (.ptr _ _ ?_)
    have := Equiv.Ops.ptrRel_shift ι (addr, some []) (.val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩)
      (.nullBlock addr) (Vellvm.Semantics.Operations.Gep.gep_offset steps) ((steps.map tterm).foldl (· + ·) 0)
      (by rw [foldl_add_sum, gep_offset_toInt]; simp only [Equiv.Ops.vsum, Int.zero_add]; rfl)
    simp only [Equiv.Ops.shiftP, Equiv.Ops.ofInt_toNat_add] at this
    rw [← hoff, Equiv.Ops.ofInt_toNat_add]
    exact this
end

/-! #### F3's memory types have positive strides and struct offsets past field 0 (`memTyL`, D-0044):
all-zero `gep` terms come from all-zero indices. -/

theorem allocSize_pos_of_memTyL {t : Ty} (h : Equiv.Corr.memTyL t = true) : 0 < t.allocSize := by
  have := Equiv.Corr.memTyL_storeSize_pos h
  have := LLVM2Lean.IR.le_alignTo t.layout.storeSize t.layout.align
  simp only [Ty.allocSize, Layout.allocSize, Ty.storeSize] at *; omega

theorem fieldOffsetsFrom_ge : ∀ (fs : List Ty) (off n o : Nat), Equiv.Corr.memTyLL fs = true →
    (Ty.fieldOffsetsFrom false fs off)[n]? = some o → off + n ≤ o
  | [], _, _, _, _, h => by simp [Ty.fieldOffsetsFrom] at h
  | t :: ts, off, n, o, hm, h => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at hm
    have hp := allocSize_pos_of_memTyL hm.1
    have ha := LLVM2Lean.IR.le_alignTo off (t.fieldAlign false)
    cases n with
    | zero => simp [Ty.fieldOffsetsFrom] at h; omega
    | succ n =>
      simp only [Ty.fieldOffsetsFrom, List.getElem?_cons_succ] at h
      have := fieldOffsetsFrom_ge ts _ n o hm.2 h
      omega

theorem memTyLL_get : ∀ (fs : List Ty) (n : Nat) (e : Ty), Equiv.Corr.memTyLL fs = true →
    fs[n]? = some e → Equiv.Corr.memTyL e = true
  | [], _, _, _, h => by simp at h
  | t :: ts, n, e, hm, h => by
    simp only [Equiv.Corr.memTyLL, Bool.and_eq_true] at hm
    cases n with
    | zero => simp at h; subst h; exact hm.1
    | succ n => exact memTyLL_get ts n e hm.2 (by simpa using h)

theorem walkE_zero : ∀ (t : Ty) (is ts : List Int), Equiv.Corr.memTyL t = true →
    Equiv.Ops.walkE t is = .ok ts → (∀ x ∈ ts, x = 0) → ∀ i ∈ is, i = 0
  | _, [], _, _, _, _ => by simp
  | t, i :: is, ts, hm, h, h0 => by
    match t, hm with
    | .arr n e, hm =>
      simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE e is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := allocSize_pos_of_memTyL hm.2
        have hi : i * e.allocSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero e is ts' hm.2 hw (fun x hx => h0 x (by simp [hx])) j hj
    | .vec n (.int w), hm =>
      simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      cases hw : Equiv.Ops.walkE (.int w) is with
      | error _ => rw [hw] at h; cases h
      | ok ts' =>
        rw [hw] at h; cases h
        have hp := Equiv.Corr.memTyL_storeSize_pos (t := .int w) (by simpa [Equiv.Corr.memTyL] using hm.2)
        have hi : i * (Ty.int w).storeSize = 0 := h0 _ (by simp)
        have : i = 0 := by
          rcases Int.mul_eq_zero.mp hi with h | h
          · exact h
          · omega
        intro j hj; simp at hj; rcases hj with rfl | hj
        · exact this
        · exact walkE_zero (.int w) is ts' (by simpa [Equiv.Corr.memTyL] using hm.2) hw
            (fun x hx => h0 x (by simp [hx])) j hj
    | .struct false fs, hm =>
      simp only [Equiv.Corr.memTyL, Bool.and_eq_true] at hm
      simp only [Equiv.Ops.walkE] at h
      rcases h1 : fs[i.toNat]? with _ | e <;> rcases h2 : (Ty.fieldOffsets false fs)[i.toNat]? with _ | o <;>
        simp only [h1, h2] at h
      · cases h
      · cases h
      · cases h
      by_cases hi0 : 0 ≤ i
      · simp only [hi0, ite_true] at h
        cases hw : Equiv.Ops.walkE e is with
        | error _ => rw [hw] at h; cases h
        | ok ts' =>
          rw [hw] at h; cases h
          have ho : (o : Int) = 0 := h0 _ (by simp)
          have hge := fieldOffsetsFrom_ge fs 0 i.toNat o hm.2 h2
          have : i = 0 := by omega
          intro j hj; simp at hj; rcases hj with rfl | hj
          · exact this
          · exact walkE_zero e is ts' (memTyLL_get fs _ e hm.2 h1) hw
              (fun x hx => h0 x (by simp [hx])) j hj
      · simp only [hi0, ite_false] at h; cases h
    | .int _, hm => simp [Equiv.Ops.walkE] at h
    | .struct true _, hm | .void, hm | .byte _, hm | .fp _, hm | .ptr _, hm =>
      simp [Equiv.Corr.memTyL] at hm
    | .vec _ .void, hm | .vec _ (.byte _), hm | .vec _ (.fp _), hm | .vec _ (.ptr _), hm
    | .vec _ (.vec _ _), hm | .vec _ (.arr _ _), hm | .vec _ (.struct _ _), hm =>
      simp [Equiv.Corr.memTyL] at hm

theorem termsE_zero {t : Ty} {is ts : List Int} (hm : Equiv.Corr.memTyL t = true)
    (h : Equiv.Ops.termsE t is = .ok ts) (h0 : ∀ x ∈ ts, x = 0) : is.all (· == 0) = true := by
  rw [List.all_eq_true]; intro i hi; simp only [beq_iff_eq]
  cases is with
  | nil => simp at hi
  | cons i0 is =>
    simp only [Equiv.Ops.termsE] at h
    cases hw : Equiv.Ops.walkE t is with
    | error _ => rw [hw] at h; cases h
    | ok ts' =>
      rw [hw] at h; cases h
      have hp := allocSize_pos_of_memTyL hm
      have hi0 : i0 * t.allocSize = 0 := h0 _ (by simp)
      have : i0 = 0 := by
        rcases Int.mul_eq_zero.mp hi0 with h | h
        · exact h
        · omega
      simp at hi; rcases hi with rfl | hi
      · exact this
      · exact walkE_zero t is ts' hm hw (fun x hx => h0 x (by simp [hx])) i hi
end NF

section GD
open LLVM2Lean.IR
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_offset gep_index)
open Equiv.Ops (GepOk GepIdxRel LayoutAgree idxBits termsE tterm uterm vptr ptrT gep_flags_in_object_memRel)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Syntax.DynamicTypes (dtyp)

omit [Who] in
theorem sum_nonneg' : ∀ (l : List Int), (∀ y ∈ l, 0 ≤ y) → 0 ≤ l.sum
  | [], _ => by simp
  | y :: l, h => by
    simp only [List.sum_cons]
    have := sum_nonneg' l (fun z hz => h z (by simp [hz])); have := h y (by simp); omega

omit [Who] in
theorem mem_le_psum (l : List Int) (h0 : ∀ y ∈ l, 0 ≤ y) (x : Int) (hx : x ∈ l) :
    ∃ p ∈ partialSums l, x ≤ p := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  refine ⟨((a ++ x :: b).take (a.length + 1)).sum, partialSums_take _ _ (by omega) (by simp), ?_⟩
  have ha := sum_nonneg' a (fun y hy => h0 y (by simp [hy]))
  have e : (a ++ x :: b).take (a.length + 1) = a ++ [x] := by
    clear h0 hx ha; induction a <;> simp_all
  rw [e, List.sum_append]; simp; omega

end GD

/-- `opOkD3`'s `gep` clause has `!idxs.isEmpty` (`gep_noidx`, D-0051). -/
theorem gep_idxs_ne_nil {fl : gep_flags} {dt pt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    (hF : opOkD3 false (.OP_GetElementPtr fl dt (pt, e) idxs) = true) : idxs ≠ [] := by
  rintro rfl; simp [opOkD3, Equiv.Corr.opOkD] at hF

omit [Who] in
open Equiv.Bridge (toTy? toTyList?) in
theorem toTyList_get_rev : ∀ (dts : List dtyp) (ts : List LLVM2Lean.IR.Ty), toTyList? dts = some ts →
    ∀ (n : Nat) t', ts[n]? = some t' → ∃ e, dts[n]? = some e ∧ toTy? e = some t'
  | [], ts, h, n, t', ht => by simp [toTyList?] at h; subst h; simp at ht
  | d :: ds, ts, h, n, t', ht => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨t, htd, ts', hts, rfl⟩ := h
    cases n with
    | zero => simp at ht; subst ht; exact ⟨d, rfl, htd⟩
    | succ n => simpa using toTyList_get_rev ds ts' hts n t' (by simpa using ht)

omit [Who] in
theorem fieldIdx_lt {w : Nat} (k : BitVec w) (hw : w = 32)
    (hs : (k.signExtend 64).toInt = k.toNat) : k.toNat < 2 ^ 31 := by
  subst hw
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond] at hs
  split at hs <;> omega

omit [Who] in
/-- A constant struct index: the value Vellvm reads for an `iN` operand that LLVM2Lean reads as
the field number `k` (`Opd.fieldIdx?`) is the `i32` `k`, below `2^31`. -/
theorem fieldIdx_val {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} {sz : positive}
    {e : exp dtyp} {o : LLVM2Lean.IR.Opd} {k : Nat} {v : dvalue}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e o) (hk : o.fieldIdx? = some k)
    (hv : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e = some v) :
    ∃ i : Integers.bit_int 32, v = .DVALUE_Base (.DVALUE_I 32 i) ∧
      Z.to_nat (Integers.unsigned 32 i) = k ∧ k < 2 ^ 31 := by
  cases hO with
  | loc => simp [LLVM2Lean.IR.Opd.fieldIdx?] at hk
  | const hK =>
    simp only [LLVM2Lean.IR.Opd.fieldIdx?] at hk
    cases hK with
    | @int _ x =>
      simp only [LLVM2Lean.IR.Const.fieldIdx?] at hk
      split at hk
      · rename_i hc
        obtain ⟨h32, hs⟩ := hc
        have hsz : sz = 32 := Pos.toNat_inj (by rw [h32]; rfl)
        subst hsz
        cases hk
        refine ⟨_, by cases hv; rfl, ?_, fieldIdx_lt _ h32 hs⟩
        show Z.to_nat (Integers.unsigned 32 (Integers.repr 32
          (Vellvm.Semantics.Attributes.denote_int_syntax x))) = _
        rw [Equiv.Bridge.Num.Z_to_nat_toNat, Equiv.Bridge.Int.unsigned_repr_toInt]
        simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]; rfl
      · cases hk
    | bool => simp [LLVM2Lean.IR.Const.fieldIdx?] at hk
    | undef => simp [LLVM2Lean.IR.Const.fieldIdx?] at hk
    | poison => simp [LLVM2Lean.IR.Const.fieldIdx?] at hk
    | zero ht hz =>
      cases hz with
      | zero => simp [LLVM2Lean.IR.Const.fieldIdx?] at hk
      | null => cases ht
      | int w =>
        cases ht
        simp only [LLVM2Lean.IR.Const.fieldIdx?] at hk
        split at hk
        · rename_i hc
          have hsz : sz = 32 := Pos.toNat_inj (by rw [hc.1]; rfl)
          subst hsz
          cases hk
          refine ⟨Integers.repr 32 0, ?_, ?_, by simp⟩
          · simp [atomVal3, Equiv.Sim.InstrF2.atomVal2, default_dvalue_of_dtyp,
              default_dvalue_base_of_dtyp_base, default_dvalue_of_dtyp_i] at hv
            exact (Option.some.inj hv).symm
          · rw [Equiv.Bridge.Num.Z_to_nat_toNat, Equiv.Bridge.Int.unsigned_repr_toInt]; rfl
        · cases hk

omit [Who] in
open Equiv.Bridge (toTy? toTyList?) in
/-- The path after the first index: `Ty.gepPathOk` on LLVM2Lean's field numbers, with the layouts
agreeing, gives Vellvm's `GepPathOk` on the index values. -/
theorem gepPathOk_of_wf {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} :
    ∀ {idxs : List (dtyp × exp dtyp)} {is : List (Nat × LLVM2Lean.IR.Opd)} {vs : List dvalue}
      {js : List ((w : Nat) × LLVM2Lean.IR.PVal w)} {dt : dtyp} {t : LLVM2Lean.IR.Ty},
    toTy? dt = some t → Equiv.Ops.layoutOk? dt = true →
    Equiv.Corr.GepIdxsRel m sc idxs is →
    idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs →
    LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js →
    t.gepPathOk (is.map (·.2.fieldIdx?)) = true → Equiv.Ops.GepPathOk dt vs
  | [], [], vs, js, dt, t, _, _, .nil, hvs, _, _ => by
    simp at hvs; subst hvs; exact .nil dt
  | _ :: _, _ :: _, vs, js, dt, t, ht, hl, .cons hO hr, hvs, hj, hp => by
    rename_i es os sz e o
    simp only [List.mapM_cons, bind_pure_comp] at hvs
    cases hv1 : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e with
    | none => simp [hv1] at hvs
    | some v =>
    cases hv2 : es.mapM (fun (t, x) => atomVal3 l (some t) x) with
    | none => simp [hv1, hv2] at hvs
    | some vs' =>
    simp [hv1, hv2] at hvs; subst hvs
    cases hj with
    | @cons _ _ _ js' hv hj' =>
    cases dt with
    | DTYPE_Base b =>
      exfalso
      cases b <;> simp [toTy?] at ht <;> (try subst ht) <;>
        (try simp [LLVM2Lean.IR.Ty.gepPathOk] at hp)
      rename_i fv
      cases hf : Equiv.Bridge.fpTy? fv <;> simp [hf] at ht
      subst ht; simp [LLVM2Lean.IR.Ty.gepPathOk] at hp
    | DTYPE_Array vec n de =>
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, hix⟩, hle⟩ := hl
      have hpe : ∃ te, toTy? de = some te ∧ te.gepPathOk (os.map (·.2.fieldIdx?)) = true := by
        cases vec <;> simp only [toTy?] at ht <;>
          (cases hte : toTy? de <;> simp [hte] at ht; subst ht) <;>
          simp [LLVM2Lean.IR.Ty.gepPathOk] at hp
        · exact ⟨_, rfl, hp⟩
        · exact ⟨_, rfl, hp.2⟩
      obtain ⟨te, hte, hpe⟩ := hpe
      have ih := gepPathOk_of_wf hte hle hr hv2 hj' hpe
      cases hv with
      | int sz' i => exact .arr vec n de sz' i _ hix ih
      | poison sz' => exact .poison _ _ hix (.inl ⟨vec, n, de, rfl⟩)
    | DTYPE_Struct pk dts =>
      simp only [Equiv.Ops.layoutOk?, Bool.and_eq_true] at hl
      obtain ⟨⟨_, _⟩, hle⟩ := hl
      simp only [toTy?] at ht
      cases hts : toTyList? dts with
      | none => simp [hts] at ht
      | some ts =>
      simp [hts] at ht; subst ht
      simp only [List.map_cons] at hp
      cases hk : o.fieldIdx? with
      | none => simp [hk, LLVM2Lean.IR.Ty.gepPathOk] at hp
      | some k =>
      simp only [hk, LLVM2Lean.IR.Ty.gepPathOk] at hp
      cases htk : ts[k]? with
      | none => simp [htk] at hp
      | some tk =>
      simp only [htk] at hp
      obtain ⟨de, hde, hdt⟩ := toTyList_get_rev dts ts hts k tk htk
      obtain ⟨i, rfl, hik, hk31⟩ := fieldIdx_val hO hk hv1
      have ih := gepPathOk_of_wf hdt (Equiv.Ops.layoutOkList_get dts hle k de hde) hr hv2 hj' hp
      exact .struct pk dts i de _ (by rw [hik]; exact hde) (by rw [hik]; exact hk31) ih

omit [Who] in
/-- **`gepOk_of_wf`** (formerly a named gap): LLVM2Lean's `shapeOk` (`Ty.gepPathOk` on the
constant field numbers) and the layouts agreeing (`LayoutAgree`) give Vellvm's `GepOk` on the index
values: the first index is an integer or poison (`GepIdxRel`), a struct index is an `i32` constant
below `2^31` naming a field (`fieldIdx_val`), an array or vector index is any integer or poison
(`gepPathOk_of_wf`). `hidx` (from `gep_idxs3`) gives the shape of a local index's value. -/
theorem gepOk_of_wf {m : Module} {sc : Equiv.Corr.Scope} {l : local_env} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {idxs : List (dtyp × exp dtyp)} {is : List (Nat × LLVM2Lean.IR.Opd)} {vs : List dvalue}
    {js : List ((w : Nat) × LLVM2Lean.IR.PVal w)}
    (hlay : Equiv.Ops.LayoutAgree dt t) (_hd : Equiv.Corr.memTyD dt = true)
    (hIs : Equiv.Corr.GepIdxsRel m sc idxs is)
    (hvs : idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js)
    (hpath : t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true) (hne : idxs ≠ []) :
    Equiv.Ops.GepOk dt vs := by
  cases hIs with
  | nil => exact absurd rfl hne
  | @cons sz e o es os _ hr =>
    simp only [List.mapM_cons, bind_pure_comp] at hvs
    cases hv1 : atomVal3 l (some (.DTYPE_Base (.DTYPE_I sz))) e with
    | none => simp [hv1] at hvs
    | some v =>
    cases hv2 : es.mapM (fun (t, x) => atomVal3 l (some t) x) with
    | none => simp [hv1, hv2] at hvs
    | some vs' =>
    simp [hv1, hv2] at hvs; subst hvs
    cases hidx with
    | cons hv hj =>
    refine ⟨v, vs', rfl, ?_, gepPathOk_of_wf hlay.1 hlay.2 hr hv2 hj (by simpa using hpath)⟩
    cases hv with
    | int sz' i => exact .inl ⟨sz', i, rfl⟩
    | poison => exact .inr rfl

/-- **The core of F3's `getelementptr`**: on an address of `addr_opd3` and indices both sides
walk (`GepOk`), a `gep` `GepExcused` does not excuse gives related results (`ResultRel.Strict`),
and LLVM2Lean's pointer is never provenance-free. -/
theorem gep_core3 {μ : MemMap} {σ : VState} {s : St} {fl : gep_flags} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {a : dvalue} {w : PPtr} {vs : List dvalue} {js : List ((w : Nat) × PVal w)} (o : Orc)
    (hM : MemF3 μ σ s.mem) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : Equiv.Corr.memTyD dt = true)
    (hbnd : ∀ steps, gep_steps dt vs = .raise_ret (some steps) →
      ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hc : AddrCase μ s.mem a w) (hne : ¬ GepExcused μ s.mem fl dt a vs) :
    Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (eval_gep fl dt a vs)
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s).map .ptr) ∧
    ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = .ok q →
      Equiv.Whole.RelF3.valNoprov (.ptr q) = false := by
  refine ⟨?_, fun q hq => ?_⟩
  rotate_left
  · 
    have hP : ProvOut (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) := by
      rcases hc with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, -, -, rfl, -⟩
      · exact provOut_gep_poison _ _ _
      · exact provOut_gep _ _ _ _
      · exact provOut_gep _ _ _ _
    have := hP.2 o s q hq
    cases q with
    | noprov a r so st => exact (this a r so st rfl).elim
    | _ => rfl
  rcases gep_setup hlay hidx hok with ⟨hsn, hbn⟩ |
    ⟨steps, bits, hsteps, hb, hts, hus, hS4, hS6, hZimp⟩
  · rw [gep_poisonL' o s _ t js hbn w]
    rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -⟩
    · simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  rcases hc with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · rw [gep_poisonL o s _ t js bits _ _ hb hts hus]
    simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.nullBlock addr) vs js hidx steps bits hsteps hb hts hus
        hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      by_cases hin : fl.gep_inbounds = true
      · have ha0 : addr.toInt = 0 := by
          refine Classical.byContradiction fun h0 => hne (.inr ⟨hin, hazV, addr, steps, rfl, h0, hsteps⟩)
        obtain rfl : addr = 0 := Equiv.Bridge.Num.Z_toInt_inj (by rw [ha0]; rfl)
        by_cases hnz : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt * sz.toInt ≠ 0
        · have h := Equiv.Ops.gep_inbounds_null_poison o s μ.ι (Equiv.Corr.gepTr fl) hin dt t hlay (some [])
            vs js hidx hok steps hsteps hnz
          have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
          rw [e] at h
          have e0 : (⟨0, BitVec.ofInt 64 (0 : Z).toInt, []⟩ : LLVM2Lean.IR.Ptr) = LLVM2Lean.IR.Ptr.null := rfl
          rw [e0, h.1, h.2]
          exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
        · refine absurd (termsE_zero (Equiv.Corr.tyRel_memTyL (Equiv.Bridge.toTy?_sound hlay.1) hd) hts
            (fun x hx => ?_)) hz
          simp only [List.mem_map] at hx
          obtain ⟨⟨k, sz⟩, hs, rfl⟩ := hx
          exact Classical.byContradiction fun h => hnz ⟨k, sz, hs, h⟩
      · exact gep_null_noinb_strict o s μ.ι fl (Bool.eq_false_iff.mpr hin) (by simpa [hin] using hfl)
          dt t addr vs js hidx steps bits hsteps hb hts hus hS4 (hbnd steps hsteps) (Bool.eq_false_iff.mpr hz)
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.nullBlock addr) vs js hidx hok
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.alloc addr aid b base hι) vs js hidx steps bits hsteps
        hb hts hus hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · obtain ⟨addr0, aid0, b0, base0, k, heq, hι0, hk, -⟩ := hlive
      simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [hι] at hι0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι0)
      have hbase := hM.vab.base aid b base k hι hk
      have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      have hin : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps = true := by
        cases hg : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps
        · exact (hne (.inl ⟨hfl, addr, aid, b, base, k, steps, rfl, hι, hk, hsteps, .inr hg⟩)).elim
        · rfl
      rw [hazV] at hin
      simp only [Equiv.Whole.RunHypF3.gepInObject, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hin
      obtain ⟨⟨⟨hoff1, hoff2⟩, hts'⟩, hus'⟩ := hin
      have hpart : ∀ j ≤ steps.length,
          0 ≤ addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ∧
          addr.toInt - base.toInt + (gep_offset (steps.take j)).toInt ≤ k.size := by
        intro j hj
        rw [Equiv.Ops.gep_offset_toInt, ← Equiv.Ops.tterm_take_sum]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [List.take_zero, List.map_nil, List.sum_nil, Int.add_zero]; exact ⟨hoff1, hoff2⟩
        · have hm := partialSums_take (steps.map Equiv.Ops.tterm) j hj1 (by simpa using hj)
          have := hts' _ hm
          simpa using this
      have hnuwIdx : (Equiv.Corr.gepTr fl).nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1 := by
        intro hnuw s0 hs0
        refine Classical.byContradiction fun hcon0 => ?_
        have hcon : s0.1.toInt < 0 ∧ s0.2.toInt = 1 := by
          simp only [not_or, Int.not_le, ne_eq, Decidable.not_not] at hcon0; exact hcon0
        have hu := hus'.resolve_left (by simp only [Equiv.Corr.gepTr] at hnuw; simp [hnuw])
        have hnn : ∀ y ∈ steps.map (fun (x : Z × Z) => x.1.toInt % 2 ^ 64 * x.2.toInt), 0 ≤ y := by
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Int.mul_nonneg (Int.emod_nonneg _ (by decide)) (hS6 x hx)
        obtain ⟨p, hp, hle⟩ := mem_le_psum _ hnn (s0.1.toInt % 2 ^ 64 * s0.2.toInt)
          (List.mem_map.mpr ⟨s0, hs0, rfl⟩)
        have h1 := hu p hp
        have hk0 := (hS4 s0 hs0).1
        rw [hcon.2, Int.mul_one] at hle
        have : s0.1.toInt % 2 ^ 64 = s0.1.toInt + 2 ^ 64 := by omega
        omega
      have := Equiv.Ops.gep_flags_in_object_memRel o s μ σ hM.inv.rel (Equiv.Corr.gepTr fl) dt t hlay addr aid b base hι
        k hk hbase ⟨hoff1, hoff2⟩ vs js hidx hok steps hsteps hpart hnuwIdx
      have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
      rw [e] at this
      exact this
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.alloc addr aid b base hι) vs js hidx hok

/-- **`gep_sim3`, proved**. The address operand
(`addr_opd3`) is poison, a pointer with empty provenance (`null`, or a `getelementptr` off it), or
a live stack pointer; the indices are F3 atoms (`gep_idxs3`). A `gep` that `GepExcused` excuses
is alternative 3; every other one is `gep_core3`'s strict agreement (ok with a `ValRel` pointer
whose leaves keep `LocalsLive`, or UB on both sides). -/
theorem gep_sim3' {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : opOkD3 false (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ []) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] := by
  have hne := gep_idxs_ne_nil hF
  cases hI with
  | @gep _ _ _ _ t p is ht hO hIs => ?_
  have hok : Equiv.Corr.memTyD dt = true ∧ Equiv.Corr.atomD3 e = true ∧
      idxs.all (fun (ti, i) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 i) = true := by
    simp only [opOkD3, Equiv.Corr.ptrD, Bool.and_true] at hF
    simp [Equiv.Corr.opOkD, Bool.and_eq_true] at hF
    exact ⟨hF.1.1.1.1, hF.1.1.1.2, by simpa using hF.1.2⟩
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hci : ∀ q ∈ is, LLVM2Lean.IR.Opd.check m Γ q.2 (.int q.1) = .ok () := fun q hq =>
    hwo _ (by simp only [LLVM2Lean.IR.Inst.opdTys, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩)
  have hsh' : t.sized = true ∧ t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    exact ⟨hsh.1, by simpa [List.map_drop] using hsh.2.2⟩
  have hlay := layAgree_of ht hok.1 hsh'.1
  obtain ⟨av, w, hav, hpw, hcase⟩ := addr_opd3 hE hO hok.2.1 hL hxa hc
  obtain ⟨vs, js, hvs, hjs, hidx⟩ := gep_idxs3 hE hIs hok.2.2 hci
  have hgok := gepOk_of_wf hlay hok.1 hIs hvs hidx hsh'.2 hne
  by_cases hex : GepExcused μ s.mem fl dt av vs
  · exact excused_rest_here hE hM hL hfr ⟨av, vs, hav, hvs, hex⟩
  obtain ⟨hrel, hnp⟩ := gep_core3 o hM hlay hidx hgok hok.1
    (fun _ h => Equiv.Corr.GepSizeF3.gepStepBound_of_opOkD3 hF hgok h) hcase hex
  have hV : ∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l →
      ITree.bind (denote_code [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va)
          (fun _ => kv ()) := by
    intro T O r va kv st _ _
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  have hL2 := fun call tm rest =>
    blockStep_gep cfg m call f fn lb tm ρ rest (Equiv.Corr.gepTr fl) t p is w js o s hpw hjs
  generalize hR : Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = R at hrel hnp hL2
  generalize hG : Vellvm.Semantics.Operations.Gep.eval_gep fl dt av vs = G at hrel
  cases R with
  | error e' =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.error e' : Except Outcome Val) = E at hrel
    cases hrel with
    | ub msg why =>
      cases hE'
      refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
      · intro T O r _hU _hI va kv st h1 h2
        rw [hV r va kv st h1 h2]
        exact VRun_gep_ub r x fl dt e idxs md va _ st av vs msg (by rw [h2]; exact hav)
          (by rw [h2]; exact hvs) hG
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
    | oom msg =>
      cases hE'
      exact absurd hG (eval_gep_ne_oom fl dt av vs hgok msg)
    | val => cases hE'
  | ok q =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.ok (Val.ptr q) : Except Outcome Val) = E at hrel
    cases hrel with
    | ub => cases hE'
    | oom => cases hE'
    | val v w' hval =>
      cases hE'
      have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx Equiv.Bridge.TyRel.ptr hval
      refine .inl ⟨μ, Maps.add x v l, ρ.push (.ptr q), σ, s, MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
      · exact hL.add (fun _ p hp => gep_ptrIn hcase hG p hp) (hnp q rfl)
      · exact AllocaNew.refl _ _ _ _
      · exact AllocaFresh.single (fun _ _ h => by cases h)
      · exact CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩)
      · intro fs fr h; exact ⟨fr, h⟩
      · exact LFrameStep.refl hfr
      · intro T O r va kv st h1 h2
        rw [hV r va kv st h1 h2]
        have := VRun_gep_ok r x fl dt e idxs md va (fun _ => kv ()) st av v vs (by rw [h2]; exact hav)
          (by rw [h2]; exact hvs) hG
        rw [h2] at this
        subst h1
        exact this
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest

end GB

end Equiv.Sim.InstrF3

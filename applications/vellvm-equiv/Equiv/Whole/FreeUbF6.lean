import Equiv.Whole.WalkLibF6
import Equiv.Sim.FreePoisonSite

/-!
# The undef/poison arm of F6's `free` site

`free`'s argument at an F6 head is any `ptr` operand (`FragmentF4.heapShapeD`/`freeShapeD`), not
only a local (`FreeSim4.freeCallOk`). This file covers the arm where that operand's Vellvm value
is `poison`: a local holding `poison`, or the literal `undef` or `poison` (Vellvm reads both as
`poison_of_dtyp ptr`, `VInstr.denote_exp'_undef`; LLVM2Lean's `Const.eval` gives
`Val.poisonOf (.ptr 0) = .ptr .poison`, `Sem/Operand.lean:815`). Both sides raise UB: Vellvm's
`handle_free [poison]` (`MemHeap.free_poison`) and LLVM2Lean's `Libc.prelude` poison check
(`FreePoison.freeSite_poison`). UB holds on both sides for each of these operands, with no new
difference.

* `freeCallOkE`: `freeCallOk` with any operand in place of the local (the shape `freeShapeD`
  plus `plainCallD` and `callOkD5`'s annotations/bundles give, `freeCallOkE_of_callOkD5`).
  `freeCallOk_E`: `freeCallOk` implies it.
* `freeCall_ub4X`: `FreePoison.freeCall_poison4X` with `freeCallOkE` and an operand whose
  `atomVal` is `poison` (`hpois`). `OpdRel`'s local case is `freeCall_poison4X`'s; its constant
  case is `ConstRel.undef`/`.poison` at `TyRel ptr`, and every other `ConstRel` at `ptr`
  (`zeroinitializer`, `null`, a global or function name) has no `atomVal`, so `hpois` excludes it.
* `freeCall_ub6`: the same at `WalkLibF6.CodeSim6L` (any count and side condition), through its UB
  disjunct. `CodeSim4X`'s excused alternative is refuted as in `OtherIntrF6.libStep6_heap`:
  `ExcusedI4` at a call is `MallocBoundI` (false: the callee is `free`) or `MemIntrExcusedI`
  (false: `memIntr? "free" = none`), `RelF4.excusedI4_call`.

**Status:** proved. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (TyRel MemMap VState)
open Equiv.Corr (InstRel)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeUbF6

/-- **The shape of an F6 `free` call**: `FreeSim4.freeCallOk` with any operand `e` in place of the
local, `call void @f(ptr e)`, `immarg` attributes only, no operand bundle, `notail` markers only. -/
def freeCallOkE : instr_id × instr dtyp → Bool
  | (IVoid _, INSTR_Call (.DTYPE_Base .DTYPE_Void, EXP_Ident (ID_Global (Name _)))
      [((.DTYPE_Base .DTYPE_Pointer, _), pa)] anns obs) =>
      pa.all Equiv.Corr.memIntrAttrOk && obs.isEmpty && anns.all Equiv.Corr.memIntrAnnOk
  | _ => false

theorem freeCallOkE_parts {id : instr_id} {ins : instr dtyp} (h : freeCallOkE (id, ins) = true) :
    ∃ n fname e anns pa, id = .IVoid n ∧
      ins = INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns [] ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true := by
  unfold freeCallOkE at h
  split at h
  · rename_i n fname e pa anns obs heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hpa, rfl⟩, han⟩ := h
    exact ⟨n, fname, e, anns, pa, rfl, rfl, han, hpa⟩
  · cases h

/-- The operand a one-argument call passes. -/
def freeOpd? : instr dtyp → Option (exp dtyp)
  | INSTR_Call _ [((_, e), _)] _ _ => some e
  | _ => none

/-- `freeCallOk` (a local argument) is a `freeCallOkE`. -/
theorem freeCallOk_E {i : instr_id × instr dtyp} (h : Equiv.Sim.FreeSim4.freeCallOk i = true) :
    freeCallOkE i = true := by
  obtain ⟨id, ins⟩ := i
  obtain ⟨n, fname, x, anns, pa, rfl, rfl, han, hpa⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts h
  simp [freeCallOkE, han, hpa]

/-- **An F5/F6 `free` call is `freeCallOkE`**: `callOkD5`'s bundles and annotations with
`freeShapeD`'s shape (`InF5Facts.freeCallOk_of_callOkD5` without the local-argument premise). -/
theorem freeCallOkE_of_callOkD5 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : Equiv.Corr.callOkD5 names libs gl ha id ins = true)
    (hi : Equiv.Sim.HeapCallDec.callIntr? ins = some (string.ofString "free"))
    (hs : Equiv.Sim.HeapCallDecF4.freeShapeD (id, ins) = true) :
    freeCallOkE (id, ins) = true := by
  obtain ⟨t, args, anns, obs, rfl, -⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hi
  have hp := Equiv.Whole.InF5Facts.callOkD5_parts hc
  have hobs := hp.obsEmpty
  have hanns := hp.annsOk
  unfold Equiv.Sim.HeapCallDecF4.freeShapeD at hs
  split at hs
  · rename_i n pa e anns' obs' f' heq
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := heq
    simp only [Equiv.Sim.HeapCallDecF4.plainCallD, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    simp only [freeCallOkE, Bool.and_eq_true]
    exact ⟨⟨hs.1, hobs⟩, Equiv.Sim.HeapCallDecF4.anns_notail hanns hs.2⟩
  · cases hs

variable [Who]

open Equiv.Sim.FreeSim4 Equiv.Sim.FreePoison
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl CallTarget) in
/-- **`free` of a poison-valued operand at a real call site** (`FreePoison.freeCall_poison4X` with
`freeCallOkE`): the operand is a local holding `poison` or the literal `undef`/`poison`; both
sides raise UB, so `CodeSim4X` holds for any ok predicate `P` through its UB alternative. -/
theorem freeCall_ub4X {P : MemMap → local_env → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {ex : Option local_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hok : freeCallOkE (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hpois : ∃ e, freeOpd? ins = some e ∧
      atomVal l (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨n, fname, e, anns, pa, rfl, rfl, han, hpaI⟩ := freeCallOkE_parts hok
  obtain ⟨e', he', hlx⟩ := hpois
  simp only [freeOpd?, Option.some.injEq] at he'
  subst he'
  have hfn : fname = string.ofString "free" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_free
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "free" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "free") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "free" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .free := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "free" = some .free by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.ptr], .void, false⟩ := builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hnf, hpa0⟩ := hdecl d dc hd hb
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  have hat : a.ty = .ptr 0 := by generalize a.ty = u at hta; cases hta; rfl
  -- LLVM2Lean's operand evaluates to `ptr poison`
  have hev0 : (a.val.eval ρ : M Val).run o s = .ret [] (.ok (Val.ptr .poison), s) := by
    generalize hav : a.val = av at hO
    cases hO with
    | const hc =>
      cases hc with
      | undef ht =>
        cases ht
        simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_undef]; rfl
      | poison ht =>
        cases ht
        simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_poison]; rfl
      | zero _ _ => simp [atomVal] at hlx
      | null => simp [atomVal] at hlx
      | func _ _ => simp [atomVal] at hlx
      | global _ _ => simp [atomVal] at hlx
      | decl _ _ _ => simp [atomVal] at hlx
    | loc hsc =>
      rename_i x lvl
      simp only [atomVal] at hlx
      obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hsc
      rw [hlx] at hl; cases hl
      cases hv with
      | poison _ t h =>
      have hck := hops (a.val, a.ty) (by
        simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys])
      rw [hav, hat] at hck
      simp only [LLVM2Lean.IR.Opd.check, hΓ, FVM.FrontendKit.req] at hck
      have ht'0 : t' = .ptr 0 := by
        cases hq : (t' == LLVM2Lean.IR.Ty.ptr 0)
        · simp [hq] at hck
        · exact beq_iff_eq.1 hq
      subst ht'0
      obtain rfl := Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht' rfl
      rw [Equiv.Bridge.toTy?_complete ht'] at h
      cases h
      have hρ' : ρ[lvl]? = some (.ptr .poison) := hρ
      simp only [LLVM2Lean.IR.Opd.eval_loc hρ']
      rfl
  refine freeSite_poison4X n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
    _ anns md hint (by simpa using hpaI) hfa rfl (by simp [List.mapM_cons, hlx])
    d dc _ [a] cc hd hb hpa0 rfl (by rw [hdty]) (by simp [hpsa]) hra' hrt htk rfl ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
  subst hp
  exact hev0

open LLVM2Lean.IR (CallTarget Term) in
/-- **`free` of a poison-valued operand, F6** (`freeCall_ub4X` at `WalkLibF6.CodeSim6L`, any count
`k` and side condition `Side`): both sides raise UB. `CodeSim4X`'s excused alternative is refuted
(`RelF4.excusedI4_call`: `MallocBoundI` at `free`, or `memIntr? "free" = none`). -/
theorem freeCall_ub6 {k : Nat} {Side : MemMap → local_env → Env → VState → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {ex : Option local_id} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hok : freeCallOkE (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hpois : ∃ e, freeOpd? ins = some e ∧
      atomVal l (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    Equiv.Whole.WalkLibF6.CodeSim6L k Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((id, ins), md)] [.call c] wild Ad := by
  rcases freeCall_ub4X (P := fun _ _ _ => False) (ex := ex) cfg f fn lb o genv hE hI hlib hw hdc
      hok hdecl hpois with
    ⟨_, _, _, _, _, -, hf⟩ | ⟨msg, why, s', hV, hL⟩ |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, hpre, -, -, -, -, hex⟩
  · exact hf.elim
  · exact .inr ⟨msg, why, s', hV, hL⟩
  · exfalso
    have hpre1 : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons a t => simp at hpre
    subst hpre1
    simp only [List.nil_append, List.cons.injEq] at hpre
    obtain ⟨rfl, -⟩ := hpre
    obtain ⟨n0, fname, e0, anns0, pa0, -, rfl, -, -⟩ := freeCallOkE_parts hok
    have hfn : fname = string.ofString "free" := by
      simp only [Equiv.Whole.GlueF4.libIntr?,
        Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
      revert hlib
      cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
    subst hfn
    have hmf : Equiv.Whole.GlueF4.isMallocExp
        (.EXP_Ident (.ID_Global (.Name (string.ofString "free")))) = false := by decide +kernel
    rcases Equiv.Whole.RelF4.excusedI4_call hex with h | h
    · simp [Equiv.Sim.CodeSim4.MallocBoundI, hmf] at h
    · obtain ⟨_, _, _, _, _, _, _, _, hmi, -⟩ := h
      have h0 : Equiv.Corr.memIntr? (string.ofString "free") = none := by
        unfold Equiv.Corr.memIntr?; rw [Equiv.Sim.FreeSim4.lookup_free]
      rw [h0] at hmi; cases hmi

end Equiv.Whole.FreeUbF6

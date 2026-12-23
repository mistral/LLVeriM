import Equiv.Whole.FreeNoopF6
import Equiv.Whole.FreeZeroAddrF6

/-!
# F6's `free` of a zero-address pointer with provenance

The zero-address arm of `FreeSiteF6`'s `free` dispatch: `free`'s operand is a local whose Vellvm
value is `(addr, some [aid])` with `addr = 0`, e.g. `%q = getelementptr i8, ptr %p, i64 %n` with
`%n = sub 0, (ptrtoint %p)`. Both sides do nothing (D-0043's agreement):

* Vellvm's `handle_free` compares the address with `0`, ignoring the provenance, so it returns the
  state unchanged (`HeapSite.handle_free_zero`);
* LLVM2Lean's operand is `PtrRel.alloc`'s `.val ⟨b, ofInt (0 - base), []⟩`. Its address is
  `k.addr + (0 - base) = 0` when the block sits at Vellvm's base, i.e. `MemF6.addr`
  (`AddrAgreeNoArgv`), which needs `aid` not to be one of `argv`'s (`FreeZeroAddrF6.addr?_zero`).
  `Libc.freeChecked` then frees `Ptr.null`'s address: nothing
  (`FreeZeroAddrF6.freeSite_zeroAddr_run`).

`freeZeroSite_core6` is `FreeNoopF6.freeNullSite_core6` at a `.val q` whose address is `0` (`hz`)
instead of `Ptr.null`. `freeZeroCall_sim6` decodes the call as `FreeNoopF6.freeNullCall_sim6`
does, at a local holding `(addr, some [aid])` with `addr = 0` and `¬ ArgvAid aid` (`hzero`):
`EnvRel`'s `PtrRel` at `some [aid]` is `PtrRel.alloc`, and `addr?_zero` gives `hz`. The caller
(`FreeSiteF6.freeZeroProv_sim6`) gets `¬ ArgvAid aid` from `PtrOpStepF6.ArgvSealedOpd`.

**Status:** proved. All declarations use only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (LocalsLive6 CodeLeaf6)
open Equiv.Whole.FreeNoopF6 (VRun_free4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeZeroProvF6

/-! ## The declarations' facts (copies of `OtherIntrStepF6`'s helpers) -/

/-- `OtherIntrF6.heapDecl_of_declOk` (a copy: `FreeSiteF6` cannot import `OtherIntrStepF6`). `InF5Facts.heapDecl_walk5` from `declOkD` of the declarations. -/
theorem heapDecl_of_declOk6 {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module} (hC : Equiv.Corr.CorrWith ws q m)
    (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) := by
  have declRel : ∀ {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl}, m.decls[d]? = some dc →
      ∃ vd ∈ q.m_declarations, Equiv.Corr.DeclRel vd dc ∧ Equiv.Corr.declOkD vd = true := by
    intro d dc hd
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
    obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
    have hvd' : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
    exact ⟨vd, hvd', hr, hdo vd hvd'⟩
  have inert : ∀ vd, Equiv.Corr.declOkD vd = true → vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    intro vd h; simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨?_, ?_⟩
  · intro d dc hd
    obtain ⟨vd, -, hr, -⟩ := declRel hd
    exact hr.2.2.2.2.2.2
  · intro d dc hd _
    obtain ⟨vd, -, hr, hok⟩ := declRel hd
    exact ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok),
      Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩

/-- `OtherIntrF6.heapDeclFree_of_declOk` (a copy). `InF5Facts.heapDecl_walk5`'s `free` conjunct from `declOkD` of the declarations: a declaration
that LLVM2Lean binds to `free` is plain, not `nofree` (`declOkD`'s `free` clause) and has no
parameter attributes. -/
theorem heapDeclFree_of_declOk6 {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module}
    (hC : Equiv.Corr.CorrWith ws q m) (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    ∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {} := by
  intro d dc hd hb
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hok := hdo vd (List.mem_filter.1 hvd).1
  have hin : vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    have h := hok; simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr hin, ?_, Equiv.Sim.HeapDeclF4.paramAttrs_empty hr hok⟩
  apply Equiv.Sim.HeapDeclF4.declRel_not_nofree hr hin
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok
  have hn : vd.dc_name = Equiv.FragX.nm "free" := by
    rw [hr.1, Equiv.Sim.HeapDeclF4.name_free hb]; rfl
  simpa [hn] using hok.2

/-- `OtherIntrF6.heapEnv_of_declOk` (a copy). `InF5Facts.heapEnv_of_corr5`'s `malloc` and thread conjuncts from `declOkD` of the
declarations. -/
theorem heapEnv_of_declOk6 {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : LLVM2Lean.IR.Module} (hC : Equiv.Corr.CorrWith ws q m)
    (hdo : ∀ vd ∈ q.m_declarations, Equiv.Corr.declOkD vd = true) :
    m.replaces? .malloc = none ∧ m.mayRunThreads = false := by
  refine ⟨Equiv.Sim.HeapEnvF4.replaces_malloc m, ?_⟩
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  have h1 : (LLVM2Lean.IR.Target.x86 == .nvptx) = false := by decide
  rw [h1, Bool.false_or, List.any_eq_false]
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hk : Equiv.Sim.HeapEnvF4.keptName vd.dc_name = true := (List.mem_filter.1 hvd).2
  have hq : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  have hok : Equiv.Corr.declOkD vd = true := hdo vd hq
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [hr.1] at hk hl
  obtain ⟨f, hf⟩ := Equiv.Sim.HeapEnvF4.keptLib_pinned hl hk
  have hh := hr.2.2.2.2.2.2
  simp only [Equiv.Corr.heapDeclOk, hf, decide_eq_true_eq] at hh
  have hname : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
    unfold LLVM2Lean.IR.Decl.builtin? at hh
    exact (Option.filter_eq_some_iff.1 hh).1
  have hpt : LLVM2Lean.IR.Libc.Fn.ofName? "pthread_create" = none := by decide +kernel
  have hne : (dc.name == "pthread_create") = false := by
    cases h : (dc.name == "pthread_create")
    · rfl
    · rw [beq_iff_eq] at h; rw [h, hpt] at hname; cases hname
  have hef : dc.isEnvFrame = false := by simp [LLVM2Lean.IR.Decl.isEnvFrame, hh]
  rw [hne, hef]; decide

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `free` call at a zero address** (module docstring): `FreeNoopF6.freeNullSite_core6` with
LLVM2Lean's argument a `.val q` whose address is `0` (`hz`, `hev`) instead of `Ptr.null`, and
`FreeZeroAddrF6.freeSite_zeroAddr_run` for `freeSite_null_close`. Vellvm's argument is any pointer at
address `0` (`hdvs`, `h0`). Nothing changes but the instruction pointer and LLVM2Lean's `void` slot. -/
theorem freeZeroSite_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (pr : Option (List N)) (h0 : addr.toInt = 0) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))])
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .void)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (q : LLVM2Lean.IR.Ptr) (hz : (LLVM2Lean.IR.PPtr.val q).addr? s.mem = some 0)
    (hev : ∀ p ∈ largs.zip [.ptr (.val q)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    ∃ (ρ' : Env) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ l ρ' σ s' wild Ad ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int ∧ s'.addrs = s.addrs := by
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3, haddrs, htick⟩ :=
    Equiv.Whole.FreeZeroAddrF6.freeSite_zeroAddr_run m d dc q (largs.map (·.ty)) {} o s hd hb hrep
      hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hz
  obtain ⟨ρ', hok⟩ := FreeNoopF6.freeNoopSite_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb)
    (genv := genv) (cc := cc) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd addr pr h0 hl
    hdvs d dc fty largs hd hpa0 hty hva hret hat hra' hrt htk hlen _ hz hev s' hmc hm hac hk1 hk2 hk3 haddrs
  exact ⟨ρ', s', hok, htick, haddrs⟩

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
open Equiv.Sim.FreeSim4 in
/-- **F6's `free` call at a zero address with an allocation's provenance, decoded**
(`FreeNoopF6.freeNullCall_sim6` at a `FreeSiteF6.FreeZeroProvArg` operand outside `argv`): from
`InstRel`'s `call`, the call's shape, the declarations' facts and the operand, `freeZeroSite_core6`.
The operand is a local `y` whose Vellvm value is `(addr, some [aid])` with `addr = 0`; `EnvRel`'s
`PtrRel` at `some [aid]` is `PtrRel.alloc`, LLVM2Lean's `.val ⟨b, ofInt (addr - base), []⟩`, whose
address is `0` by `MemF6.addr` since `aid` is not one of `argv`'s (`FreeZeroAddrF6.addr?_zero`).
The conclusion is `CodeSim6L` at count `0` with `LibSide6` at `free` (`WalkLibF6.libSide6_same`:
map and address table kept). -/
theorem freeZeroCall_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {wild : Bool} {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (n : int_ast) (fname : string) (e : exp dtyp) (pa : List param_attr)
    (anns : List (annotation dtyp))
    (hI : Equiv.Corr.InstRel m sc (.IVoid n)
      (INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []) md (.call c))
    (han : anns.all Equiv.Corr.memIntrAnnOk = true) (hpaI : pa.all Equiv.Corr.memIntrAttrOk = true)
    (hlib : Equiv.Whole.GlueF4.libIntr? (((.IVoid n),
      INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hzero : ∃ y addr aid, e = .EXP_Ident (.ID_Local y) ∧
      Maps.lookup y l = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) ∧ addr.toInt = 0 ∧
      ¬ E aid) :
    WalkLibF6.CodeSim6L 0 (WalkLibF6.LibSide6 (((.IVoid n),
        INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
          [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md) (string.ofString "free") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [(((.IVoid n), INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
          [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md)] [.call c] wild Ad := by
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
  obtain ⟨hin, -, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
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
  have hn : string.ofString "free" ≠ string.ofString "malloc" := by decide +kernel
  -- the operand: Vellvm's value (address `0`) and LLVM2Lean's (`.val q`, at address `0`)
  obtain ⟨addr, pr, q, h0, hdvs, hz, hev⟩ : ∃ (addr : Z) (pr : Option (List N)) (q : LLVM2Lean.IR.Ptr),
      addr.toInt = 0 ∧
      [((DTYPE_Base DTYPE_Pointer, e), pa)].mapM
        (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
        some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))] ∧
      (LLVM2Lean.IR.PPtr.val q).addr? s.mem = some 0 ∧
      (a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr (.val q)), s) := by
    generalize hav : a.val = av at hO
    obtain ⟨x, addr, aid, rfl, hlx, h0, hna⟩ := hzero
    cases hO with
    | const hc => cases hc
    | loc hsc =>
      rename_i lvl
      obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.toEnvRel.2.2 lvl x hsc
      rw [hlx] at hl; cases hl
      have hρ' : ρ[lvl]? = some w := hρ
      cases hv with
      | ptr _ _ hq =>
      cases hq with
      | alloc _ _ b base hι =>
        refine ⟨addr, some [aid], _, h0, by rw [List.mapM_cons]; simp [Equiv.Sim.LocalsLive4.atomVal4,
          Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hlx],
          Equiv.Whole.FreeZeroAddrF6.addr?_zeroAd hM (.alloc _ _ _ _ hι) hna h0, ?_⟩
        simp only [LLVM2Lean.IR.Opd.eval_loc hρ']; rfl
  obtain ⟨ρ', s', hok', htk', haddrs⟩ := freeZeroSite_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb)
    hE hM hL hfr hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
    [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns md hint
    (by simpa using hpaI) hfa hra hmdv addr pr h0 rfl hdvs
    d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty]) (by simp [hpsa]) hra' hrt
    htk rfl q hz (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      exact hev)
  exact .inl ⟨μ, l, ρ', σ, s', hok', by rw [htk']; rfl, WalkLibF6.libSide6_same hn haddrs⟩

end Block

end Equiv.Whole.FreeZeroProvF6

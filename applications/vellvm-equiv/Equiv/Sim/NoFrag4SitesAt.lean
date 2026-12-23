import Equiv.Sim.NoFrag4Sites

/-!
# `malloc` call sites at a per-position oracle answer

`NoFrag4Sites.mallocCall_sim4E`/`mallocCall_sim4X` with the pointwise `hok : ∀ n, o.int n ≠ 1`
(`LibOk`'s `malloc` conjunct) replaced by the answer `malloc` reads at the call's state `s`:
`o.int (tick s .int) ≠ 1` (`LibOkExact.LibChoiceOk`'s `malloc` arm, at the position read). The
proofs are the originals': the only use of `hok` is `mallocSite_core4E`'s, which already takes
the answer at `tick s .int`, so the originals are the instances at `hok (tick s .int)`.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.FreeSim4 Equiv.Sim.MallocSim4
set_option autoImplicit false

namespace Equiv.Sim.NoFrag4Sites

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`MallocSim4.mallocCall_sim4` with `SiteFrag`**: the same premises; the
ok alternative also gives `SiteFrag` and `MallocNewAt` (`mallocSite_core4X`), the excused one (`MallocBoundI`) is
unchanged. `CodeSim4X.to4` gives back `mallocCall_sim4`'s conclusion. -/
theorem mallocCall_sim4E_at {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s' ∧
      MallocMemAt (id, ins) s μ' l' s') cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  have hx : x ∉ sc.filterMap _root_.id := by
    intro hx
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, id, List.filterMap_nil,
      List.nodup_append] at hN
    obtain ⟨-, -, hd⟩ := hN
    exact hd x hx x (by simp) rfl
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  -- the callee: a declaration
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  -- the annotations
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
  -- the argument
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  -- the request
  generalize hLit : Equiv.Corr.litInt n % 2 ^ 64 = L at hn0
  have hun : (Vellvm.Numeric.Integers.unsigned sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt = L := by
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt] at hLit
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
    exact_mod_cast hLit
  have hnb : (Equiv.Corr.litBV 64 n).toNat = L.toNat := by
    simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]
    simp only [Equiv.Corr.litInt] at hLit
    rw [← hLit]; norm_cast
  have hreq : (Z.to_N (dvalue_base_int_unsigned (.DVALUE_I sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))))).toNat =
      (Equiv.Corr.litBV 64 n).toNat := by
    rw [hnb, dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
    exact congrArg Int.toNat hun
  have hdvs : [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)].mapM
      (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)))] := by
    simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
  by_cases hAO : Equiv.Whole.RunHypF3.AllocOk (Equiv.Whole.RunHypF3.vlive σ)
      (Equiv.Corr.litBV 64 n).toNat 8 (Equiv.Whole.RunHypF3.nextAddr σ 8)
  · obtain ⟨h63, hV, -, hadr⟩ := hAO
    have hmax : (Equiv.Corr.litBV 64 n).toNat < LLVM2Lean.IR.Mem.maxAlloc := h63
    obtain ⟨q, m', hr⟩ := malloc_ok_of_ne_oom
      (Equiv.Ops.LiveBound.malloc_ne_oom_of_V μ σ s.mem hM.inv.rel hM.inv.wf hM.sb hM.nc .malloc
        (size := (Equiv.Corr.litBV 64 n).toNat) (al := 16) true
        (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) hV (by decide))
    have hAt : ∀ μ' l' s', MallocNew x (Equiv.Corr.litBV 64 n).toNat μ μ' l' s' →
        MallocNewAt ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
          [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
          μ μ' l' s' := by
      intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
      cases e1; cases e2
      rw [hLit, ← hnb]; exact h
    have hAtM : ∀ μ' l' s', MallocMem x (Equiv.Corr.litBV 64 n).toNat s μ' l' s' →
        MallocMemAt ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
          [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
          s μ' l' s' := by
      intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
      cases e1; cases e2
      rw [hLit, ← hnb]; exact h
    refine CodeSim4X.mono (fun μ' l' s' h => ⟨h.1, hAt μ' l' s' h.2.1, hAtM μ' l' s' h.2.2⟩)
      (Equiv.Sim.NoFrag4Sites.mallocSite_core4E hE hM hL hfr gs
      hpad hplain x hx dt _ _ anns md hint (by simpa using hpaI) hfa hra hmdv
      sz _ rfl hdvs (Equiv.Corr.litBV 64 n) q m' (by rw [hnb, hun]) (by rw [hnb]; omega) hmax
      hok hr hadr d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty])
      (by simp [hpsa]) hra' hrt htk rfl ?_)
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
    rfl
  · refine .inr (.inr ⟨[], [], _, [], [_], μ, l, ρ, σ, s, rfl, rfl, rfl,
      Equiv.Sim.InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      .inr (.inl ⟨isMallocExp_malloc, .DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))), _, ?_, rfl, ?_⟩)⟩)
    · simp only [InstrF2.atomVal2]
      simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
    · rw [hreq]; exact hAO

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- `mallocCall_sim4E` without the `MallocMemAt` conjunct. -/
theorem mallocCall_sim4X_at {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s') cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (mallocCall_sim4E_at cfg f fn lb o genv gs hE hI hlib hN hw hL hM hfr hpad hplain hdc hrep ht hok hcall hdecl)
end Block

end Equiv.Sim.NoFrag4Sites

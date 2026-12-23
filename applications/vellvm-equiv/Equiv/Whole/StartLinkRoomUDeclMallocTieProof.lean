import Equiv.Whole.StartLinkRoomUDeclMallocPin

/-!
# Case 6: the `malloc` block-step tie, proved

`mallocTie4 : MallocTie4` (`StartLinkRoomUDeclMallocTie`), the `malloc` copy of
`freeTie4` (`StartLinkRoomUDeclFreeTie`), model `ArgvStrEq.declCallTie_heap` at `malloc`:

* `tailTr_ne_tail_of_heapNoTail'`: a copy of `StartLinkRoomUDeclFreeTie.tailTr_ne_tail_of_heapNoTail`
* `mallocCallHead4`: `freeCallHead4` at `malloc` (the name from `Libc.Fn.ofName?`, as in
  `declCall_notail_heap`).
* `mallocRet4`: the returned value is checkable at `s'`. The target is `⟨.decl d, [.int 64 nb], tys, {}⟩`
  (`mallocTarget_of_mid`); the size is below `Mem.maxAlloc` (`RunHypF4` refutes the bad-bound
  excuse, as in `mallocRunPin4_of`); `Mem.malloc` erring contradicts the `.ok` run
  (`D0044E3.A.mallocSite_err`); otherwise the run returns `.ptr (.val q)` at `m'`
  (`HeapSite.mallocSite_run`), and `q`'s block is mapped in `m'` (`HeapCallSim4.malloc_addrOf`).
* `mallocTie4`: `L.run_blockStep_call` (no `tail`) with `resumeI_decl_ret` at that value.

No premise beyond `MallocTie4`'s. Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- At a declared heap function, `heapNoTail` excludes a `tail` annotation (copy of
`tailTr_ne_tail_of_heapNoTail`, F6 `declCall_notail_heap`'s induction). -/
theorem tailTr_ne_tail_of_heapNoTail' {libs : List function_id} {f : function_id}
    {anns : List (annotation dtyp)} (hl : (libs.contains f && Equiv.FragX.heapFn f) = true)
    (hnt : Equiv.FragX.heapNoTail libs f anns = true) :
    Equiv.Corr.tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) ≠ .tail := by
  unfold Equiv.FragX.heapNoTail at hnt
  rw [hl] at hnt
  simp only [Bool.not_true, Bool.false_or] at hnt
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, Equiv.Corr.tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnt
    have ih := ih hnt.2
    have h1 := hnt.1
    simp only [Vellvm.Utils.ListUtil.find_option]
    rcases a <;> simp only [ann_tail] <;> try exact ih
    rename_i t
    rcases t <;> simp_all [Equiv.Corr.tailTr]

/-- **The head facts of a `malloc` call, F4** (`freeCallHead4` at `malloc`). -/
theorem mallocCallHead4 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {d : DeclId} {dc : Decl} {c' : Call}
    {fc : FnFrame} {cv : SegV} {cl : SegL} {isp : List Inst} {s0 : St}
    (hp : Equiv.Fragment.InF4 p) (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hdc : m.decls[d]? = some dc) (hB : dc.builtin? = some .malloc)
    (hfn : cl.f = fc.fn) (hlen : isp.length = fc.pc)
    (hhead : Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c')) (hcal : c'.callee = .external d)
    (hMid : MidF4RL p ws m F genv o fc.blk isp fc.env s0 μ x cv cl) :
    c'.attrs = {} ∧ c'.retAttrs = {} ∧ c'.md = {} ∧ c'.args.all (fun a => a.attrs == {}) = true ∧
      (c'.tail == .tail || c'.tail == .musttail) = false ∧
      dc.paramAttrs.all (· == {}) = true ∧ dc.retAttrs = {} := by
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := Equiv.Corr.lower_F4 p hp
  obtain ⟨-, dd, ww, hH, -, -, -, ⟨b, isr, hMB⟩, -, -⟩ := hMid
  obtain ⟨vb, sc0, pre, rest, stV, hb, hvb, -, -, hcodeV, hins, hCR, -⟩ := hMB
  obtain ⟨hf, hdd, -, -, -⟩ := hH
  have hf' : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hf
  have hiL : b.insts[isp.length]? = some (.call c') := by
    rw [hlen]; simpa [Equiv.Whole.ArgvStrEq.headInst, hf', hb] using hhead
  have hiL' := hiL
  rw [hins] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd0 hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  cases hI with
  | op h => cases h
  | call hCl =>
  rename_i dt fe args anns obs
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : dd ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hdd
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcodeV]; simp
  obtain ⟨sN, hfe, hcno, hcE, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCl
  subst hfe
  have hparts := Equiv.Corr.callOkD4_parts
    (Equiv.Corr.callOkD4_of_f4frD hD hdm hmem hci ⟨_, _, _, _, rfl⟩)
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  -- the declaration
  rw [hcal] at hcE
  have hdn : string.ofString dc.name = sN := by
    cases hcE with
    | external hd' hnm => rw [hdc] at hd'; cases hd'; exact hnm
  obtain ⟨vd, hvd, hrel⟩ := hCW.decl_at hdc
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hdecl : Name sN ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.mem_map.2 ⟨vd, hvdm, by rw [hrel.1, hdn]⟩
  have hdok := List.all_eq_true.1 (Equiv.Corr.f4frD?_declOk hD) vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, -⟩, -⟩, -⟩ := hdok
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  have hpaE : ∀ a ∈ dc.paramAttrs, a = {} := by
    have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  have hraE : dc.retAttrs = {} := by
    have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq
  -- the call
  have hFa := hparts.argsOk
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  obtain ⟨-, hat, -⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c'.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  have hrattrs : c'.retAttrs = {} := hrs.nil_eq.1
  -- no `tail` at `malloc` (`heapNoTail`)
  have hnt := hparts.heapNoTail
  have hname : dc.name = "malloc" := by
    have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hB
    unfold Libc.Fn.ofName? at h1
    split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)
  have hheap : Equiv.FragX.heapFn (Name sN) = true := by
    rw [← hdn, hname]; simp [Equiv.FragX.heapFn, Equiv.FragX.nm]
  have hl : ((Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Name sN) &&
      Equiv.FragX.heapFn (Name sN)) = true := by
    rw [List.contains_iff_mem.2 hdecl, hheap]; rfl
  have hmt : c'.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hnt' : c'.tail ≠ .tail := htail ▸ tailTr_ne_tail_of_heapNoTail' hl hnt
  have htlb : (c'.tail == .tail || c'.tail == .musttail) = false := by
    revert hmt hnt'; cases c'.tail <;> simp
  exact ⟨hattrs, hrattrs, hmd, hat, htlb,
    List.all_eq_true.2 fun a ha => by simp [hpaE a ha], hraE⟩

/-- **The returned value of a `malloc` declaration call is checkable at the returned state**: in
`MallocTie4`'s setting, the premise run's value `w` satisfies `PlainVAt o' s' w` (see the module
docstring). -/
theorem mallocRet4 {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o o' : Orc} (hHy : Hyp p m lm file f args o) (hLo : LibOk m file o')
    {ws : List FnWit} {F : FTab} {genv : rmap dvalue}
    {μ : MemMap} {x : VPos} {d : DeclId} {dc : Decl} {c : CallTarget} {c' : Call} {fc : FnFrame}
    {cv : SegV} {cl : SegL} {isp : List Inst} {s0 s' : St} {w : Val}
    (hCW : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m)
    (hc : c.code = .decl d) (hdc : m.decls[d]? = some dc) (hB : dc.builtin? = some .malloc)
    (hfn : cl.f = fc.fn) (hlen : isp.length = fc.pc)
    (hhead : Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c')) (hcal : c'.callee = .external d)
    (hbc : (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0))
    (hMid : MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl)
    (hrun : (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret [] (.ok (.ret w), s')) :
    (haveI : Who := Who.main; Equiv.Sim.HeapCallSim4.PlainVAt o' s' w) := by
  letI : Who := Who.main
  have hMid' := hMid
  obtain ⟨hS, dd, ww, hH, -, -, -, ⟨b, isr, hMB⟩, -, hR⟩ := hMid'
  have hD0 : Equiv.Corr.InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hHy.inF4
  have hD : Equiv.Corr.f4frD? false (Equiv.Corr.lower p) = true := hD0
  have hMB' := hMB
  obtain ⟨vb, sc0, pre, rest, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hMB'
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL : b.insts[isp.length]? = some (.call c') := by
    rw [hlen]; simpa [Equiv.Whole.ArgvStrEq.headInst, hf, hb] using hhead
  obtain ⟨nb, tys, rfl⟩ := mallocTarget_of_mid hCW hD hH hMB hiL hcal hdc hB hbc
  cases hc
  have hmax : nb.toNat < Mem.maxAlloc := by
    refine Decidable.byContradiction fun hge => ?_
    obtain ⟨t, e, v, vb', hh, hev, hvb', hreq, -⟩ :=
      StartLinkMallocRoomUMid.mallocHead_of_mid hCW hD hH hMB hiL hcal hdc hB hbc rfl
    have h3 : Mem.maxAlloc = 2 ^ 63 := rfl
    refine GlueF4.runHypF4_not_excused hHy.run hR
      (GlueF4.mallocBoundFails_excused ⟨x, .refl x, hS, t, e, v, vb', hh, hev, hvb', ?_⟩)
    intro req hok
    have h1 : req.toNat < 2 ^ 63 := hok.1
    have h2 : req.toNat = nb.toNat := hreq
    omega
  obtain ⟨hrep, -, ht⟩ := Equiv.Sim.HeapEnvF4.heapEnv_of_corr hCW hD
  obtain ⟨-, hdeclM, -⟩ := Equiv.Sim.HeapDeclF4.heapDecl_walk4_of (Equiv.Corr.lower p) ws m hCW hD
  obtain ⟨hin, hpa0⟩ := hdeclM d dc hdc hB
  have hat : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}) := hin.meet_empty
  have hK := Equiv.Ops.HeapSite.hK_of_plain hAc.1
  have hok : o'.int (FVM.HasTicks.tick s0 .int) ≠ 1 := hLo.1 _
  have hb0 : 0 < s0.mem.blocks.size := hMF.inv.wf.nonnull
  cases hr : s0.mem.malloc .malloc nb.toNat 16 true
      (o'.int (FVM.HasTicks.tick (FVM.HasTicks.bump s0 .int) .int)) with
  | error err =>
    obtain ⟨s2, h2⟩ := Equiv.Differences.D0044E3.A.mallocSite_err m d dc nb tys {} o' s0 err hdc hB
      hrep hat hpa0 hK hok hmax hb0 hr
    rw [h2] at hrun
    cases hrun
  | ok qm =>
    obtain ⟨q, m'⟩ := qm
    obtain ⟨s2, h2, hm, -⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb tys {} o' s0 q m' hdc hB
      hrep hat hpa0 hK ht hok hmax hb0 hr
    rw [h2] at hrun
    cases hrun
    exact Equiv.Sim.HeapCallSim4.plainVAt_ptr (hm ▸ Equiv.Sim.HeapCallSim4.malloc_addrOf hmax hr)

/-- **`MallocTie4`**: the block-step tie of a `malloc` declaration call, F4. -/
theorem mallocTie4 : MallocTie4 := by
  intro p m lm file f args o o' hH _hA hL ws F genv μ x d dc c c' fc cv cl isp s0 s' w hCW hc hdc hB
    hfn hlen hhead hcal hbc hMid hrun k
  letI : Who := Who.main
  have hw : Equiv.Sim.HeapCallSim4.PlainVAt o' s' w :=
    mallocRet4 hH hL hCW hc hdc hB hfn hlen hhead hcal hbc hMid hrun
  obtain ⟨hattrs, hrattrs, hmd, hat, htlb, hpa, hra⟩ :=
    mallocCallHead4 hH.inF4 hCW hdc hB hfn hlen hhead hcal hMid
  obtain ⟨code, vs, tys, site⟩ := c
  simp only at hc
  subst hc
  obtain ⟨callee, fty, cargs, cattrs, crattrs, tk, cmd, cc⟩ := c'
  simp only at hattrs hrattrs hmd hat htlb hcal
  subst hattrs hrattrs hmd hcal
  have hR : (CallTarget.retAttrs m ⟨.decl d, vs, tys, site⟩ : M _).run o' s0 =
      .ret [] (.ok {}, s0) := by
    simp only [CallTarget.retAttrs, Code.retAttrs, Equiv.Sim.HeapCallSim4.decl?_of hdc, pure_bind, hra]
    rfl
  have hcl := Equiv.Sim.HeapCallSim4.calleeLate_decl (m := m) (vs := vs) hdc hpa
  rw [Equiv.Sim.L.run_blockStep_call hbc htlb hR hrun (by
      simp only [hcl]
      exact Equiv.Sim.HeapCallSim4.resumeI_decl_ret hat hw), FVM.T.prepend_nil]

end Equiv.Whole.StartLinkRoomUDecl

import Equiv.Whole.StartLinkRoomUDeclMalloc
import Equiv.Whole.StartLinkRoomUDeclMallocTie
import Equiv.Whole.StartLinkMallocRoomUMid
import Equiv.Differences.D0044E3ac
import Equiv.Sim.CallF3

/-!
# Case 6: `MallocRunPin4`

`mallocRunPin4_of (hT : MallocTie4) : MallocRunPin4`, the L-side run pin of the `malloc` arm
(`StartLinkRoomUDeclMalloc`), with its last conjunct, the block-step tie, taken from
`MallocTie4` (`StartLinkRoomUDeclMallocTie`). Model: `ArgvStrEq.MallocRun.mallocRunPin`
(`ArgvStrChainPinDeclMallocRun.lean`), with `MidF4RL` and `LibOk m file o'` in place of `MidF6R` and
`oracleOf6`.

* `mallocTarget_of_mid`: the caller's head `.call c'` of the built-in `malloc` declaration, which
  `beginCall` turns into `ct` at the same state, has `ct = ⟨.decl dd, [.int 64 (.val nb)], tys, {}⟩`
  (the decoding of `StartLinkMallocRoomUMid.mallocHead_of_mid` up to `beginCall_decl`).
* `mallocRunPin4_of`:
  - the size is below `Mem.maxAlloc`: otherwise Vellvm's head is `BadBoundMalloc` (`AllocOk` needs
    `req < 2 ^ 63`, `mallocHead_of_mid` gives `req = nb`), which `RunHypF4` refutes at the reached
    `x` (`runHypF4_not_excused`);
  - `o'.int ≠ 1` is `LibOk`'s first half;
  - `Mem.malloc` answering `.error` makes the call an error (`D0044E3.A.mallocSite_err`), against the
    premise run's `.ok`; answering `(q, m')` gives the run `.ret [] (.ok (.ret (.ptr (.val q))), _)`
    (`HeapSite.mallocSite_run`), so determinism fixes `l`, `r` and `s'`;
  - `PlainVS` at the fresh block's meta record (`CallF3.plainVS_ptr`, `D0044E3.A.malloc_ok_meta`);
  - the tie is `hT` at `w := .ptr (.val q)`.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef CorrWith)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The call target of a `malloc` head** (the decoding of `mallocHead_of_mid` up to
`beginCall_decl`): at the caller's mid-block relation, a head `.call c'` of the built-in `malloc`
declaration `dd`, which `beginCall` turns into `ct` at the same state, has one `i64` value argument
and the empty site attributes. -/
theorem mallocTarget_of_mid {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} (hC : CorrWith ws q m) {fr : Bool}
    (hD : Equiv.Corr.f4frD? fr q = true)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {inv : Env → Mem → Prop}
    (hH : Equiv.Whole.RelF1.HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : Equiv.Whole.RelF4.MidBlockF4At q μ F m o genv w d dead cv cl inv (some x) lb b isp isr ρ s)
    {c' : Call} (hhead : b.insts[isp.length]? = some (.call c'))
    {dd : DeclId} {dc : Decl} (hcal : c'.callee = .external dd) (hdc : m.decls[dd]? = some dc)
    (hbm : dc.builtin? = some .malloc) {ct : CallTarget}
    (hbc : (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c' : M (CallTarget ⊕ Val)).run o s) =
      .ret [] (.ok (.inl ct), s)) :
    ∃ (nb : BitVec 64) (tys : List Ty), ct = ⟨.decl dd, [.int 64 (.val nb)], tys, {}⟩ := by
  letI : Who := Who.main
  obtain ⟨vb, sc0, pre, rest, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hins, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hhead
  cases isr with
  | nil => simp at hhead
  | cons iL isr' =>
  have e0 : iL = .call c' := by simpa using hhead
  subst e0
  cases hCR with
  | cons hI hmdc hCR' =>
  rename_i id ins md rest'
  obtain ⟨hdm, hbm', him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := WalkSideF3.wf_walk3 hC hH.1 hb hins
  obtain ⟨hdcOk, hdeclM, -⟩ := Equiv.Sim.HeapDeclF4.heapDecl_walk4_of q ws m hC hD
  have hname : dc.name = "malloc" := by
    have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hbm
    unfold Libc.Fn.ofName? at h1
    split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)
  have hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc") := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
      rw [hcal] at hCe
      cases hCe with
      | external hd' hnm =>
        rw [hdc] at hd'
        cases hd'
        rw [hname] at hnm
        subst hnm hf0
        simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
          Equiv.Sim.MallocSim4.lookup_malloc]
  obtain ⟨hokM, -⟩ := RelF4.heapCallOk_walk4 q d hD hdm hbm' him
  have hcall := hokM hli
  obtain ⟨xid, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ :=
    Equiv.Sim.MallocSim4.mallocCallOk_parts hcall
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hli
    revert hli
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  cases hI with
  | call hCl =>
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c'
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcalR, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hCl
  cases hfe
  simp only at hcn hcalR hty hA hfaR hrs hmd htail hcc hcal hbc
  subst hcal
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hbm
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hdc, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdeclM dd dc hdc hbm
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hdc] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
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
    have h1 := Equiv.Sim.MallocSim4.tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  have hpa : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hbc' := LibCallL4.beginCall_decl (cfg := {}) (m := m) (o := o) (caller := cl.fn) (ρ := ρ)
    (tk := tk) (cc := cc) (s := s) (args := [a]) (vs := [.int 64 (.val (Equiv.Corr.litBV 64 n))])
    hdc rfl (by rw [hdty]) (by simp [hpsa]) hpa hra' hrt rfl
    (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      refine ⟨?_, LibCallL4.plainVAt_of (LibCallL4.plainV_int _) o s⟩
      simp only [hav, Equiv.Sim.MallocSim4.const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const,
        LLVM2Lean.IR.Const.eval_int]
      rfl)
  rw [hbc'] at hbc
  have hct : ct = ⟨.decl dd, [.int 64 (.val (Equiv.Corr.litBV 64 n))], [a].map (·.ty), {}⟩ := by
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hbc
    exact hbc.2.1.symm
  exact ⟨_, _, hct⟩

/-- **`MallocRunPin4` from the tie** (see the module docstring for the route). -/
theorem mallocRunPin4_of (hT : MallocTie4) : MallocRunPin4 := by
  intro p m lm file f args o o' hHy hA hLo ws F genv μ x d dc c c' fc cv cl isp s0 s' l r hCW hc hdc
    hB hfn hlen hhead hcal hbc hMid hrun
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
  -- the target: one `i64` argument
  obtain ⟨nb, tys, rfl⟩ := mallocTarget_of_mid hCW hD hH hMB hiL hcal hdc hB hbc
  cases hc
  -- the size is below `Mem.maxAlloc`: otherwise Vellvm's head is a bad-bound `malloc`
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
  -- the side conditions of the `malloc` site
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
    obtain ⟨k0, hk0, -⟩ := Equiv.Differences.D0044E3.A.malloc_ok_meta hmax hr
    refine ⟨rfl, .ptr (.val q), rfl, Equiv.Sim.CallF3.plainVS_ptr (hm ▸ hk0), ?_⟩
    exact hT p m lm file f args o o' hHy hA hLo ws F genv μ x d dc _ c' fc cv cl isp s0 _
      (.ptr (.val q)) hCW rfl hdc hB hfn hlen hhead hcal hbc hMid h2

end Equiv.Whole.StartLinkRoomUDecl

import Equiv.Whole.StartLinkMallocRoomUProof
import Equiv.Whole.WalkLibF4
import Equiv.Whole.LibCallL4
import Equiv.Sim.MallocSim4
import Equiv.Sim.HeapDeclF4

/-!
# `MallocRoomU`'s discharge: the extraction at a `malloc` call

Case 6's env arm (`ChainF4`) carries, for an environment frame that has not acted yet
(`e.started = false`, `e.exit = none`, `e.sys = none`; `StartLinkMallocRoomUEnv`), `s = s0` and
`e = envOf c d dc`, and its `CallF4` decl arm carries the caller's mid-block relation at `s0`
(`MidBlockF4At … (some x) lb b isp isr ρ s0`) at a head `.call c'` with `c'.callee = .external d`
and `beginCall {} m cl.fn ρ c'` returning `.inl c` at `s0` (the F6 model: `CallF6`'s decl arm,
ArgvStrChain.lean:157). This file reads `MallocRoomU`'s conclusion off that data:

* `mallocHead_of_mid`: the caller's head is related (`InstRel.call`, `CalleeRel.external` at the
  built-in `malloc`) to Vellvm's `malloc` call with one `iN` literal (`heapCallOk_walk4`,
  `mallocCallOk_parts`), so `headMalloc x = some (t, e)`, `e` evaluates (`EvalTo`) to the literal's
  value, whose unsigned value is LLVM2Lean's argument `nb` (`beginCall_decl` computes `c`, so
  `c.args = [.int 64 (.val (litBV 64 n))]`); and `MemF3 μ x.st.1 s.mem` gives `MemRel`, `Wf`,
  `SizeBound`, `NoCopy`.
* `room_of_mid`: with `MallocBound p` and `Reach4 p F x`, `liveBytes s.mem + nb ≤ B`
  (`StartLinkMallocRoomUProof.room_of_mallocBound`).

The proof follows `MallocOkPin.mallocOk_pin`'s decoding of the call. No `sorry`; axioms: the
standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps

namespace Equiv.Whole.StartLinkMallocRoomUMid
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Equiv.Corr (CorrWith FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Bridge (MemMap)
set_option autoImplicit false
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The extraction at a `malloc` call**: the caller's mid-block relation at a head call `c'` of the
built-in `malloc` declaration, whose `beginCall` returns the target `ct` with arguments
`[.int 64 (.val nb)]` at the same state, gives Vellvm's `malloc` head at `x` with its size evaluated
to `nb`, and LLVM2Lean's memory related to Vellvm's. -/
theorem mallocHead_of_mid {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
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
      .ret [] (.ok (.inl ct), s))
    {nb : BitVec 64} (hargs : ct.args = [.int 64 (.val nb)]) :
    ∃ (t : dtyp) (e : exp dtyp) (v : dvalue) (vb : dvalue_base),
      GlueF4.headMalloc x = some (t, e) ∧ EvalTo F (some t) e x.st v ∧
      dvalue_to_dvalue_base v = Vellvm.Semantics.EOU.raise_ret vb ∧
      (Z.to_N (dvalue_base_int_unsigned vb)).toNat = nb.toNat ∧
      Equiv.Bridge.MemRel μ x.st.1 s.mem ∧ s.mem.Wf ∧
      Equiv.Ops.LiveBound.SizeBound μ s.mem ∧ Equiv.Ops.LiveBound.NoCopy s.mem := by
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
  have hcode : x.top.code = ((id, ins), md) :: rest' := hcx
  obtain ⟨hdm, hbm', him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := WalkSideF3.wf_walk3 hC hH.1 hb hins
  obtain ⟨hdcOk, hdeclM, -⟩ := Equiv.Sim.HeapDeclF4.heapDecl_walk4_of q ws m hC hD
  have hname : dc.name = "malloc" := by
    have h1 := Equiv.Sim.HeapDeclF4.name_of_builtin hbm
    unfold Libc.Fn.ofName? at h1
    split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)
  -- the head is Vellvm's call of the `malloc` intrinsic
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
  -- the annotations
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hdc] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  -- the argument: an `i64` literal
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
  -- `beginCall` computes the target: its argument is the literal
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
  subst hct
  simp only [List.cons.injEq, and_true, Val.int.injEq, true_and] at hargs
  injection hargs with hargs
  subst hargs
  -- Vellvm's side: the head, the literal's value and the request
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
  refine ⟨DTYPE_Base (DTYPE_I sz), EXP_Integer n, .DVALUE_Base (.DVALUE_I sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))),
    .DVALUE_I sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)),
    ?_, ?_, rfl, ?_, ?_⟩
  · simp [GlueF4.headMalloc, hcode, Equiv.Sim.MallocSim4.isMallocExp_malloc]
  · apply RelF4.evalTo_atom2
    simp [Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, denote_int_syntax_as_int,
      coerce_integer_to_int]
    rfl
  · rw [hnb, dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
    exact congrArg Int.toNat hun
  · rw [hst]
    exact ⟨hMF.inv.rel, hMF.inv.wf, hMF.sb, hMF.nc⟩

/-- **The room at a `malloc` call from the caller's mid-block relation**: `mallocHead_of_mid` with
`MallocBound p` at the reached position `x` (`room_of_mallocBound`). -/
theorem room_of_mid {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} (hC : CorrWith ws (Equiv.Corr.lower p) m) {fr : Bool}
    (hD : Equiv.Corr.f4frD? fr (Equiv.Corr.lower p) = true) (hmb : GlueF4.MallocBound p)
    {μ : MemMap} {x : VPos} (hR : GlueF4.Reach4 p F x) {w : FnWit} {d : VDef}
    {dead : List local_id} {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {lb : Label} {b : Block} {isp isr : List Inst} {ρ : Env} {s : St}
    (hM : Equiv.Whole.RelF4.MidBlockF4At (Equiv.Corr.lower p) μ F m o genv w d dead cv cl inv
      (some x) lb b isp isr ρ s)
    {c' : Call} (hhead : b.insts[isp.length]? = some (.call c'))
    {dd : DeclId} {dc : Decl} (hcal : c'.callee = .external dd) (hdc : m.decls[dd]? = some dc)
    (hbm : dc.builtin? = some .malloc) {ct : CallTarget}
    (hbc : (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c' : M (CallTarget ⊕ Val)).run o s) =
      .ret [] (.ok (.inl ct), s))
    {nb : BitVec 64} (hargs : ct.args = [.int 64 (.val nb)]) :
    Equiv.Ops.PlaceOk.liveBytes s.mem + nb.toNat ≤ Equiv.Ops.PlaceOk.B := by
  obtain ⟨t, e, v, vb, hh, hev, hvb, hreq, hmem, hw, hsb, hnc⟩ :=
    mallocHead_of_mid hC hD hH hM hhead hcal hdc hbm hbc hargs
  rw [← hreq]
  exact StartLinkMallocRoomUProof.room_of_mallocBound hmb hR hh hev hvb μ s.mem hmem hw hsb hnc

end Equiv.Whole.StartLinkMallocRoomUMid

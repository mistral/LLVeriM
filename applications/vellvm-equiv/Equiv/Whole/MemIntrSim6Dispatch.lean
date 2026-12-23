import Equiv.Whole.MemIntrSim6
import Equiv.Whole.MemIntrRest6

/-!
# The memory-intrinsic call dispatch at F6

`memIntr_sim6E` is the F6 twin of `Sim.MemIntrSim4.memIntr_sim4E` (with `memIntr_sim4_CX`'s C cases
folded in). At a call of `llvm.memcpy`/`llvm.memmove`/`llvm.memset` related by `InstRel` to
LLVM2Lean's `Callee.intrinsic`, of the shape `memIntrCallOk`, the one-instruction code step is
`WalkOkF6.CodeSim6A 0 Side` (an ok step to `(μ, l, ρ.push .unit, σ', s.setMem m')`, or UB on both
sides), or the call is `CodeSim4.MemIntrExcusedI` (an access that Vellvm and LLVM2Lean treat
differently; the wrapper `MemIntrF6.memIntrStep6` refutes it with `MemIntrBad6.memIntrExcusedI_bad6`
and `¬ Bad6`).

The route is F4's:
* the operands: `MemIntrRest6.ptr_arg6` (pointer operands, `LocalsLive6` and the accessed local's
  liveness `hLP`), `MemIntrSim4.int_arg4` (lengths and the fill byte), `MemIntrSim4.volArg`;
* a `poison` length, a `poison`/`null` accessed operand, or length `0`: `MemIntrSim6`'s
  `memsetSite_C6`/`memsetSite_lenPoison6`/`copySite_C6`/`copySite_lenPoison6`;
* an accessed allocation pointer whose access `IntrAccessX` excuses: the right disjunct;
* `BlockExcused` but not `IntrAccessX`: impossible (`MemIntrRest6.memIntr_rest6`);
* otherwise the access is `AccessOk` on LLVM2Lean's side (`Equiv.Sim.InstrF3.accessOk_of_not_blockExcused`)
  and `MemIntrSim6`'s `memcpySite_sim6`/`memmoveSite_sim6`/`memsetSite_sim6`/
  `memsetSite_sim6_poison` give the step.

Compared with F4 there is no `hNF`/`hsrc` premise (F6's copy steps keep `LockF6` instead), no
`hN`/`hVf`/`hlib`/`hn`/`hb` (the F6 sites do not read them), and `Side` is any predicate that holds
at every `(μ, l, ρ.push .unit, σ', s.setMem m')` (`hP`; `WalkLibF6.LibSide6` by `libSide6_same`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (GlobalsLive4 LivePtr4)
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (InstRel instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (CodeSim6A LocalsLive6)
open Equiv.Whole.MemIntrRest6 (intrOps)
open Equiv.Sim.CodeSim4 (IntrAccessX)
open Equiv.Sim.MemIntrSim4 (volArg int_arg4 tyRel_ptr_inv tyRel_int_inv atomVal4_int)
open Equiv.Sim.MemIntrSite (FillV BadV)
open Equiv.Sim.MemIntrSiteNull (BadL CopyFam addrCase4_opdV addrCase4_ptrL addrCase4_badL)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.MemIntrSim6

section Block
variable [Who]

/-- **An `llvm.memcpy`/`memmove`/`memset` call site at F6** (`MemIntrSim4.memIntr_sim4E` at
`MemF6`/`LocalsLive6`, module docstring: route). The step is `CodeSim6A 0 Side`, or the call is
`MemIntrExcusedI`. `hLP` is the liveness of the accessed local pointer operands (from
`MemIntrF6.LivePtr4AccessMemF6` through `MemIntrRest6.mem_headAccessOps`); `hP` gives `Side` at
every result the sites reach. -/
theorem memIntr_sim6E {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {Side : MemMap → local_env → Env → VState → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL0 : LocalsLive6 μ s.mem ex l ρ)
    (hLP : ∀ a ∈ intrOps ins, ∀ (x : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF6 μ σ s.mem false Ad) (hA : s.accessFree = true)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hBK : BlockSane4 μ s.mem)
    (hP : ∀ (σ' : VState) (m' : LLVM2Lean.IR.Mem), Side μ l (ρ.push .unit) σ' (s.setMem m')) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] false Ad ∨
      Equiv.Sim.CodeSim4.MemIntrExcusedI genv μ s.mem l ((id, ins), md) := by
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA'⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA' with _ | ⟨-, -, ht0, hO0, hA'⟩
  rename_i la0 largs
  rcases hA' with _ | ⟨-, -, ht1, hO1, hA'⟩
  rename_i la1 largs
  rcases hA' with _ | ⟨-, -, ht2, hO2, hA'⟩
  rename_i la2 largs
  rcases hA' with _ | ⟨-, -, ht3, hO3, hA'⟩
  rename_i la3 largs
  rcases hA' with _ | _
  have hc : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m Γ a.val a.ty = .ok () := by
    intro a ha; exact hck (a.val, a.ty) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; rcases ha with rfl | rfl | rfl | rfl <;> simp)
  have hx : ∀ y, ex = some y → Equiv.Corr.mentionsD y e0 = false ∧ Equiv.Corr.mentionsD y e1 = false ∧
      Equiv.Corr.mentionsD y e2 = false ∧ Equiv.Corr.mentionsD y e3 = false := by
    intro y hy; have := hxa y hy
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_cons, List.any_nil,
      Bool.or_false] at this
    exact this.2
  have hg : ∀ e ∈ [e0, e1, e2], GlobalOpd m e := by
    intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact hgo (dt0, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt1, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt2, e) (by simp [Equiv.Corr.instrOpdsD])
  obtain ⟨w, hw0, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨vsz, vol, hav3, hev3, hpv3⟩ := volArg hO3 he l genv ρ o s μ.ι
  have hbadV : ∀ {a : dvalue_base}, (∀ addr aid, (DVALUE_Base a : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])) →
      ∀ {q}, Equiv.Sim.InstrF4Mem.AddrCase4 μ s.mem (.DVALUE_Base a) q → BadV a := by
    intro a hna q hac
    rcases hac with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨addr, aid, b, base, h, -⟩
    · cases h; exact .inl rfl
    · cases h; exact .inr ⟨_, rfl⟩
    · exact absurd h (hna addr aid)
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi', hp⟩
  · -- `llvm.memset`
    rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain ⟨sz1, rfl, hsz1⟩ := tyRel_int_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    obtain rfl : sz1 = 8 := Pos.toNat_inj (hsz1.trans rfl)
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memset := by
      unfold Equiv.Corr.memIntr? at hi
      split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hl0 : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e0 = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q :=
      hLP (.DTYPE_Base .DTYPE_Pointer, e0) (by
        simp only [intrOps, hi, List.mem_map]
        exact ⟨(_, true), by simp [Equiv.Whole.GlueF4.intrAccesses], rfl⟩)
    obtain ⟨d, q, hav0, hac0, hev0, hpv0⟩ := MemIntrRest6.ptr_arg6 o hE hM hL0 hG hl0 hO0
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨x1, w1, hav1, hev1, hpv1, hx1⟩ := int_arg4 o genv hE hO1 hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := int_arg4 o genv hE hO2 hc2
    obtain ⟨v, hw1, hfill⟩ : ∃ v : LLVM2Lean.IR.PVal 8, w1 = .int 8 v ∧ FillV x1 := by
      rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, .inl ⟨y, rfl⟩⟩
      · exact ⟨_, rfl, .inr rfl⟩
    have hevs : ∀ w1' w2', w1 = w1' → w2 = w2' →
        ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr q, w1', w2', .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      rintro _ _ rfl rfl p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · -- a `poison` length: UB on both sides
      exact .inl (memsetSite_lenPoison6 hE hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 hfill vsz vol
        rfl (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q v hat htk rfl (hevs _ _ hw1 rfl))
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hdvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base (DTYPE_I 8), e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base d, .DVALUE_Base x1, .DVALUE_Base (.DVALUE_I sz2 len),
          .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    -- the C cases: a `poison`/`null` destination, or length `0`
    have hC : ∀ (hcase : (Equiv.Bridge.Int.toBV sz2 len).toNat = 0 ∨ (BadV d ∧ BadL q)),
        CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base (DTYPE_I 8), e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic .memset, fty := fty, args := [la0, la1, la2, la3], tail := tk }] false Ad :=
      fun hcase => memsetSite_C6 hE hM hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 (addrCase4_opdV hac0)
        hfill sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ q (addrCase4_ptrL hac0) v _ hnb hcase
        hat htk rfl (hevs _ _ hw1 rfl) hA (hP σ s.mem)
    by_cases hna : ∀ addr aid, (DVALUE_Base d : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr ⟨hbadV hna hac0, addrCase4_badL hac0 (hbadV hna hac0)⟩))
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 len = 0
    · exact .inl (hC (.inl (by rw [hnb, h0]; rfl)))
    rcases hac0 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨addr, aid, b, base, h, hι, rfl, hlp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hna
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hna
    cases h
    obtain ⟨k, hk, -⟩ := hlp.meta hι
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 len).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 len).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 len).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hY : IntrAccessX μ s.mem (Equiv.Ops.vptr (addr, some [aid]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat true
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hY⟩
    by_cases hX : BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 true
    · exact (MemIntrRest6.memIntr_rest6 o genv hE hI hok hw hL0 hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩, hY⟩).elim
    obtain ⟨⟨hlo, hoff⟩, -, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hX
    have hlo' : base.toInt ≤ addr.toInt := by omega
    rw [← hnb] at hacc
    refine .inl ?_
    rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact memsetSite_sim6 hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff y sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl
        (hevs _ _ rfl rfl) hA (fun σ' m' _ _ _ => hP σ' m')
    · exact memsetSite_sim6_poison hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b
        base hι hlo' hoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk
        rfl (hevs _ _ rfl rfl) hA (fun σ' m' _ _ _ => hP σ' m')
  · -- `llvm.memcpy` / `llvm.memmove`
    rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain rfl := tyRel_ptr_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    have hacs : Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
        (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] =
        [((.DTYPE_Base .DTYPE_Pointer, e0), true), ((.DTYPE_Base .DTYPE_Pointer, e1), false)] := by
      rcases hi' with rfl | rfl <;> rfl
    obtain ⟨ov, fam, hfi, hintC⟩ : ∃ ov fam, CopyFam ov fam i ∧
        Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some fam := by
      rcases hi' with rfl | rfl
      · refine ⟨false, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      · refine ⟨true, _, .inr ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hlv : ∀ wr e, ((.DTYPE_Base .DTYPE_Pointer, e), wr) ∈ Equiv.Whole.GlueF4.intrAccesses i
        [(.DTYPE_Base .DTYPE_Pointer, e0), (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2),
          (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q :=
      fun wr e hm => hLP (.DTYPE_Base .DTYPE_Pointer, e) (by
        simp only [intrOps, hi, List.mem_map, List.map_cons, List.map_nil]
        exact ⟨(_, wr), hm, rfl⟩)
    obtain ⟨da, q, hav0, hac0, hev0, hpv0⟩ := MemIntrRest6.ptr_arg6 o hE hM hL0 hG
      (hlv true e0 (by simp [hacs])) hO0
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨sa, r, hav1, hac1, hev1, hpv1⟩ := MemIntrRest6.ptr_arg6 o hE hM hL0 hG
      (hlv false e1 (by simp [hacs])) hO1
      (Equiv.Sim.InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).2.1)) (hg e1 (by simp)) hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := int_arg4 o genv hE hO2 hc2
    have hevs : ∀ w2', w2 = w2' → ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr q, .ptr r, w2', .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      rintro _ rfl p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, rfl⟩
    rotate_left
    · exact .inl (copySite_lenPoison6 hE hL0 hfr n0 _ s0 _ anns md fam ov i hfi hintC hpa hfa hra hmd da sa
        vsz vol rfl (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q r hat htk rfl (hevs _ rfl))
    have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hC : ∀ (hcase : (Equiv.Bridge.Int.toBV sz2 len).toNat = 0 ∨ (BadV da ∧ BadL q) ∨ (BadV sa ∧ BadL r)),
        CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] false Ad :=
      fun hcase => copySite_C6 hE hM hL0 hfr n0 _ s0 _ anns md fam ov i hfi hintC hpa hfa hra hmd da sa
        (addrCase4_opdV hac0) (addrCase4_opdV hac1) sz2 len vsz vol rfl
        (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q r (addrCase4_ptrL hac0) (addrCase4_ptrL hac1) _ hnb hcase hat htk rfl
        (hevs _ rfl) hA (hP σ s.mem)
    by_cases hnd : ∀ addr aid, (DVALUE_Base da : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr (.inl ⟨hbadV hnd hac0, addrCase4_badL hac0 (hbadV hnd hac0)⟩)))
    by_cases hns : ∀ addr aid, (DVALUE_Base sa : dvalue) ≠ Equiv.Ops.vptr (addr, some [aid])
    · exact .inl (hC (.inr (.inr ⟨hbadV hns hac1, addrCase4_badL hac1 (hbadV hns hac1)⟩)))
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 len = 0
    · exact .inl (hC (.inl (by rw [hnb, h0]; rfl)))
    rcases hac0 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨dad, daid, db, dbase, h, hdι, rfl, hdlp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hnd
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hnd
    cases h
    rcases hac1 with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨sad, said, sb, sbase, h, hsι, rfl, hslp⟩
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hns
    · exact absurd (by cases h; exact fun addr aid h' => by cases h') hns
    cases h
    obtain ⟨dk, hdk, -⟩ := hdlp.meta hdι
    obtain ⟨sk, hsk, hspd⟩ := hslp.meta hsι
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 len).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 len).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 len).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hYd : IntrAccessX μ s.mem (Equiv.Ops.vptr (dad, some [daid]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat true
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hYd⟩
    by_cases hYs : IntrAccessX μ s.mem (Equiv.Ops.vptr (sad, some [said]))
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat false
    · exact .inr ⟨_, (.DTYPE_Base .DTYPE_Pointer, e1), false, _, _, _, .DVALUE_I sz2 len, _, hi,
        by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav1, hYs⟩
    by_cases hXd : BlockExcused μ daid dk (dad.toInt - dbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 true
    · exact (MemIntrRest6.memIntr_rest6 o genv hE hI hok hw hL0 hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨dad, daid, db, dbase, dk, rfl, hdι, hdk, hXd⟩, hYd⟩).elim
    by_cases hXs : BlockExcused μ said sk (sad.toInt - sbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat 1 false
    · exact (MemIntrRest6.memIntr_rest6 o genv hE hI hok hw hL0 hLP hxa hM hG hgo hBK
        ⟨_, (.DTYPE_Base .DTYPE_Pointer, e1), false, _, _, _, .DVALUE_I sz2 len, _, hi,
          by simp [hacs], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav1,
          ⟨sad, said, sb, sbase, sk, rfl, hsι, hsk, hXs⟩, hYs⟩).elim
    obtain ⟨⟨hdlo, hdoff⟩, -, hdacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hdk hXd
    obtain ⟨⟨hslo, hsoff⟩, -, hsacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hsk hXs
    have hdlo' : dbase.toInt ≤ dad.toInt := by omega
    have hslo' : sbase.toInt ≤ sad.toInt := by omega
    rw [← hnb] at hdacc hsacc
    have hdvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base (.DVALUE_Pointer (dad, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sad, some [said])),
          .DVALUE_Base (.DVALUE_I sz2 len), .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    have hnopad : ∀ j < (Equiv.Bridge.Int.toBV sz2 len).toNat,
        μ.pad sb ((Equiv.Ops.blockPtr sb sad sbase).off.toNat + j) = false := fun j _ => hspd _
    refine .inl ?_
    rcases hi' with rfl | rfl
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memcpy := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memcpySite_sim6 hE hM hL0 hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd dad daid db dbase hdι
        hdlo' hdoff sad said sb sbase hsι hslo' hsoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _
        hnb (fun _ => hdacc) (fun _ => hsacc) hnopad hat htk rfl (hevs _ rfl) hA (fun σ' m' _ _ _ => hP σ' m')
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memmove := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memmoveSite_sim6 hE hM hL0 hfr n0 _ s0 _ anns md hint hpa hfa hra hmd dad daid db dbase hdι
        hdlo' hdoff sad said sb sbase hsι hslo' hsoff sz2 len vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _
        hnb (fun _ => hdacc) (fun _ => hsacc) hnopad hat htk rfl (hevs _ rfl) hA (fun σ' m' _ _ _ => hP σ' m')

end Block

end Equiv.Whole.MemIntrSim6

import Equiv.Sim.MemIntrSiteNull
import Equiv.Sim.BlockSane4
import Equiv.Sim.MemIntrRest4

/-!
# `memIntr_sim4`'s dispatch and its C cases

`memIntr_sim4` and the C cases `memIntr_sim4_null` / `memIntr_sim4_len0` use the site lemmas of
`MemIntrSiteNull` (`memsetSite_C4`, `copySite_C4`, `memsetSite_lenPoison4`, `copySite_lenPoison4`),
which import `MemIntrSim4`'s `memIntrSite_core4`. Both C cases are
`memIntr_sim4_C`, which reads the four operands with `ptr_arg4`/`int_arg4`/`volArg` and calls the
site lemmas. The dispatch's remaining excused-access case, `IntrRestX` / `memIntr_sim4_rest` is
impossible: every accessed operand is `ptrArg`'s, so its block is `LivePtrB`, and
`MemIntrRest4.not_rest_value` refutes the excuse under `MemF3` and `BlockSane4`. So
`memIntr_sim4_restX` holds for every site predicate `P` (it never needs the `CodeOk4 ∧ P` branch),
and the module has no `sorry`. Each lemma has a `…X` form concluding `CodeSim4X`;
`memIntr_sim4X` concludes `CodeSim4X (SiteFrag μ s ex l · · · ∧ μ' = μ)`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd)
open Equiv.Sim.NoFrag4Mem (noNewFrag_memmove)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)

namespace Equiv.Sim.MemIntrSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-! ## The operands of a memory-intrinsic call (`memIntrCall_parts`' four `ArgsRel` operands) -/

open LLVM2Lean FVM LLVM2Lean.IR in
theorem plainVAt_ptrPoison (o : Orc) (s : St) : Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr .poison) := by
  intro what pend
  unfold checkAttrsAll
  simp [show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyPoison, Val.noFPClass,
    ValMd.applyLeaf_ptr_mem, checkDeref,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  all_goals rfl

theorem plainVAt_ptrMeta {o : Orc} {s : St} {q : LLVM2Lean.IR.Ptr} {k : LLVM2Lean.IR.BlockMeta}
    (hk : s.mem.meta? q.blk = some k) : Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr (.val q)) :=
  Equiv.Sim.HeapCallSim4.plainVAt_ptr (by simp [LLVM2Lean.IR.Mem.addrOf, hk])

/-- **A pointer operand** of a memory intrinsic (`InstrF4Mem.addr_opd4`): Vellvm reads a base value
`d`, LLVM2Lean evaluates to `.ptr q` quietly, `q` passes the empty attribute checks, and the two are
`AddrCase4`-related. -/
theorem ptr_arg4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ex : Option local_id} (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem)
    (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e a.val)
    (hxa : NotArgv ex e) (hgo : GlobalOpd m e) (hc : LLVM2Lean.IR.Opd.check m Γ a.val (.ptr 0) = .ok ()) :
    ∃ (d : dvalue_base) (q : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (.DVALUE_Base d) ∧
      Equiv.Sim.InstrF4Mem.AddrCase4 μ s.mem (.DVALUE_Base d) q ∧
      (a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr q), s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr q) := by
  obtain ⟨av, w, hv, hev, hcase, -⟩ :=
    Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO (atomD4_of_ptr hO) hL hxa hG hgo hc
  have hrun := run_of_evalsTo hev
  have hwf : 0 < s.mem.blocks.size := hM.inv.wf.nonnull
  rcases hcase with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
  · exact ⟨_, _, hv, .inl ⟨rfl, rfl⟩, hrun, plainVAt_ptrPoison o s⟩
  · have hk0 : s.mem.meta? (⟨0, BitVec.ofInt 64 addr.toInt, []⟩ : LLVM2Lean.IR.Ptr).blk =
        some s.mem.blocks[0] := by
      simp [LLVM2Lean.IR.Mem.meta?, hwf]
    exact ⟨_, _, hv, .inr (.inl ⟨addr, rfl, rfl⟩), hrun, plainVAt_ptrMeta hk0⟩
  · obtain ⟨k, hk, -⟩ := hlv.meta hb
    exact ⟨_, _, hv, .inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩), hrun,
      plainVAt_ptrMeta (q := Equiv.Ops.blockPtr b addr base) hk⟩

/-- **An integer operand** at `iN` (`InstrF2.opd_eval2`): an `iN` value related by `ValRel.int`, or
`poison` on both sides. -/
theorem int_arg4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ) {sz : positive} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e a.val)
    (hc : LLVM2Lean.IR.Opd.check m Γ a.val (.int sz.toNat) = .ok ()) :
    ∃ (x : dvalue_base) (w : Val),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base (.DTYPE_I sz))) e = some (.DVALUE_Base x) ∧
      (a.val.eval ρ : M Val).run o s = .ret [] (.ok w, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s w ∧
      ((∃ y, x = .DVALUE_I sz y ∧ w = .int sz.toNat (.val (Equiv.Bridge.Int.toBV sz y))) ∨
        (x = .DVALUE_Poison ∧ w = .int sz.toNat .poison)) := by
  obtain ⟨dv, w, hv, he, hrel⟩ :=
    Equiv.Sim.InstrF2.opd_eval2 hE hO (atomD2_of_int hO) rfl
  have hr := hrel _ (.int sz) (LLVM2Lean.IR.Opd.check_eq_ok.1 hc)
  have hpl := Equiv.Sim.HeapCallSim4.plainVAt_of (Equiv.Sim.InstrF2.plainV_of_tyD2' hr rfl) o s
  have hrun : (a.val.eval ρ : M Val).run o s = .ret [] (.ok w, s) := by rw [he]; rfl
  rw [atomVal4_int hO]
  cases hr with
  | int _ y => exact ⟨_, _, hv, hrun, hpl, .inl ⟨y, rfl, rfl⟩⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht
    exact ⟨_, _, hv, hrun, hpl, .inr ⟨rfl, rfl⟩⟩

/-! ## The C cases of the dispatch (named statements) -/

/-- **A null or poison operand of a memory intrinsic**: one of
the call's accessed pointer operands (`GlueF4.intrAccesses`), read by `LocalsLive4.atomVal4`, is
`poison` or has empty provenance (`null`, or a `getelementptr` off it; `addr_opd4`'s first two
cases), or its length operand (operand 2) is `poison`. -/
def IntrNullArg (genv : Vellvm.Semantics.Handlers.Global.global_env) (l : local_env) :
    instr dtyp → Prop
  | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _ =>
      ∃ i, Equiv.Corr.memIntr? s = some i ∧
        ((∃ (a : dtyp × exp dtyp) (w : Bool) (av : dvalue),
          (a, w) ∈ Equiv.Whole.GlueF4.intrAccesses i (args.map Prod.fst) ∧
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av ∧
          (av = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, av = Equiv.Ops.vptr (addr, some []))) ∨
        ∃ (tl : dtyp) (el : exp dtyp), (args.map Prod.fst)[2]? = some (tl, el) ∧
          Equiv.Sim.LocalsLive4.atomVal4 l genv (some tl) el = some (.DVALUE_Base .DVALUE_Poison))
  | _ => False

/-- **A memory intrinsic of length `0` through allocation pointers**:
the length operand's `unsigned` value is `0`, and every accessed pointer
operand is an allocation's pointer (`addr_opd4`'s third case), possibly outside its block's
`[0, 2^64)` (so the site lemmas' `hlo`/`hoff` may fail). Both sides do nothing. -/
def IntrLen0 (genv : Vellvm.Semantics.Handlers.Global.global_env) (μ : MemMap)
    (m : LLVM2Lean.IR.Mem) (l : local_env) : instr dtyp → Prop
  | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _ =>
      ∃ (i : LLVM2Lean.IR.Intrinsic) (tl : dtyp) (el : exp dtyp) (lv : dvalue) (lb : dvalue_base),
        Equiv.Corr.memIntr? s = some i ∧ (args.map Prod.fst)[2]? = some (tl, el) ∧
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some tl) el = some lv ∧
        dvalue_to_dvalue_base lv = raise_ret lb ∧ dvalue_base_int_unsigned lb = 0 ∧
        ∀ a w, (a, w) ∈ Equiv.Whole.GlueF4.intrAccesses i (args.map Prod.fst) →
          ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z),
            Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 =
              some (Equiv.Ops.vptr (addr, some [aid])) ∧
            μ.ι.blockOf aid = some (b, base) ∧ Equiv.Sim.InstrF4Mem.LivePtrB μ m (addr, some [aid])
  | _ => False

open Equiv.Sim.MemIntrSiteNull in
open Equiv.Sim.MemIntrSite (FillV BadV) in
/-- **The C cases together**: `memIntr_sim4`'s
premises and `IntrNullArg` or `IntrLen0`. A `poison` length is UB on both sides
(`memsetSite_lenPoison4`, `copySite_lenPoison4`); otherwise `IntrNullArg` gives an accessed operand
that is no allocation's on both sides (`BadV`/`BadL`), and `IntrLen0` gives length `0`, and
`memsetSite_C4` / `copySite_C4` close both. -/
theorem memIntr_sim4_CX {P : MemMap → local_env → St → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hfr : s.mem.frames ≠ [])
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hC : IntrNullArg genv l ins ∨ IntrLen0 genv μ s.mem l ins)
    (hP : P μ l (s.setMem s.mem)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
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
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi', hp⟩
  · rw [hp] at hpar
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
    obtain ⟨d, q, hav0, hac0, hev0, hpv0⟩ := ptr_arg4 o hE hM hL hG hO0
      (InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨x1, w1, hav1, hev1, hpv1, hx1⟩ := int_arg4 o genv hE hO1 hc1
    obtain ⟨x2, w2, hav2, hev2, hpv2, hx2⟩ := int_arg4 o genv hE hO2 hc2
    obtain ⟨v, rfl, hfill⟩ : ∃ v : LLVM2Lean.IR.PVal 8, w1 = .int 8 v ∧ FillV x1 := by
      rcases hx1 with ⟨y, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, rfl, .inl ⟨y, rfl⟩⟩
      · exact ⟨_, rfl, .inr rfl⟩
    have hevs : ∀ w2', w2 = w2' → ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr q, .int 8 v, w2', .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      rintro _ rfl p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    rcases hx2 with ⟨len, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
          (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
        rw [Equiv.Bridge.Int.unsigned_toInt]; simp
      refine memsetSite_C4X hE hM hL hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 (addrCase4_opdV hac0)
        hfill sz2 len vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _ q (addrCase4_ptrL hac0) v _ hnb ?_ hat
        htk rfl (hevs _ rfl) hA hP
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · rcases hC with ⟨i', hi'', hN'⟩ | ⟨i', tl, el, lv, lb', hi'', h2, hlv, hlb, h0, -⟩
        · rw [hi] at hi''; cases hi''
          rcases hN' with ⟨a, wr, av, ha, hav, hbad⟩ | ⟨tl, el, h2, hp2⟩
          · simp only [List.map_cons, List.map_nil, Equiv.Whole.GlueF4.intrAccesses, List.mem_cons,
              List.not_mem_nil, or_false, Prod.mk.injEq] at ha
            obtain ⟨rfl, rfl⟩ := ha
            rw [hav0] at hav; cases hav
            have hbd : BadV d := by
              rcases hbad with h | ⟨addr, h⟩ <;> cases h
              · exact .inl rfl
              · exact .inr ⟨_, rfl⟩
            exact .inr ⟨hbd, addrCase4_badL hac0 hbd⟩
          · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            rw [hav2] at hp2; cases hp2
        · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rw [hav2] at hlv; cases hlv
          cases hlb
          refine .inl ?_
          rw [hnb]
          change Vellvm.Numeric.Integers.unsigned sz2 len = 0 at h0
          rw [h0]; rfl
    · exact memsetSite_lenPoison4X hE hM hL hfr n0 _ s0 _ anns md hint hpa hfa hra hmd d x1 hfill vsz vol rfl
        (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q v hat htk rfl (hevs _ rfl)
  · rw [hp] at hpar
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
    obtain ⟨ov, fam, hfi, hint⟩ : ∃ ov fam, CopyFam ov fam i ∧
        Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some fam := by
      rcases hi' with rfl | rfl
      · refine ⟨false, _, .inl ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      · refine ⟨true, _, .inr ⟨rfl, rfl, rfl⟩, ?_⟩
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    obtain ⟨da, q, hav0, hac0, hev0, hpv0⟩ := ptr_arg4 o hE hM hL hG hO0
      (InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).1)) (hg e0 (by simp)) hc0
    obtain ⟨sa, r, hav1, hac1, hev1, hpv1⟩ := ptr_arg4 o hE hM hL hG hO1
      (InstrF3.NotArgv.of_not_mentions (fun y hy => (hx y hy).2.1)) (hg e1 (by simp)) hc1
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
    · have hnb : (Equiv.Bridge.Int.toBV sz2 len).toNat =
          (Vellvm.Numeric.Integers.unsigned sz2 len).toInt.toNat := by
        rw [Equiv.Bridge.Int.unsigned_toInt]; simp
      refine copySite_C4X hE hM hL hfr n0 _ s0 _ anns md fam ov i hfi hint hpa hfa hra hmd da sa
        (addrCase4_opdV hac0) (addrCase4_opdV hac1) sz2 len vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _
        q r (addrCase4_ptrL hac0) (addrCase4_ptrL hac1) _ hnb ?_ hat htk rfl (hevs _ rfl) hA hP
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · have hbad : ∀ {a : dvalue_base}, ((DVALUE_Base a : dvalue) = .DVALUE_Base .DVALUE_Poison ∨
            ∃ addr : Z, (DVALUE_Base a : dvalue) = Equiv.Ops.vptr (addr, some [])) → BadV a := by
          intro a h
          rcases h with h | ⟨addr, h⟩ <;> cases h
          · exact .inl rfl
          · exact .inr ⟨_, rfl⟩
        rcases hC with ⟨i', hi'', hN'⟩ | ⟨i', tl, el, lv, lb', hi'', h2, hlv, hlb, h0, -⟩
        · rw [hi] at hi''; cases hi''
          rcases hN' with ⟨a, wr, av, ha, hav, hb⟩ | ⟨tl, el, h2, hp2⟩
          · simp only [List.map_cons, List.map_nil, hacs, List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq] at ha
            rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hav0] at hav; cases hav
              exact .inr (.inl ⟨hbad hb, addrCase4_badL hac0 (hbad hb)⟩)
            · rw [hav1] at hav; cases hav
              exact .inr (.inr ⟨hbad hb, addrCase4_badL hac1 (hbad hb)⟩)
          · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            rw [hav2] at hp2; cases hp2
        · simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rw [hav2] at hlv; cases hlv
          cases hlb
          refine .inl ?_
          rw [hnb]
          change Vellvm.Numeric.Integers.unsigned sz2 len = 0 at h0
          rw [h0]; rfl
    · exact copySite_lenPoison4X hE hM hL hfr n0 _ s0 _ anns md fam ov i hfi hint hpa hfa hra hmd da sa vsz vol rfl
        (by simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl)
        fty _ _ _ _ hp hret hbulk _ _ q r hat htk rfl (hevs _ rfl)

/-- `memIntr_sim4_CX` at `P := True` (its `CodeSim4` statement). -/
theorem memIntr_sim4_C {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hfr : s.mem.frames ≠ [])
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hC : IntrNullArg genv l ins ∨ IntrLen0 genv μ s.mem l ins) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4_CX (P := fun _ _ _ => True) cfg f fn lb o genv hbulk hE hI hok hw hL hxa hM hA hfr hG hgo hC trivial).to4

/-- **`memIntr_sim4`'s null/poison case**:
`memIntr_sim4`'s premises and `IntrNullArg`. Both sides are UB for a non-empty access, and do
nothing at length `0` through `null`. Proved by `memIntr_sim4_C`. -/
theorem memIntr_sim4_nullX {P : MemMap → local_env → St → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l)
    (hP : P μ l (s.setMem s.mem))
    (hnull : IntrNullArg genv l ins) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  exact memIntr_sim4_CX cfg f fn lb o genv hbulk hE hI hok hw hL hxa hM hA hfr hG hgo (.inl hnull) hP

/-- `memIntr_sim4_nullX` at `P := True` (its `CodeSim4` statement). -/
theorem memIntr_sim4_null {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l)
    (hnull : IntrNullArg genv l ins) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4_nullX (P := fun _ _ _ => True) cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF trivial hnull).to4

/-- **`memIntr_sim4`'s length-`0` case**:
`memIntr_sim4`'s premises and `IntrLen0`. Both sides do nothing (`CodeOk4`, with
`ρ.push .unit`). Proved by `memIntr_sim4_C`. -/
theorem memIntr_sim4_len0X {P : MemMap → local_env → St → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l)
    (hP : P μ l (s.setMem s.mem))
    (h0 : IntrLen0 genv μ s.mem l ins) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  exact memIntr_sim4_CX cfg f fn lb o genv hbulk hE hI hok hw hL hxa hM hA hfr hG hgo (.inr h0) hP

/-- `memIntr_sim4_len0X` at `P := True` (its `CodeSim4` statement). -/
theorem memIntr_sim4_len0 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l)
    (h0 : IntrLen0 genv μ s.mem l ins) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4_len0X (P := fun _ _ _ => True) cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF trivial h0).to4

/-- **An access `BlockExcused` excuses but `BadIntrAccess` does not**: a
memory-intrinsic call with length `n > 0` (the fields of `CodeSim4.MemIntrExcusedI`), one of whose
accessed pointers is `InstrF3.AccessExcused` for `n` bytes and its write flag, but not
`CodeSim4.IntrAccessX`: a negative block offset with Vellvm's address still in `[0, 2^64)` (e.g.
`memset(gep @c, -1)`), a dead/freed, hidden, misaligned (`k.align = 0`) or function block. (A global
block past Vellvm's size is `IntrAccessX`: `BadIntrAccess` reads `logG`.) -/
def IntrRestX (genv : Vellvm.Semantics.Handlers.Global.global_env) (μ : MemMap)
    (m : LLVM2Lean.IR.Mem) (l : local_env) : instr dtyp → Prop
  | INSTR_Call (_, EXP_Ident (ID_Global (Name s))) args _ _ =>
      ∃ (i : LLVM2Lean.IR.Intrinsic) (a : dtyp × exp dtyp) (w : Bool) (tl : dtyp) (el : exp dtyp)
          (lv : dvalue) (lb : dvalue_base) (av : dvalue),
        Equiv.Corr.memIntr? s = some i ∧
        (a, w) ∈ Equiv.Whole.GlueF4.intrAccesses i (args.map Prod.fst) ∧
        (args.map Prod.fst)[2]? = some (tl, el) ∧
        InstrF2.atomVal2 l (some tl) el = some lv ∧
        dvalue_to_dvalue_base lv = raise_ret lb ∧ 0 < (dvalue_base_int_unsigned lb).toInt ∧
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av ∧
        AccessExcused μ m av (dvalue_base_int_unsigned lb).toInt.toNat 1 w ∧
        ¬ IntrAccessX μ m av (dvalue_base_int_unsigned lb).toInt.toNat w
  | _ => False

/-- **`memIntr_sim4`'s remaining excused-access case**: `memIntr_sim4`'s premises and
`IntrRestX`. The case is impossible. The
accessed operand is the destination (or a copy's source); `ptrArg` reads it as `poison`, an
empty-provenance pointer (no `AccessExcused` pointer), or an allocation's `LivePtrB` pointer: a live
stack block, a heap block (not dead by `MemF3`'s `HeapNotDead`, visible by `hBK`), or an alive visible
global/const block. `¬ IntrAccessX` puts the bytes inside `[0, 2^64)` and Vellvm's allocation
(`inAlloc` at `μ.size`) and forbids a `const` write; `VAddrBound` gives `0 < base`, `BlockSane4`
gives `0 < align`. So no `BlockExcused` disjunct holds (`MemIntrRest4.not_rest_access`).
Stated as `CodeSim4X P` for every `P`: the case is refuted, so the
conclusion never reads `P`. -/
theorem memIntr_sim4_restX {P : MemMap → local_env → St → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem)
    (hrest : IntrRestX genv μ s.mem l ins) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  exfalso
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA with _ | ⟨-, -, ht0, hO0, hA⟩
  rename_i la0 largs
  rcases hA with _ | ⟨-, -, ht1, hO1, hA⟩
  rename_i la1 largs
  rcases hA with _ | ⟨-, -, ht2, hO2, hA⟩
  rename_i la2 largs
  rcases hA with _ | ⟨-, -, ht3, hO3, hA⟩
  rename_i la3 largs
  rcases hA with _ | _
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
  obtain ⟨_, -, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  obtain ⟨i', a, wr, tl, el, lv, lbv, av, hi', ha, -, -, -, hpos, hav, hX, hY⟩ := hrest
  rw [hi] at hi'; cases hi'
  have hn0 : 0 < (dvalue_base_int_unsigned lbv).toInt.toNat := by omega
  -- the value an accessed pointer operand reads is `ptrArg`'s
  have hop : ∀ {dt : dtyp} {e : exp dtyp} {la : LLVM2Lean.IR.Arg},
      TyRel dt la.ty → Equiv.Corr.OpdRel m sc dt e la.val → dt = .DTYPE_Base .DTYPE_Pointer →
      la.ty = .ptr 0 → LLVM2Lean.IR.Opd.check m Γ la.val la.ty = .ok () →
      (∀ y, ex = some y → Equiv.Corr.mentionsD y e = false) → GlobalOpd m e →
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some av → False := by
    intro dt e la _ hO hdt hty hcc hxe hge hav'
    subst hdt
    rw [hty] at hcc
    obtain ⟨a', w', hav'', -, hcase⟩ := ptrArg o hE hO hL hxe hG hge hcc
    rw [hav'] at hav''; cases hav''
    refine Equiv.Sim.MemIntrRest4.not_rest_value hM hBK ?_ hn0 hX hY
    rcases hcase with h | ⟨addr, aid, -, -, -, h, -, -, hlp, -⟩
    · exact .inl h
    · exact .inr ⟨addr, aid, h, hlp⟩
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi'', hp⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, -, -, -⟩ := hpar
    have ha' : a = (dt0, e0) ∧ wr = true := by simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    obtain ⟨rfl, -⟩ := ha'
    exact hop ht0 hO0 (tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp)) (fun y hy => (hx y hy).1)
      (hg e0 (by simp)) hav
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, -, -⟩ := hpar
    have ha' : (a = (dt0, e0) ∧ wr = true) ∨ (a = (dt1, e1) ∧ wr = false) := by
      rcases hi'' with rfl | rfl <;>
        simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    rcases ha' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hop ht0 hO0 (tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp)) (fun y hy => (hx y hy).1)
        (hg e0 (by simp)) hav
    · exact hop ht1 hO1 (tyRel_ptr_inv ht1 hq1.symm) hq1.symm (hc la1 (by simp))
        (fun y hy => (hx y hy).2.1) (hg e1 (by simp)) hav

/-- `memIntr_sim4_restX` at `P := True` (its `CodeSim4` statement). -/
theorem memIntr_sim4_rest {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem)
    (hrest : IntrRestX genv μ s.mem l ins) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4_restX (P := fun _ _ _ => True) cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF hBK hrest).to4

/-- **`memIntr_sim4X` with the block meta kept**, for `walk_step4_lib_exact`'s
`llvm.mem*` arm: the same call site, whose ok result also has every block's meta unchanged
(`memset_ok`'s first half, `metaSame_memcpy`/`metaSame_memmove`; the null, zero-length and excused
paths keep `s.mem`). `memIntr_sim4X` is its corollary. -/
theorem memIntr_sim4E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  have hsame : (SiteFrag μ s ex l μ l (s.setMem s.mem) ∧ μ = μ) ∧
      ∀ b, (s.setMem s.mem).mem.meta? b = s.mem.meta? b :=
    ⟨⟨SiteFrag.same (Equiv.Sim.NoFrag4Code.NoNewFrag.refl _) rfl, rfl⟩, fun _ => rfl⟩
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA with _ | ⟨-, -, ht0, hO0, hA⟩
  rename_i la0 largs
  rcases hA with _ | ⟨-, -, ht1, hO1, hA⟩
  rename_i la1 largs
  rcases hA with _ | ⟨-, -, ht2, hO2, hA⟩
  rename_i la2 largs
  rcases hA with _ | ⟨-, -, ht3, hO3, hA⟩
  rename_i la3 largs
  rcases hA with _ | _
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
  have ht3' := TyRel.unique ht3 (.int .xH)
  obtain ⟨vsz, vol, hav3, hev3, hpv3⟩ := volArg hO3 he l genv ρ o s μ.ι
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi', hp⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain ⟨sz1, rfl, hsz1⟩ := tyRel_int_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    obtain rfl : sz1 = 8 := Pos.toNat_inj (hsz1.trans rfl)
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    obtain ⟨a0, w0, hav0, hev0, hcase0⟩ := ptrArg o hE hO0 hL (fun y hy => (hx y hy).1) hG (hg e0 (by simp)) hc0
    obtain ⟨dv1, v1, hav1, hev1, hpv1, hcase1⟩ := intArg o s genv hE hO1 hc1
    obtain ⟨dv2, v2, hav2, hev2, hpv2, hcase2⟩ := intArg o s genv hE hO2 hc2
    have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memset := by
      unfold Equiv.Corr.memIntr? at hi
      split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hnullG := memIntr_sim4_nullX (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
      hVf hfr gs hpad hG hgo hNF hsame
    rcases hcase0 with hpz | ⟨addr, aid, b, base, k, rfl, hι, rfl, hlp, hk, hpd, hpv0, hnf0⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e0), true, a0,
        by simp [Equiv.Whole.GlueF4.intrAccesses], hav0, hpz⟩⟩
    refine hcase2.elim (fun ⟨x, h1, h2⟩ => ?_) (fun ⟨h1, _⟩ => hnullG ⟨_, hi, .inr ⟨_, _, rfl, h1 ▸ hav2⟩⟩)
    subst h1 h2
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 x = 0
    · exact memIntr_sim4_len0X (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hsame ⟨_, _, _, _, _, hi, rfl, hav2, rfl, h0, fun a w' ha => by
          simp [Equiv.Whole.GlueF4.intrAccesses] at ha; obtain ⟨rfl, rfl⟩ := ha
          exact ⟨addr, aid, b, base, hav0, hι, hlp⟩⟩
    have hnb : (Equiv.Bridge.Int.toBV sz2 x).toNat = (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 x).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 x).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 x).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hY : IntrAccessX μ s.mem (Equiv.Ops.vptr (addr, some [aid]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat true
    · refine .inr (.inr ⟨[], [], _, [], _, μ, l, ρ, σ, s, rfl, rfl, rfl,
        InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr ?_))⟩)
      exact ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 x, _, hi,
        by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hY⟩
    by_cases hX : BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 true
    · exact memIntr_sim4_restX (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hBK ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 x, _, hi,
          by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩, hY⟩
    obtain ⟨⟨hlo, hoff⟩, -, hacc⟩ := InstrF3.accessOk_of_not_blockExcused hk hX
    have hlo' : base.toInt ≤ addr.toInt := by omega
    rw [← hnb] at hacc
    rcases hcase1 with ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine memsetSite_sim4E hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff v sz2 x vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl ?_ hA (fun _ hB hm => ⟨⟨SiteFrag.same hB rfl, rfl⟩, hm⟩)
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · intro p hp'
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · exact ⟨hev0, hpv0⟩
        · exact ⟨run_of_evalsTo hev1, hpv1⟩
        · exact ⟨run_of_evalsTo hev2, hpv2⟩
        · exact ⟨hev3, hpv3⟩
    · refine memsetSite_sim4_poisonE hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff sz2 x vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl ?_ hA (fun _ hB hm => ⟨⟨SiteFrag.same hB rfl, rfl⟩, hm⟩)
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · intro p hp'
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · exact ⟨hev0, hpv0⟩
        · exact ⟨run_of_evalsTo hev1, hpv1⟩
        · exact ⟨run_of_evalsTo hev2, hpv2⟩
        · exact ⟨hev3, hpv3⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain rfl := tyRel_ptr_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    obtain ⟨a0, w0, hav0, hev0, hcase0⟩ := ptrArg o hE hO0 hL (fun y hy => (hx y hy).1) hG (hg e0 (by simp)) hc0
    obtain ⟨a1, w1, hav1, hev1, hcase1⟩ := ptrArg o hE hO1 hL (fun y hy => (hx y hy).2.1) hG (hg e1 (by simp)) hc1
    obtain ⟨dv2, v2, hav2, hev2, hpv2, hcase2⟩ := intArg o s genv hE hO2 hc2
    have hacs : Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
        (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] =
        [((.DTYPE_Base .DTYPE_Pointer, e0), true), ((.DTYPE_Base .DTYPE_Pointer, e1), false)] := by
      rcases hi' with rfl | rfl <;> rfl
    have hnullG := memIntr_sim4_nullX (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
      hVf hfr gs hpad hG hgo hNF hsame
    rcases hcase0 with hpz | ⟨da, daid, db, dbase, dk, rfl, hdι, rfl, hdlp, hdk, -, hpv0, -⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e0), true, _,
        by simp [hacs], hav0, hpz⟩⟩
    rcases hcase1 with hpz | ⟨sa, said, sb, sbase, sk, rfl, hsι, rfl, hslp, hsk, hspd, hpv1, hsnf⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e1), false, _,
        by simp [hacs], hav1, hpz⟩⟩
    refine hcase2.elim (fun ⟨x, h1, h2⟩ => ?_) (fun ⟨h1, _⟩ => hnullG ⟨_, hi, .inr ⟨_, _, rfl, h1 ▸ hav2⟩⟩)
    subst h1 h2
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 x = 0
    · exact memIntr_sim4_len0X (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hsame ⟨_, _, _, _, _, hi, rfl, hav2, rfl, h0, fun a w' ha => by
          simp only [List.map_cons, List.map_nil, hacs, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨da, daid, db, dbase, hav0, hdι, hdlp⟩
          · exact ⟨sa, said, sb, sbase, hav1, hsι, hslp⟩⟩
    have hnb : (Equiv.Bridge.Int.toBV sz2 x).toNat = (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 x).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 x).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 x).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    have hexc : ∀ (a : dtyp × exp dtyp) (wr : Bool) (av : dvalue),
        (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
          (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av →
        IntrAccessX μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat wr →
        CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] := fun a wr av ha hav hX =>
      .inr (.inr ⟨[], [], _, [], _, μ, l, ρ, σ, s, rfl, rfl, rfl,
        InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr
        ⟨_, a, wr, _, _, _, .DVALUE_I sz2 x, av, hi, ha, rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos,
          hav, hX⟩))⟩)
    by_cases hYd : IntrAccessX μ s.mem (Equiv.Ops.vptr (da, some [daid]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat true
    · exact hexc (DTYPE_Base DTYPE_Pointer, e0) true _ (by simp [hacs]) hav0 hYd
    by_cases hYs : IntrAccessX μ s.mem (Equiv.Ops.vptr (sa, some [said]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat false
    · exact hexc (DTYPE_Base DTYPE_Pointer, e1) false _ (by simp [hacs]) hav1 hYs
    have hrest : ∀ (a : dtyp × exp dtyp) (wr : Bool) (av : dvalue),
        (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
          (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av →
        AccessExcused μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 wr →
        ¬ IntrAccessX μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat wr →
        CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] :=
      fun a wr av ha hav hX hY =>
        memIntr_sim4_restX (P := fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
          hVf hfr gs hpad hG hgo hNF hBK ⟨_, a, wr, _, _, _, .DVALUE_I sz2 x, av, hi, ha, rfl,
            (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav, hX, hY⟩
    by_cases hXd : BlockExcused μ daid dk (da.toInt - dbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 true
    · exact hrest (DTYPE_Base DTYPE_Pointer, e0) true _ (by simp [hacs]) hav0 ⟨da, daid, db, dbase, dk, rfl, hdι, hdk, hXd⟩ hYd
    by_cases hXs : BlockExcused μ said sk (sa.toInt - sbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 false
    · exact hrest (DTYPE_Base DTYPE_Pointer, e1) false _ (by simp [hacs]) hav1 ⟨sa, said, sb, sbase, sk, rfl, hsι, hsk, hXs⟩ hYs
    obtain ⟨⟨hdlo, hdoff⟩, -, hdacc⟩ := InstrF3.accessOk_of_not_blockExcused hdk hXd
    obtain ⟨⟨hslo, hsoff⟩, -, hsacc⟩ := InstrF3.accessOk_of_not_blockExcused hsk hXs
    have hdlo' : dbase.toInt ≤ da.toInt := by omega
    have hslo' : sbase.toInt ≤ sa.toInt := by omega
    rw [← hnb] at hdacc hsacc
    have hdvs : List.mapM (fun p => LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
          .DVALUE_Base (.DVALUE_I sz2 x), .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    have hev : ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr (.val (Equiv.Ops.blockPtr db da dbase)),
        .ptr (.val (Equiv.Ops.blockPtr sb sa sbase)), .int sz2.toNat (.val (Equiv.Bridge.Int.toBV sz2 x)),
        .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      intro p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨run_of_evalsTo hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    have hnopad : ∀ j < (Equiv.Bridge.Int.toBV sz2 x).toNat,
        μ.pad sb ((Equiv.Ops.blockPtr sb sa sbase).off.toNat + j) = false := fun j _ => hspd _
    have hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ j < (Equiv.Bridge.Int.toBV sz2 x).toNat,
        ∀ q jj as, s.mem.byteAt sb ((Equiv.Ops.blockPtr sb sa sbase).off.toNat + j) ≠ .frag q jj as :=
      fun _ _ _ _ _ q jj as => hsnf hNF _ q jj as
    have hsrc' : ∀ sp, (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr sb sa sbase)) = .val sp →
        ∀ o q jj as, s.mem.byteAt sp.blk o ≠ .frag q jj as := by
      intro sp hsp o q jj as; cases hsp; exact hsnf hNF o q jj as
    rcases hi' with rfl | rfl
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memcpy := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memcpySite_sim4X hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd da daid db dbase hdι
        hdlo' hdoff sa said sb sbase hsι hslo' hsoff sz2 x vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb
        (fun _ => hdacc) (fun _ => hsacc) hnopad hsrc hat htk rfl hev hA
        (fun _ h => ⟨⟨SiteFrag.same (noNewFrag_memmove (LLVMKit.MemOps.memmove_of_memcpy h) hsrc') rfl, rfl⟩,
          Equiv.Ops.metaSame_memcpy h⟩)
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memmove := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memmoveSite_sim4X hE hM hL hfr n0 _ s0 _ anns md hint hpa hfa hra hmd da daid db dbase hdι
        hdlo' hdoff sa said sb sbase hsι hslo' hsoff sz2 x vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb
        (fun _ => hdacc) (fun _ => hsacc) hnopad hsrc hat htk rfl hev hA
        (fun _ h => ⟨⟨SiteFrag.same (noNewFrag_memmove h hsrc') rfl, rfl⟩, Equiv.Ops.metaSame_memmove h⟩)

/-- **An `llvm.memcpy`/`memmove`/`memset` call site** (`CodeSim4`): a Vellvm intrinsic other than
`malloc`/`free`, related by `InstRel.call` to
LLVM2Lean's `Callee.intrinsic`, of the shape `memIntrCallOk`. Its pointer operands are locals or
`@g` (`hG`, `hgo`); the bytes a copy reads are not fragments of a pointer to a block in reach
(`hNF`). An access that Vellvm and LLVM2Lean treat differently is `ExcusedI4`'s
`MemIntrExcusedI`. `CodeSim4X (SiteFrag μ s ex l ∧ μ' = μ)` (for
`WalkLibF4.walk_lib_ok4`'s `hmal`): the ok result keeps `μ`
and the locals and writes no new fragment byte (`memset_ok`, `noNewFrag_memmove` with the source
block's `NoFrag4`), so `SiteFrag.codeFrag4` gives `RelF4Walk.noFrag4_lib`'s `hfr`/`hg`. -/
theorem memIntr_sim4X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4E cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF hBK).mono
    (fun _ _ _ h => h.1)

/-- `memIntr_sim4X` at `P := True` (its `CodeSim4` statement). -/
theorem memIntr_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim4X cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF hBK).to4

end Block

end Equiv.Sim.MemIntrSim4

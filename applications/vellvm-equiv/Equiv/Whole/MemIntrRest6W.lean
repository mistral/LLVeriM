import Equiv.Whole.MemIntrRest6
import Equiv.Sim.AddrOpdF6E

/-!
# The operand reads and the excused-rest refutation at any `wild`

`MemIntrRest6.ptr_arg6`/`ptrArg6`/`memIntr_rest6` at any `wild`. The forms read `LocalsLive6 …`
only for `NoNoprov` (refuting an accessed local `(a, some [])` facing `PtrRel.noprovNil`), which is
`True` at `wild := true`. These take `hE : WildPairsF6.EnvRel6 wild` (`CodeStep6 … wild`'s input) and
`hN : wild = false → NoNoprov ρ` (`LocalsLive6 … false`'s second half) instead, and read the operand
through `AddrOpdF6E.addr_opd6E`: at `true` `EnvRel6`'s pairing clause `WildPairs6` refutes the
`noprovNil` pair, at `false` `hN` does. The proofs use that substitution.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3
open Equiv.Sim.LocalsLive4 (GlobalsLive4 LivePtr4 atomD4)
open Equiv.Sim.InstrF4Mem (GlobalOpd LivePtrB AddrCase4 EvalsTo run_eval_global)
open Equiv.Sim.MemIntrSim4 (atomD4_of_ptr run_of_evalsTo plainVAt_ptrPoison plainVAt_ptrMeta)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (TyRel MemMap VState)
open LLVM2Lean.IR (Env Ctx Val Module M St Who)
open FVM (Orc)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (LocalsLive6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Whole.MemIntrRest6 (intrOps)

namespace Equiv.Whole.MemIntrRest6

section Block
variable [Who]

/-- `ptr_arg6` at any `wild`, from `EnvRel6 wild` and `hN` (module docstring). -/
theorem ptr_arg6W {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ex : Option local_id} (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hN : wild = false → NoNoprov ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hG : GlobalsLive4 μ m genv s)
    {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hlive : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e a.val)
    (hxa : NotArgv ex e) (hgo : GlobalOpd m e) (hc : LLVM2Lean.IR.Opd.check m Γ a.val (.ptr 0) = .ok ()) :
    ∃ (d : dvalue_base) (q : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some (.DVALUE_Base d) ∧
      AddrCase4 μ s.mem (.DVALUE_Base d) q ∧
      (a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr q), s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr q) := by
  obtain ⟨av, w, hv, hev, hcase⟩ :=
    Equiv.Sim.AddrOpdF6E.addr_opd6E o hE hN hO (atomD4_of_ptr hO) hlive hxa hG hgo hc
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

/-- `ptrArg6` at any `wild`, from `EnvRel6 wild` and `hN` (module docstring). -/
theorem ptrArg6W {wild : Bool} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hN : wild = false → NoNoprov ρ)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    {ex : Option local_id}
    (hlive : ∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      (p.eval ρ : M Val).run o s = .ret [] (.ok (.ptr w), s) ∧
      ((a = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, a = Equiv.Ops.vptr (addr, some [])) ∨
       ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
         a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
         w = .val (Equiv.Ops.blockPtr b addr base) ∧ LivePtrB μ s.mem (addr, some [aid]) ∧
         s.mem.meta? b = some k ∧ (∀ o, μ.pad b o = false) ∧
         Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr w)) := by
  obtain ⟨a, w, hav, hev, hcase⟩ := Equiv.Sim.AddrOpdF6E.addr_opd6E o hE hN hO (atomD4_of_ptr hO) hlive
    (NotArgv.of_not_mentions hxa) hG hgo hc
  refine ⟨a, w, hav, run_of_evalsTo hev, ?_⟩
  rcases hcase with ⟨ha, -⟩ | ⟨addr, ha, -⟩ | ⟨addr, aid, b, base, ha, hι, hw, hlp⟩
  · exact .inl (.inl ha)
  · exact .inl (.inr ⟨addr, ha⟩)
  · obtain ⟨k, hk, hp⟩ := hlp.meta hι
    refine .inr ⟨addr, aid, b, base, k, ha, hι, hw, hlp, hk, hp, ?_⟩
    subst hw
    exact Equiv.Sim.HeapCallSim4.plainVAt_ptr (by simp [LLVM2Lean.IR.Mem.addrOf, hk])

/-- `memIntr_rest6` at any `wild`, from `EnvRel6 wild` and `hN` (module docstring). -/
theorem memIntr_rest6W {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hN : wild = false → NoNoprov ρ)
    (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id}
    (hLP : ∀ a ∈ intrOps ins, ∀ (x : local_id) (q : Equiv.Bridge.VPtr), a.2 = EXP_Ident (ID_Local x) →
      Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hBK : BlockSane4 μ s.mem)
    (hrest : Equiv.Sim.MemIntrSim4.IntrRestX genv μ s.mem l ins) : False := by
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
  -- the accessed operand is in `intrOps`, so `hLP` gives its liveness
  have hLa := hLP a (by
    simp only [intrOps, hi, List.mem_map]
    exact ⟨(a, wr), ha, rfl⟩)
  -- the value an accessed pointer operand reads is `ptrArg6`'s
  have hop : ∀ {dt : dtyp} {e : exp dtyp} {la : LLVM2Lean.IR.Arg},
      TyRel dt la.ty → Equiv.Corr.OpdRel m sc dt e la.val → dt = .DTYPE_Base .DTYPE_Pointer →
      la.ty = .ptr 0 → LLVM2Lean.IR.Opd.check m Γ la.val la.ty = .ok () →
      (∀ y, ex = some y → Equiv.Corr.mentionsD y e = false) → GlobalOpd m e →
      (∀ (x : local_id) (q : Equiv.Bridge.VPtr), e = EXP_Ident (ID_Local x) →
        Maps.lookup x l = some (DVALUE_Base (DVALUE_Pointer q)) → ex ≠ some x → LivePtr4 μ s.mem q) →
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some dt) e = some av → False := by
    intro dt e la _ hO hdt hty hcc hxe hge hle hav'
    subst hdt
    rw [hty] at hcc
    obtain ⟨a', w', hav'', -, hcase⟩ := ptrArg6W o hE hN hO hle hxe hG hge hcc
    rw [hav'] at hav''; cases hav''
    refine not_rest_value6 hM hBK ?_ hn0 hX hY
    rcases hcase with h | ⟨addr, aid, -, -, -, h, -, -, hlp, -⟩
    · exact .inl h
    · exact .inr ⟨addr, aid, h, hlp⟩
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi'', hp⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, -, -, -⟩ := hpar
    have ha' : a = (dt0, e0) ∧ wr = true := by simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    obtain ⟨rfl, -⟩ := ha'
    exact hop ht0 hO0 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp))
      (fun y hy => (hx y hy).1) (hg e0 (by simp)) hLa hav
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, -, -⟩ := hpar
    have ha' : (a = (dt0, e0) ∧ wr = true) ∨ (a = (dt1, e1) ∧ wr = false) := by
      rcases hi'' with rfl | rfl <;>
        simpa [Equiv.Whole.GlueF4.intrAccesses] using ha
    rcases ha' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hop ht0 hO0 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht0 hq0.symm) hq0.symm (hc la0 (by simp))
        (fun y hy => (hx y hy).1) (hg e0 (by simp)) hLa hav
    · exact hop ht1 hO1 (Equiv.Sim.MemIntrSim4.tyRel_ptr_inv ht1 hq1.symm) hq1.symm (hc la1 (by simp))
        (fun y hy => (hx y hy).2.1) (hg e1 (by simp)) hLa hav

end Block

end Equiv.Whole.MemIntrRest6

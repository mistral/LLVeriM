import Equiv.Sim.TermF5Edge

/-!
# The φ slots of a jump, F5 (jump arm)

`TermF5Edge.term_sim_edge5`'s jump result gives the target's environment `ρ'` and, through
`JumpSrc`, the slot of each φ whose operand is a **local** (`ws[i]? = ρ[lvl]?`). The jump arm of
`TermStepF6.termStep6` at `wild := true` also needs the slot of a φ whose operand is **not** a local:
the operand is then a constant `c` (`OpdRel.const`, `ConstRel`), the slot `ρ'[min inherit ρ.size + i]`
holds `c`'s value, which `Const.eval c` returns at the jump's state, and it is `ValRel`-related to
Vellvm's φ value (`atomValT5`) at the φ's type.

* `phis_slots5`: `phis_sim5`'s recursion, keeping, per index, the constant and its evaluation;
* `jump_slots5`: `jump_sim5` with those slots read in `Env.jump` (`Env.getElem?_jump`);
* `term_jump_slots5`: from any run of the terminator that jumps (the arm's `hL'`), the target and
  the slots. The run fixes the jump taken (`br`, `condBr`'s side, `switch`'s case), so the statement
  reads only the run equation and `TermRel`, and `JumpSrc`/`term_sim_edge5` are left as they are.

The consumer is `TermStepF6.termStep6`'s jump arm (the `hK` premise of
`WildPairsF6Jump.wildPairs6_jump`, through `WildPairsF6Const.wildPairV_constEval`).

Status: all proved.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel MemMap)
open Equiv.Corr (ConstRel OpdRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds findBlock
  VPhis VBlock FnWit opdPtrOkD)
open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Sim.TermF4Edge (EvalsToL JumpSrc)
open Equiv.Sim.InstrF4Mem (EvalsTo GlobalOpd)
open Equiv.Sim.LocalsLive4 (GlobalsLive4 GlobalPtr)
open LLVM2Lean.IR (Env Ctx Val Opd Term Block Func Module FnId Label Ret St termB leaveB M Who SemCfg
  CallTarget checkAttrs checkAttrs_empty_ptr getMem Mem)
open FVM (Orc blockStep)

open Equiv.Sim.TermF5Edge (opd_eval5)

set_option autoImplicit false

namespace Equiv.Sim.TermF5EdgeSlot

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Slots
variable [Who]

/-- No run of `x` jumps (`.inl`): it returns, raises or diverges. -/
def NoInl {α β : Type} (x : M (α ⊕ β)) : Prop :=
  ∀ (o : Orc) (s : St) (l : List LLVM2Lean.IR.Event) (a : α) (s' : St),
    x.run o s ≠ .ret l (.ok (.inl a), s')

omit [Who] in
theorem noInl_pure_inr {α β : Type} (b : β) : NoInl (pure (.inr b) : M (α ⊕ β)) := by
  intro o s l a s' h
  rw [FVM.SemM.run_pure] at h
  simp at h

omit [Who] in
theorem noInl_bind {γ α β : Type} (x : M γ) (f : γ → M (α ⊕ β)) (h : ∀ a, NoInl (f a)) :
    NoInl (x >>= f) := by
  intro o s l b s' he
  rw [FVM.SemM.run_bind] at he
  rcases hx : x.run o s with ⟨l1, r, s1⟩ | str
  · rw [hx] at he
    cases r with
    | error e => simp at he
    | ok a =>
      simp only [FVM.T.ret_bind] at he
      rcases hf : (f a).run o s1 with ⟨l2, q⟩ | str2
      · rw [hf] at he
        simp only [FVM.T.prepend_ret, FVM.T.ret.injEq] at he
        exact h a o s1 l2 b s' (by rw [hf, he.2])
      · rw [hf] at he; simp at he
  · rw [hx] at he; simp at he

theorem noInl_leaveB (fn : Func) (ρ : Env) (r : Ret) :
    NoInl (blockStep (leaveB fn ρ r : LLVM2Lean.IR.BMl Ret)) := by
  simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
  exact noInl_bind _ _ fun _ => noInl_pure_inr _

omit [Who] in
/-- The `i`-th φ of a block, at `dt`, has a parameter type related to `dt`. -/
theorem PhiParamsRel.getElem? {phis : VPhis} {ts : List LLVM2Lean.IR.Ty}
    (h : PhiParamsRel phis ts) :
    ∀ {i : Nat} {y : local_id} {fm} {dt : dtyp} {args} {md},
      phis[i]? = some ((y, Phi fm dt args), md) → ∃ t, ts[i]? = some t ∧ TyRel dt t := by
  induction h with
  | nil => intro i y fm dt args md hi; simp at hi
  | cons htr _ ih =>
    intro i y fm dt args md hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
      obtain ⟨⟨-, -, rfl, -⟩, -⟩ := hi
      exact ⟨_, rfl, htr⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih hi

/-- **The constant φ slots across a jump** (`phis_sim5`'s recursion): the operands evaluate to
`ws`, and for a φ whose operand is not a local, the LLVM2Lean operand is a constant `c` related to
it (`ConstRel`), whose evaluation at `o`/`s` is `ws[i]` with the state unchanged, `ValRel`-related to
Vellvm's value of the operand at every LLVM2Lean type it has. -/
theorem phis_slots5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env} {s : St} {o : Orc}
    {gl : List global_id} {src : block_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hG : GlobalsLive4 μ m genv s)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g))) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true →
    (∀ x fm t args md, ((x, Phi fm t args), md) ∈ phis → ∀ a ∈ args, opdPtrOkD (t, a.2) = true) →
    ∃ ws : List Val, EvalsToL ρ os o s ws ∧ ws.length = os.length ∧
      ∀ (i : Nat) (y : local_id) fm (dt : dtyp) args md (e : exp dtyp),
        phis[i]? = some ((y, Phi fm dt args), md) →
        Vellvm.Utils.Assoc.assoc src args = some e → (∀ z, e ≠ EXP_Ident (ID_Local z)) →
        ∃ (c : LLVM2Lean.IR.Const) (u : Val), os[i]? = some (.const c) ∧ ConstRel m dt e c ∧
          ws[i]? = some u ∧ (LLVM2Lean.IR.Const.eval c : M Val).run o s = .ret [] (.ok u, s) ∧
          ∀ dv, atomValT5 l genv (some dt) e = some dv →
            ∀ t, TyRel dt t → Opd.HasTy m Γ (.const c) t → ValRel μ.ι dt dv u
  | _, _, .nil, _, _ => ⟨[], fun k => by simp [Opd.evalList], rfl,
      fun i _ _ _ _ _ _ h => by simp at h⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e op rest os has ho _ hr, hF, hP => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at hF1
    obtain ⟨⟨-, hd⟩, hall⟩ := hF1
    obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
    have ha : Equiv.Corr.atomD5 gl e' = true := hall _ hm
    have hp : opdPtrOkD (dt, e') = true := hP x fm dt ins md List.mem_cons_self _ hm
    obtain ⟨dv, w, h1, h2, h3, -⟩ := opd_eval5 (o := o) hE ho ha hd hp hG hGl
    obtain ⟨ws, g2, g4, g8⟩ :=
      phis_slots5 hE hG hGl hr hFr (fun x fm t args md hm => hP x fm t args md (List.mem_cons_of_mem _ hm))
    refine ⟨w :: ws, ?_, by simp [g4], ?_⟩
    · intro β k
      simp only [Opd.evalList, List.mapM_cons, bind_assoc] at g2 ⊢
      rw [h2]
      simp only [pure_bind]
      exact g2 (fun vs => k (w :: vs))
    · intro i y fm' dt' args' md' e0 hi hz hne
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
        obtain ⟨⟨-, -, rfl, rfl⟩, -⟩ := hi
        rw [has] at hz; cases hz
        cases ho with
        | loc hx => exact absurd rfl (hne _)
        | const hc =>
          have hev := h2 (fun v => (pure v : M Val))
          rw [bind_pure] at hev
          refine ⟨_, w, rfl, hc, rfl, by simpa using hev, fun dv' hdv t ht hty => ?_⟩
          rw [h1] at hdv; cases hdv
          exact h3 t ht hty
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact g8 i y fm' dt' args' md' e0 hi hz hne

/-- **The constant φ slots of a jump** (`jump_sim5` with `phis_slots5`): the target's environment is
`Env.jump ρ tb.inherit ws`, and the slot of a φ whose operand is not a local is its constant's
value (`Env.getElem?_jump`), `ValRel`-related to Vellvm's φ value when the target's parameters are
its φs (`PhiParamsRel`, at the edge's operand types). -/
theorem jump_slots5 {μ : MemMap} {m : Module} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hJ : Equiv.Corr.JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hw : LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s) :
    ∃ (vb : VBlock) (tb : Block) (ws : List Val),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, Env.jump ρ tb.inherit ws)), s) ∧
      ∀ (i : Nat) (y : local_id) fm (dt : dtyp) args md (e : exp dtyp),
        vb.blk_phis[i]? = some ((y, Phi fm dt args), md) →
        Vellvm.Utils.Assoc.assoc src args = some e → (∀ z, e ≠ EXP_Ident (ID_Local z)) →
        ∃ (c : LLVM2Lean.IR.Const) (u : Val), ConstRel m dt e c ∧
          (Env.jump ρ tb.inherit ws)[min tb.inherit ρ.size + i]? = some u ∧
          (LLVM2Lean.IR.Const.eval c : M Val).run o s = .ret [] (.ok u, s) ∧
          (PhiParamsRel vb.blk_phis tb.params →
            ∀ dv, atomValT5 l genv (some dt) e = some dv → ValRel μ.ι dt dv u) := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, -, -, hty, -⟩ := LLVM2Lean.IR.Edge.wf_ok hw
  simp only [List.length_nil, List.drop_zero] at hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨ws, g2, -, g8⟩ := phis_slots5 (o := o) hE hG hGl hpa (hφ vb hvb) (hφP vb hvb)
  refine ⟨vb, tb, ws, hfind, hlab, htb, ?_, fun i y fm dt args md e hi ha hne => ?_⟩
  · simp only [LLVM2Lean.IR.jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb, pure_bind]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    rw [this, g2]
    simp [FVM.blockStep_jump]
  · obtain ⟨c, u, hos, hK, hws, hev, hval⟩ := g8 i y fm dt args md e hi ha hne
    refine ⟨c, u, hK, ?_, hev, fun hpp dv hdv => ?_⟩
    · rw [Env.getElem?_jump, if_neg (by omega), Nat.add_sub_cancel_left]
      simpa using hws
    · obtain ⟨t, ht, htr⟩ := PhiParamsRel.getElem? hpp hi
      exact hval dv hdv t htr (hty (.const c, t) (List.mem_iff_getElem?.2
        ⟨i, List.getElem?_zip_eq_some.2 ⟨hos, ht⟩⟩))

end Slots

section Term
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **The constant φ slots of a terminator's jump**: a run of the terminator that jumps to `jt` with
`ρ'` (the jump arm's run equation) jumped along a related edge to the block `tgt`/`vb` labelled
`jt`, and the slot of each of `vb`'s φs whose operand from `src` is not a local is a constant's value
(`jump_slots5`): `ConstRel`, `Const.eval` at `o`/`s`, and `ValRel` with Vellvm's φ value. -/
theorem term_jump_slots5 {μ : MemMap} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {l : local_env} {ρ : Env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id} {src : block_id} {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel μ.ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : Equiv.Corr.termOkD5 gl vt = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD5 gl p.1.2) = true)
    (hφP : ∀ vb ∈ bs, ∀ x fm t args md, ((x, Phi fm t args), md) ∈ vb.blk_phis →
      ∀ a ∈ args, opdPtrOkD (t, a.2) = true)
    (hGl : ∀ g ∈ gl, GlobalOpd m (EXP_Ident (ID_Global g)))
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St)
    (hG : GlobalsLive4 μ m genv s) {jt : Label} {ρ' : Env} {s' : St}
    (hrun : (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (jt, ρ')), s')) :
    ∃ (tgt : block_id) (vb : VBlock) (tb : Block),
      findBlock tgt bs = some vb ∧ w.labels[jt]? = some tgt ∧ fn.blocks[jt]? = some tb ∧
      ∀ (i : Nat) (y : local_id) fm (dt : dtyp) args md (e : exp dtyp),
        vb.blk_phis[i]? = some ((y, Phi fm dt args), md) →
        Vellvm.Utils.Assoc.assoc src args = some e → (∀ z, e ≠ EXP_Ident (ID_Local z)) →
        ∃ (c : LLVM2Lean.IR.Const) (u : Val), ConstRel m dt e c ∧
          ρ'[min tb.inherit ρ.size + i]? = some u ∧
          (LLVM2Lean.IR.Const.eval c : M Val).run o s = .ret [] (.ok u, s) ∧
          (PhiParamsRel vb.blk_phis tb.params →
            ∀ dv, atomValT5 l genv (some dt) e = some dv → ValRel μ.ι dt dv u) := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  have key : ∀ (tgt : block_id) (j : LLVM2Lean.IR.Jump), Equiv.Corr.JumpRel m bs w sc src tgt j →
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok () →
      (blockStep (termB cfg m call f fn ρ t)).run o s =
        (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s →
      ∃ (tgt : block_id) (vb : VBlock) (tb : Block),
        findBlock tgt bs = some vb ∧ w.labels[jt]? = some tgt ∧ fn.blocks[jt]? = some tb ∧
        ∀ (i : Nat) (y : local_id) fm (dt : dtyp) args md (e : exp dtyp),
          vb.blk_phis[i]? = some ((y, Phi fm dt args), md) →
          Vellvm.Utils.Assoc.assoc src args = some e → (∀ z, e ≠ EXP_Ident (ID_Local z)) →
          ∃ (c : LLVM2Lean.IR.Const) (u : Val), ConstRel m dt e c ∧
            ρ'[min tb.inherit ρ.size + i]? = some u ∧
            (LLVM2Lean.IR.Const.eval c : M Val).run o s = .ret [] (.ok u, s) ∧
            (PhiParamsRel vb.blk_phis tb.params →
              ∀ dv, atomValT5 l genv (some dt) e = some dv → ValRel μ.ι dt dv u) := by
    intro tgt j hJ he heq
    obtain ⟨vb, tb, ws, h1, h2, h3, h4, h5⟩ := jump_slots5 (l := l) hE hJ hφ hφP hGl he o s hG
    rw [heq, h4] at hrun
    simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq, true_and] at hrun
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hrun
    exact ⟨tgt, vb, tb, h1, h2, h3, h5⟩
  cases hT with
  | ret _ _ =>
    refine absurd hrun ?_
    simp only [termB, FVM.blockStep_lift_bind]
    exact noInl_bind _ _ (fun _ => noInl_leaveB _ _ _) o s _ _ _
  | retVoid _ =>
    exact absurd hrun (noInl_leaveB fn ρ _ o s _ _ _)
  | unreachable =>
    rw [Equiv.Sim.L.blockStep_unreachable] at hrun
    simp at hrun
  | @br tgt j hJ =>
    exact key tgt j hJ (hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges]))
      (by simp [termB])
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int 1) (TyRel.int .xH) (hops (c, .int 1) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : BitVec 1, Equiv.Bridge.Int.toBV .xH x = b := ⟨_, rfl⟩
      have hL : (blockStep (termB cfg m call f fn ρ (.condBr c j1 j2))).run o s =
          (blockStep (if b = 1#1 then LLVM2Lean.IR.jumpB fn ρ [] [] j1
            else LLVM2Lean.IR.jumpB fn ρ [] [] j2 : LLVM2Lean.IR.BMl Ret)).run o s := by
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; rw [hb]; simp only [pure_bind, beq_iff_eq]
      by_cases hc : b = 1#1
      · exact key b1 j1 hJ1 (hedges ⟨Γ, [], false, j1⟩ (by simp [LLVM2Lean.IR.Term.edges]))
          (by rw [hL, if_pos hc])
      · exact key b2 j2 hJ2 (hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges]))
          (by rw [hL, if_neg hc])
    · simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind] at hrun
      erw [Equiv.Sim.Term.asCond_poison] at hrun
      simp at hrun
  | @switch sz e c dflt jd brs cs hO hJd hC =>
    simp only [Equiv.Corr.termOkD5, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int sz.toNat) (TyRel.int sz)
      (hops (c, .int sz.toNat) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : ∀ (jj : LLVM2Lean.IR.Jump),
          (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧ jj = jd) ∨
          (∃ p, cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ jj = p.2) →
          (blockStep (termB cfg m call f fn ρ (.switch sz.toNat c jd cs))).run o s =
            (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] jj : LLVM2Lean.IR.BMl Ret)).run o s := by
        intro jj hjj
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; simp only [pure_bind]
        rcases hjj with ⟨hn, rfl⟩ | ⟨p, hs, rfl⟩
        · rw [hn]
        · rw [hs]
      rcases Equiv.Sim.Term.cases_sim x hC dflt with ⟨h1, -⟩ | ⟨tgt, p, h1, hp, -, hJ⟩
      · exact key dflt jd hJd (hedges ⟨Γ, [], false, jd⟩ (by simp [LLVM2Lean.IR.Term.edges]))
          (hL jd (.inl ⟨h1, rfl⟩))
      · exact key tgt p.2 hJ
          (hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩))
          (hL p.2 (.inr ⟨p, h1, rfl⟩))
    · simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind] at hrun
      erw [Equiv.Sim.Term.asCond_poison] at hrun
      simp at hrun

end Term

end Equiv.Sim.TermF5EdgeSlot

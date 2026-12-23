import Equiv.Sim.InstrF3

/-!
# LLVM2Lean's `Mem.alloca` read off an `alloca` block-step equation

For `walk_ok4_exact`'s `alloca` case (`UBFreeF4ConverseWalk`),
`UBFreeF4ConverseAlloca.exact_step_alloca` takes the memory step as an
equation `mem.alloca size al false c = .ok (p, mem')`. The walk's `CodeOk4A` gives only the
block-step equation of the instruction (`instsB … ([.alloca …] ++ rest)` against `instsB … rest`).
At a jump terminator both sides return; LLVM2Lean's `allocaStep` (`Equiv.Ops.allocaStep_run`)
returns only by placing the block with `Mem.alloca` on the charged memory. `charged` changes only the counters (`Mem.meta?` is unchanged).
-/

namespace Equiv.Whole.UBFreeF4ConverseAllocaRun

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

variable [Who]

theorem alloca_of_instsB_eq {m : Module} {f : FnId} {fn : Func} {lb : Label} {b : Block}
    {ρ ρ' : Env} {t : Ty} {a : Nat} {o : Orc} {s s' : St}
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (tm : Term) (rest : List Inst),
      (blockStep (instsB {} m call f fn lb tm ρ
        ([.alloca t 32 (.const (.int 32 1)) a false] ++ rest))).run o s =
        (blockStep (instsB {} m call f fn lb tm ρ' rest)).run o s') :
    ∃ n c q s1, (MemInst.charged s.mem n).alloca t.allocSize (alignOr t a) false c = .ok (q, s'.mem) ∧
      ∀ (call : CallTarget → M Ret) (tm : Term),
        (blockStep (instsB {} m call f fn lb tm (ρ.push (.ptr (.val q))) [])).run o s1 =
          (blockStep (instsB {} m call f fn lb tm ρ' [])).run o s' := by
  have e := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  have hR : ∀ (E : Env) (S : St),
      (blockStep (instsB {} m (fun _ => ub "") f fn lb (.br ⟨lb, []⟩) E [])).run o S =
        .ret [] (.ok (.inl (lb, Env.jump E b.inherit [])), S) := by
    intro E S
    simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb, Opd.evalList]
  rw [hR] at e
  have hcount : ((Opd.const (.int 32 1)).eval ρ : M Val).run o s =
      .ret [] (.ok (.int 32 (.val 1#32)), s) := by
    simp only [Opd.eval_const, Const.eval_int]; rfl
  by_cases hmax : t.allocSize < Mem.maxAlloc
  · generalize hL : (MemInst.charged s.mem (({} : SemCfg).cost.alloca
      (allocaStatic lb (.const (.int 32 1))) t.allocSize)).alloca t.allocSize (alignOr t a) false
      (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) = L
    rcases L with err | ⟨q, m2⟩
    · exfalso
      simp only [List.singleton_append, instsB, stepI, blockStep_lift_bind] at e
      rw [SemM.run_bind, Equiv.Ops.allocaStep_run _ ρ _ t 32 _ a 1#32 o s hcount
        (by simpa using hmax)] at e
      rw [LLVMKit.MemOps.charge_ok (by intro b h; cases h)] at e
      simp only [LLVM2Lean.IR.MemInst.charged] at hL
      dsimp only at e
      simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_mul] at e
      rw [hL] at e; simp at e
    · have hstep := fun (call : CallTarget → M Ret) (tm : Term) =>
        (Equiv.Sim.InstrF3.blockStep_alloca1 {} m call f fn lb tm ρ [] o s t a rfl hmax q m2 hL).symm.trans
          (by simpa using h call tm [])
      refine ⟨_, _, q, _, hL.trans ?_, hstep⟩
      rw [List.append_nil, Equiv.Sim.InstrF3.blockStep_alloca1 {} m _ f fn lb _ ρ [] o s t a rfl hmax q m2 hL,
        hR] at e
      simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq, true_and] at e
      rw [← e.2]; rfl
  · exfalso
    simp only [List.singleton_append, instsB, stepI, blockStep_lift_bind] at e
    rw [SemM.run_bind, Equiv.Ops.allocaStep_max _ ρ _ t 32 _ a 1#32 o s hcount
      (by simpa using hmax)] at e
    simp at e

end Equiv.Whole.UBFreeF4ConverseAllocaRun

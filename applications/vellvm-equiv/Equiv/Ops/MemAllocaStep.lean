import Equiv.Ops.Mem
import LLVM2Lean.IR.Sem.RunSimp

/-!
# LLVM2Lean's `alloca` step against Vellvm's `Alloca`

`alloca_agree` (`Equiv/Ops/Mem.lean`) relates Vellvm's `Alloca` handler to `Mem.alloca`. The step
LLVM2Lean actually runs is `allocaStep` (`IR/Sem/Step.lean:898`). `allocaStep`, at `Mem`:

1. evaluates the count and reads it as an `iN`; a **poison count is UB** (`allocaStep_poison`).
   Vellvm's `denote_instr` raises UB on a poison count too, before the `Alloca` event
   (`Vellvm/Semantics/Denotation.lean`); that side is the instruction layer's;
2. gives **UB at `2^63` bytes or more** (`allocaStep_max`): LLVM2Lean only, **D-0036**;
3. draws the placement choice (`chooseInt`: the state's tick only);
4. charges the stack budget (`Mem.charge`, through `stackWrite_charge`). It fails with
   `stackOverflow` only under a configured budget (`cfg.budget = some _`): Vellvm's stack has no
   bound, so this is a no-claim (**H12**, scope; `allocaStep_agree`'s first case);
5. places the block (`Mem.alloca`, through `LHeap.access` = `memAccess (.alloca …)`), with
   `startsDead = false`; an `alloca` the front end marks as starting dead (`llvm.lifetime.*`) is
   **D-0028**. A placement that fails (`oom`) is a no-claim (**H2**, Vellvm's memory is
   unbounded).

`allocaStep_run` is the run of steps 3-5 at a defined count below `2^63`; `allocaStep_agree` is the
composition: under `MemRel`, `Mem.Wf` and `ProvBound` on the state before the step, the step is a
`stackOverflow` under a budget, an `oom`, or a pointer related to Vellvm's `Alloca` result, with
`MemRel`, `ProvBound` and `Mem.Wf` again on the states after it. The charge changes only the
counters `used` and `peak`, so `MemRel` crosses it by `MemRel.congr_L` and `Mem.Wf` by
`Mem.Wf.charge`.
-/

namespace Equiv.Ops

open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.LLVMEvents (Alloca)
open Vellvm.Syntax.DynamicTypes (dtyp)
open LLVM2Lean LLVM2Lean.IR FVM

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

variable [Who]

/-- **A poison count is UB** in LLVM2Lean's `alloca` step. -/
theorem allocaStep_poison (cfg : SemCfg) (ρ : Env) (st : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (o : Orc) (s : St)
    (hcount : (count.eval ρ : M Val).run o s = .ret [] (.ok (.int cw .poison), s)) :
    (allocaStep cfg ρ st false t cw count al : M Val).run o s =
      .ret [] (.error (.ub "alloca: poison element count"), s) := by
  unfold allocaStep
  rw [SemM.run_bind, hcount]
  simp [Val.asInt_int, PVal.getDefined]
  rfl

/-- **An `alloca` of `2^63` bytes or more is UB** in LLVM2Lean (**D-0036**), before any choice. -/
theorem allocaStep_max (cfg : SemCfg) (ρ : Env) (st : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (nb : BitVec cw) (o : Orc) (s : St)
    (hcount : (count.eval ρ : M Val).run o s = .ret [] (.ok (.int cw (.val nb)), s))
    (hmax : Mem.maxAlloc ≤ nb.toNat * t.allocSize) :
    (allocaStep cfg ρ st false t cw count al : M Val).run o s =
      .ret [] (.error (.ub "alloca of 2^63 bytes or more"), s) := by
  unfold allocaStep
  rw [SemM.run_bind, hcount]
  simp [Val.asInt_int, PVal.getDefined, hmax]
  rfl

/-- **The run of LLVM2Lean's `alloca` step** at a defined count below `2^63`: one placement choice
(at the state's internal tick), the stack charge, then `Mem.alloca` on the charged memory. -/
theorem allocaStep_run (cfg : SemCfg) (ρ : Env) (st : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (nb : BitVec cw) (o : Orc) (s : St)
    (hcount : (count.eval ρ : M Val).run o s = .ret [] (.ok (.int cw (.val nb)), s))
    (hmax : nb.toNat * t.allocSize < Mem.maxAlloc) :
    (allocaStep cfg ρ st false t cw count al : M Val).run o s =
      (let s1 := HasTicks.bump s ChoiceKind.int
       let c := o.int (HasTicks.tick s ChoiceKind.int)
       match s.mem.charge cfg.budget (cfg.cost.alloca st (nb.toNat * t.allocSize)) with
       | .error e => T.ret [] (.error e, s1)
       | .ok m1 => match m1.alloca (nb.toNat * t.allocSize) (alignOr t al) false c with
         | .ok (q, m2) => T.ret [] (.ok (Val.ptr (.val q)), (s1.setMem m1).setMem m2)
         | .error e => T.ret [] (.error e, s1.setMem m1)) := by
  unfold allocaStep
  rw [SemM.run_bind, hcount]
  simp [Val.asInt_int, PVal.getDefined, show ¬ Mem.maxAlloc ≤ nb.toNat * t.allocSize by omega]
  rw [stackWrite_charge, SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, run_memWrite]
  have hb : ∀ s : St, (HasTicks.bump s ChoiceKind.int).mem = s.mem := fun _ => rfl
  rw [hb]
  cases Mem.charge cfg.budget (cfg.cost.alloca st (nb.toNat * t.allocSize)) s.mem with
  | error e => rfl
  | ok m1 =>
    simp only [T.ret_bind, T.prepend_nil]
    rw [SemM.run_map, run_liftMem]
    have hm1 : ((HasTicks.bump s ChoiceKind.int).setMem m1).mem = m1 := rfl
    rw [hm1]
    show _ = match m1.alloca (nb.toNat * t.allocSize) (alignOr t al) false
      (o.get .int (HasTicks.tick s .int)) with
      | .ok (q, m2) => _
      | .error e => _
    generalize m1.alloca (nb.toNat * t.allocSize) (alignOr t al) false
      (o.get .int (HasTicks.tick s .int)) = r
    rcases r with e | ⟨q, m2⟩ <;> rfl

/-- **LLVM2Lean's `alloca` step against Vellvm's `Alloca`**. At a defined
count `nb` whose size is below `2^63` (else `allocaStep_poison`, `allocaStep_max`), with Vellvm's
element count `n` the same number, the step's run is one of:
* `stackOverflow`, only under a configured stack budget: a no-claim (**H12**);
* `oom`: a no-claim (**H2**);
* a pointer `q`, where Vellvm's `Alloca dt n align` returns a pointer `ValRel`-related to it under
  some `μ' ≥ μ`, with `MemRel`, `ProvBound` and `Mem.Wf` on the states after the step.

The state's memory is related before the step (`MemRel`, `ProvBound`, `Mem.Wf`; `PadOf` for the
map, as in `alloca_agree`), and LLVM2Lean has a frame to allocate in. `startsDead = false`
(**D-0028**). -/
theorem allocaStep_agree (cfg : SemCfg) (ρ : Env) (st : Bool) (t : Ty) (cw : Nat) (count : Opd)
    (al : Nat) (nb : BitVec cw) (o : Orc) (s : St)
    (hcount : (count.eval ρ : M Val).run o s = .ret [] (.ok (.int cw (.val nb)), s))
    (hmax : nb.toNat * t.allocSize < Mem.maxAlloc)
    (μ : MemMap) (gs) (vs : VState) (hmem : MemRel μ vs s.mem) (hw : s.mem.Wf)
    (hprov : ProvBound μ vs) (hpad : μ.PadOf gs) (dt : dtyp) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t) (n : N) (hn : n.toNat = nb.toNat) (align : Option N)
    (hfr : s.mem.frames ≠ []) :
    ∃ out s', (allocaStep cfg ρ st false t cw count al : M Val).run o s = .ret [] (out, s') ∧
      ((out = .error .stackOverflow ∧ cfg.budget.isSome) ∨
       out = .error .oom ∨
       ∃ q μ' vs' v, out = .ok (Val.ptr (.val q)) ∧
         runMemE (handle_memoryM (Alloca dt n align)) vs = .raise_ret (vs', v) ∧
         μ.Le μ' ∧ MemRel μ' vs' s'.mem ∧ ProvBound μ' vs' ∧ s'.mem.Wf ∧
         ValRel μ'.ι ptrT v (.ptr (.val q))) := by
  rw [allocaStep_run cfg ρ st t cw count al nb o s hcount hmax]
  dsimp only
  cases hch : s.mem.charge cfg.budget (cfg.cost.alloca st (nb.toNat * t.allocSize)) with
  | error e =>
    refine ⟨_, _, rfl, Or.inl ?_⟩
    unfold Mem.charge at hch
    split at hch
    · cases hch
    · cases hch
      rename_i hB
      refine ⟨rfl, ?_⟩
      cases hb : cfg.budget with
      | none => rw [hb] at hB; exact absurd rfl hB
      | some _ => rfl
  | ok m1 =>
    have hm1 : m1.blocks = s.mem.blocks ∧ m1.contents = s.mem.contents ∧
        m1.frames = s.mem.frames := by
      unfold Mem.charge at hch
      split at hch
      · cases hch; exact ⟨rfl, rfl, rfl⟩
      · cases hch
    have hmem1 : MemRel μ vs m1 := hmem.congr_L hm1.1 hm1.2.1 (by rw [hm1.2.2])
    have hw1 : m1.Wf := hw.charge hch
    have hfr1 : m1.frames ≠ [] := by rw [hm1.2.2]; exact hfr
    have hA := alloca_agree μ gs vs m1 hmem1 hw1 hprov hpad dt t hty hvoid hss n align
      (alignOr t al) (o.int (HasTicks.tick s ChoiceKind.int)) hfr1 (by rw [hn]; exact hmax)
    rw [hn] at hA
    cases hal : m1.alloca (nb.toNat * t.allocSize) (alignOr t al) false
        (o.int (HasTicks.tick s ChoiceKind.int)) with
    | error e =>
      simp only [hal]
      refine ⟨_, _, rfl, Or.inr (Or.inl ?_)⟩
      rcases AllocaAux.alloca_cases (al := alignOr t al) (c := o.int (HasTicks.tick s ChoiceKind.int))
        hfr1 hmax with ⟨q, m', h⟩ | h
      · rw [hal] at h; cases h
      · rw [hal] at h; cases h; rfl
    | ok p =>
      obtain ⟨q, m2⟩ := p
      have hA' := hA (by rw [hal]; simp [Except.map])
      rw [hal] at hA'
      simp only [hal]
      refine ⟨_, _, rfl, Or.inr (Or.inr ?_)⟩
      generalize hr : runMemE (handle_memoryM (Alloca dt n align)) vs = r at hA'
      cases hA' with
      | val a b hR =>
        obtain ⟨vs', v⟩ := a
        obtain ⟨μ', hle, hmem', hprov', hval⟩ := hR
        exact ⟨q, μ', vs', v, rfl, rfl, hle, hmem', hprov', hw1.alloca hal, hval⟩

end Equiv.Ops

import Equiv.Whole.PrefixLockGen

/-!
# The L4 core at `J`

`PrefixLockL4`'s top, re-parametrised over `(Kp, J, Ctx)` (`PrefixLockGen`):

* `LkJ.lockAt`: `LkJ` gives facts 1 and 2 (`LockAtJ`).
* `stop_case_gen`: the stop case at `J`, from `ConvJ_stmt Kp J` and `KeptBad4 Kp` (in place of
  `converse4_stmt` and `kept_bad4`).
* `prefixLock_of_legs_gen`: `prefixLockK_stmt Kp` from the six legs at `J` (`path_lock` with the
  six cases), the mirror of `PrefixLockL4.prefixLock_of_legs`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.PrefixLockGenL4

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF4 (Reach4 VStep4 Bad4)
open Equiv.Whole.GlueF1 (SegV SegL restL)
open Equiv.Whole.UBFreeF4 (Setting)
open Equiv.Whole.UBFreePrefixLockF4 (BadUB4)
open Equiv.Whole.UBFreePrefixLockProofF4 (DoneL SimPos stop_case_stmt path_lock reach4_step
  badUB4_callers badRange_callers badIntrRange_callers)
open Equiv.Whole.PrefixLockL4 (KL simPos_entry)
open Equiv.Whole.PrefixLockGen
open LLVM2Lean.IR (Module FnId Event)
open FVM (Orc)

set_option autoImplicit false

/-- `UBFreePrefixLockProofF4.LockAt` at `J` (facts 1 and 2: `R_F4XJ` and LLVM2Lean's run). -/
def LockAtJ (J : PosInv) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) (z : VPos) : Prop :=
  ∃ μ cv cl, R_F4XJ J q ws m F genv o μ z cv cl ∧
    ∃ (evs : List Event) (K : KL),
      (∀ e s, K (.error e, s) = .ret [] (.error e, s)) ∧
      Equiv.Whole.runL m f args o = FVM.T.prepend evs (restL m o cl >>= K)

/-- `LkJ` gives the stop case's `LockAtJ` (facts 1 and 2). -/
theorem LkJ.lockAt {J : PosInv} {q : mcfg dtyp} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} {f : FnId} {args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)}
    {z : VPos} (h : LkJ J q ws m F genv o f args z) : LockAtJ J q ws m F genv o f args z := by
  obtain ⟨μ, cv, cl, evs, K, hR, hK, hrun, -⟩ := h
  exact ⟨μ, cv, cl, hR, evs, K, hK, hrun⟩

/-- **The stop case at `J`**: `UBFreePrefixLockProofF4.stop_case` with `ConvJ_stmt Kp J` for
`converse4_stmt` and `KeptBad4 Kp` for `kept_bad4`. -/
theorem stop_case_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv} (hKB : KeptBad4 Kp)
    (hCv : ConvJ_stmt Kp J) {p : Equiv.Fragment.Prog} {file : String} (ws : List FnWit)
    (m : Module) (hS : Setting p m file) (hK : Kp p) (F : FTab) (genv : rmap dvalue) (o : Orc)
    (f : FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    {Lk : VPos → Prop} (hLk : ∀ z, Lk z → LockAtJ J (Equiv.Corr.lower p) ws m F genv o f args z) :
    stop_case_stmt (Equiv.Corr.lower p) F (Reach4 p F) Lk (DoneL m f args o) := by
  intro x z hx hz hs hb
  obtain ⟨ht, hst, hl, -⟩ := hs
  obtain ⟨-, hnr, hnir⟩ := hKB p hK F x hx (by
    unfold Bad4
    rcases hb with h | ⟨h, -⟩ | h | ⟨h, -⟩ | h | h
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inl h))))
  obtain ⟨μ, cv, cl, ⟨hSg, d, w, hH, hG, hGLog, hLib, hA⟩, evs, K, hK0, hrun⟩ := hLk z hz
  have hM : Equiv.Whole.RelF4.MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXJ J (Equiv.Corr.lower p) genv μ d z cl) (some z) := by
    rcases hA with hA | hM
    · exact (Equiv.Whole.RelF4.atBlock_mid4 _ ws m F genv o hH hA).toMid
    · exact hM.toMid
  obtain ⟨msg', s', hub⟩ := hCv p m file ws F genv o hS hK hC hH hSg hG hGLog hLib hM
    (badUB4_callers ht hst hl hb) (badRange_callers ht hst hl hnr) (badIntrRange_callers ht hst hl hnir)
  refine ⟨evs, msg', s', ?_⟩
  rw [hrun]
  unfold Equiv.Whole.GlueF1.restL
  rw [hub]
  simp [Equiv.Whole.GlueF1.contL, hK0]

/-- **`prefixLockK_stmt Kp` from the six legs at `J`** (the mirror of
`PrefixLockL4.prefixLock_of_legs`): the entry leg gives `LkJ` at `Reach4`'s entry witness `x0`
(or `Done`), and `path_lock` follows the real `VSteps4` path to the `BadUB4` position. -/
theorem prefixLock_of_legs_gen {Kp : Equiv.Fragment.Prog → Prop} {J : PosInv}
    (hKB : KeptBad4 Kp) (hCv : ConvJ_stmt Kp J)
    (hE : leg_entry_gen_stmt Kp J) (hI : leg_instr_gen_stmt Kp J) (hJ : leg_jump_gen_stmt Kp J)
    (hC : leg_call_gen_stmt Kp J) (hR : leg_ret_gen_stmt Kp J) (hL : leg_lib_gen_stmt Kp J) :
    prefixLockK_stmt Kp := by
  intro p m file hS hK
  obtain ⟨f, args, hst, hE'⟩ := hE p m file hS hK
  refine ⟨f, args, hst, ?_⟩
  intro o hO F x hx hb
  obtain ⟨ws, hcw⟩ := hS.2.2.1.1
  have hctx : LegCtxK Kp p m file ws o f args := ⟨hS, hK, hcw, hst, hO⟩
  have hx' := hx
  obtain ⟨fv, a, s0, x0, ht, hm, hs, he, hg, ha, hp⟩ := hx'
  have hx0 : Reach4 p F x0 := ⟨fv, a, s0, x0, ht, hm, .refl _, he, hg, ha, hp⟩
  rcases hE' ws o hctx F fv a s0 x0 ht hm he hg ha hp with hd | hz0
  · obtain ⟨evs, why, s, h⟩ := hd
    exact ⟨evs, why, s, h⟩
  obtain ⟨evs, why, s, h⟩ := path_lock (q := Equiv.Corr.lower p) (F := F) (Ok := Reach4 p F)
    (Lk := LkJ J (Equiv.Corr.lower p) ws m F x0.st.2.2 o f args) (Done := DoneL m f args o)
    (fun _ _ hx h => reach4_step hx h)
    (Equiv.Whole.PrefixLockInstrF4.instr_case_of_follow (hI p m file ws o f args hctx F _))
    (Equiv.Whole.PrefixLockJumpF4.jump_case_of_follow (hJ p m file ws o f args hctx F _))
    (hC p m file ws o f args hctx F _)
    (Equiv.Whole.UBFreePrefixLockCallRet.ret_case (hR p m file ws o f args hctx F _))
    (Equiv.Whole.PrefixLockLibF4.lib_case_of_follow (hL p m file ws o f args hctx F _))
    (stop_case_gen hKB hCv ws m hS hK F _ o f args hcw (fun _ h => LkJ.lockAt h))
    hs hx0 hz0 (simPos_entry hm) hb
  exact ⟨evs, why, s, h⟩

end Equiv.Whole.PrefixLockGenL4

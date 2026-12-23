import Equiv.Whole.StartLinkStepEnvMalloc
import Equiv.Whole.StartLinkExtraReach
import Equiv.Whole.ArgvStrAvoidKeep
import Equiv.Whole.UBFreeOracleIndepAAux

/-!
# `SizeGeU`: the unlinked run keeps at least `Cut.initU` blocks (proved)

`SizeGeU m lm file f args o` (`StartLinkStepEnvMalloc`) at `stepSim_stmt`'s binders (`Hyp`):

* **The set-up.** `initModule m` from `St.init` returns with `1 + initBlocks m = Cut.initU` blocks
  (`ExtraReach.kt_initModule_blocks`, the initialisers evaluate purely, `MemInvInitF4.heval_of`).
  `main`'s arguments (`mainArgsL`) only allocate globals and write bytes, so the count does not
  drop (`kt_mainArgsL_sizeGe`).
* **The steps.** No machine step removes a block (`ArgvStrEq.size_step`).

The `malloc` arm reads it for `hnext` (with `Cut.ren`'s last arm and `MemRen.next`).
-/

open LLVM2Lean LLVM2Lean.IR LLVM2Lean.IR.CallKept FVM
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvMalloc

namespace Equiv.Whole.StartLinkSizeGeU
set_option autoImplicit false

section
variable [Who]

/-- `argvSetupL` does not drop blocks. -/
theorem kt_argvSetupL_sizeGe (file : String) (k : Nat) :
    KT (fun s => k ≤ s.mem.blocks.size) (Equiv.Sim.L.argvSetupL file : M Val)
      (fun _ s => k ≤ s.mem.blocks.size) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ s => k ≤ s.mem.blocks.size) fun s hs str mm e => ?_).bind
    fun str => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    obtain ⟨-, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    show k ≤ mm.blocks.size
    rw [j]; exact Nat.le_succ_of_le h1
  refine (KT.memWrite (Q := fun _ s => k ≤ s.mem.blocks.size) fun s hs mm e => ?_).bind
    fun _ => ?_
  · cases e; show k ≤ (s.mem.writeBytes _ _ _).blocks.size
    rw [LLVM2Lean.IR.Mem.blocks_writeBytes]; exact hs
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun _ s => k ≤ s.mem.blocks.size) fun s hs arr mm e => ?_).bind
    fun arr => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    obtain ⟨-, j, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
    show k ≤ mm.blocks.size
    rw [j]; exact Nat.le_succ_of_le h1
  refine (KT.memWrite (Q := fun _ s => k ≤ s.mem.blocks.size) fun s hs mm e => ?_).bind
    fun _ => KT.pure _ fun _ h => h
  cases e; show k ≤ (s.mem.writeBytes _ _ _).blocks.size
  rw [LLVM2Lean.IR.Mem.blocks_writeBytes]; exact hs

/-- `mainArgsL`'s set-up does not drop blocks. -/
theorem kt_mainArgsL_sizeGe {file : String} {fn : Func} {args : M (List Val)} (k : Nat)
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun s => k ≤ s.mem.blocks.size) args (fun _ s => k ≤ s.mem.blocks.size) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    exact (kt_argvSetupL_sizeGe file k).bind fun v => KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

end

/-- `Cut.initU` is `initModule`'s block count. -/
theorem initU_eq (m lm : Module) :
    (Cut.ofLink m lm).initU = 1 + ExtraReach.initBlocks m := by
  simp only [Cut.initU, Cut.ofLink, ExtraReach.initBlocks]
  have hf : (fun x : Func => x.addrCount) = Func.addrCount := rfl
  simp only [hf]
  omega

/-- **The set-up ends with at least `Cut.initU` unlinked blocks.** -/
theorem sizeGe_start {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hst : startL m file = some (f, args)) {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) :
    (Cut.ofLink m lm).initU ≤ s.mem.blocks.size := by
  letI : Who := Who.main
  have heval := Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc)
  obtain ⟨fn, ha⟩ := UBFreeOracleIndepAAux.startL_args hst
  have hk : KT (fun s => s.mem.blocks.size = 1) (mainSetupG m f args)
      (fun _ s => 1 + ExtraReach.initBlocks m ≤ s.mem.blocks.size) := by
    unfold mainSetupG
    refine (ExtraReach.kt_initModule_blocks m heval 1).bind fun _ => ?_
    refine KT.bind (R := fun _ s => 1 + ExtraReach.initBlocks m ≤ s.mem.blocks.size)
      ((kt_mainArgsL_sizeGe _ ha).conseq (fun s hs => Nat.le_of_eq hs.symm) fun _ _ h => h)
      fun vs => KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  rw [initU_eq]; exact this

/-- **`SizeGeU`** at `stepSim_stmt`'s binders. -/
theorem sizeGeU {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} (h : Hyp p m lm file f args o) :
    SizeGeU m lm file f args o := by
  intro xU hx
  induction hx with
  | start hrun => exact sizeGe_start h.inF4 h.corr h.start hrun
  | step _ hm ih => exact Nat.le_trans ih (ArgvStrEq.size_step hm)

end Equiv.Whole.StartLinkSizeGeU

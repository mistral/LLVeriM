import Equiv.Whole.UBFreeOracleIndepAAux
import Equiv.Ops.AddrsKeep
import Equiv.Whole.UBFreeOracleIndepABase
import Equiv.Whole.UBFreeOracleIndepBEnv

/-!
# `GlobStartCase`, and `GlobStepCase` from one fact

`UBFreeOracleIndepAAux` leaves two named hypotheses, `GlobStartCase` and
`GlobStepCase`. This file proves `GlobStartCase` (`globStartCase`, a `KT` walk of `mainSetupG`
with the invariant `StartInv`), and splits `GlobStepCase` along `GlobOk`'s two parts:

* **The address table** (`s.addrs.globals`): one machine step keeps it (`addrs_step`). The
  primitives `init`, `fnStep` and `fnResume` keep it by `Equiv.Ops.AddrsKeep`'s `akeeps_*`, and
  `EnvFrame.resume` by the same walk (`akeeps_envResume`). `AddrsKeep` has no lemma for the
  environment step `envStep`, since `Libc.exec` ranges over every library function; in the
  setting the module's declarations are built-ins (`DeclsBuiltin`), and `akeeps_envStep`
  walks those four arms with `UBFreeOracleIndepB`'s `ekeeps_*`.
* **The memory**: every block that is live and owned by no frame stays so across a machine step
  (`MemGlobKeep`). This is the named hypothesis `GlobMemStep`, stated at the reached configurations
  of `invOwn4_stmt`'s setting with a well-formed memory, exactly as `GlobStepCase`.

`globStepCase_of` proves `GlobStepCase` from `GlobMemStep`. The memory part is what is left of
`GlobStepCase`: no step writes `.dead` to a block outside every frame (`endAll` takes the top
frame's blocks or a `byval` copy, `lifetime` end only a block of the top frame, `alloca` a fresh
id), and no frame registers an existing block (`MemInst.GRel.unowned`).
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepARoute Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepAReach

set_option autoImplicit false

/-! ## Statements -/

/-- **A memory step keeps the globals' blocks**: every block of `mm` that is live and owned by no
frame is so in `mm'`. -/
def MemGlobKeep (mm mm' : Mem) : Prop :=
  ∀ b : BlockId, BlkLive mm b → (∀ fr ∈ mm.frames, b ∉ fr.blks) →
    BlkLive mm' b ∧ ∀ fr ∈ mm'.frames, b ∉ fr.blks

/-- **One continuing machine step keeps the globals' blocks** (named hypothesis), at the reached
configurations of `GlobStepCase`. -/
def GlobMemStep : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ x x' l, ReachL m f args o x → x.2.mem.Wf →
      machineT {} m o x = .ret l (.inl x') → MemGlobKeep x.2.mem x'.2.mem

/-! ## The address table -/

section
variable {w : Who}

/-- `EnvFrame.resume` keeps the address table. -/
theorem akeeps_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.addrs (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  open Equiv.Ops.AddrsKeep in
  cases r <;> unfold EnvFrame.resume <;> simp only [wholeMem_mem] <;> keeps

open Equiv.Ops.AddrsKeep Equiv.Whole.UBFreeOracleIndepB in
attribute [local semwalk] ekeeps_withLimits ekeeps_beginExit ekeeps_prelude ekeeps_builtinResult
  ekeeps_checkArgs ekeeps_exec_malloc ekeeps_exec_free ekeeps_exec_puts ekeeps_exec_putchar

/-- Exit processing (`exitStep`: an `atexit` handler's call, or the end) keeps the address
table. -/
theorem akeeps_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    Fixes StG.addrs (exitStep m e how : M StepRes) := by
  open Equiv.Ops.AddrsKeep in
  unfold exitStep; keeps

/-- **An F4 environment step keeps the address table** (`DeclsBuiltin`: the declaration is
`malloc`, `free`, `puts` or `putchar`, whose `Libc.exec` arms `UBFreeOracleIndepB`'s `ekeeps_*`
walk), as `UBFreeOracleIndepAStack.rets_envStep`. -/
theorem akeeps_envStep (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Fixes StG.addrs (envStep cfg m e : M StepRes) := by
  open Equiv.Ops.AddrsKeep in
  unfold envStep
  cases he : e.exit with
  | some how => exact akeeps_exitStep m e how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      refine Fixes.of_run fun o s l r s' h => ?_
      have h0 : (throwIllFormed "call: no such declaration" : M Decl).run o s =
          .ret [] (.error (.illFormed "call: no such declaration"), s) := rfl
      rw [SemM.run_bind, h0] at h
      simp at h
      rw [h.2.2]
    | some dc =>
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      rcases hf with rfl | rfl | rfl | rfl <;> keeps

end

/-- **One continuing machine step of an F4 module keeps the address table**. -/
theorem addrs_step {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc} {x x' : MCfg}
    {l : List Event} (hm : machineT {} m o x = .ret l (.inl x')) : x'.2.addrs = x.2.addrs := by
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h ⊢
  match c, h with
  | .call cc st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_init {} m cc).run h1
  | .exec (.fn fr) st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_fnStep {} m fr).run h1
  | .exec (.env e) st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (akeeps_envStep {} hdb e).run h1
  | .ret r [], h =>
    simp [mstep, SemM.run_pure] at h
  | .ret r (.fn fr :: st), h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_fnResume m fr r).run h1
  | .ret r (.env e :: st), h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (akeeps_envResume e r).run h1

/-! ## `GlobStepCase` -/

/-- **`GlobStepCase` from `GlobMemStep`**: the address table is the same after the step
(`addrs_step`, the module's declarations being F4's built-ins by `InSetting`), and each of its
blocks (and block 0) stays live and owned by no frame. -/
theorem globStepCase_of (hM : GlobMemStep) : GlobStepCase := by
  intro m f args o hC x x' l hx hw hG hm
  obtain ⟨p, file, hs, -, -⟩ := id hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  have hA := addrs_step hdb hm
  intro b hb
  rw [hA] at hb
  obtain ⟨hl, hf⟩ := hG b hb
  exact hM m f args o hC x x' l hx hw hm b hl hf

/-! ## `GlobStartCase` -/

/-- The set-up's invariant: the blocks of `GlobOk` are live, and there is no frame. -/
def StartInv (s : St) : Prop :=
  (∀ b : BlockId,
    (b = 0 ∨ ∃ (g : Nat) (p : Ptr), s.addrs.globals[g]? = some p ∧ p.blk = b) →
      BlkLive s.mem b) ∧ s.mem.frames = []

theorem StartInv.globOk {s : St} (h : StartInv s) : GlobOk s :=
  fun b hb => ⟨h.1 b hb, fun fr hfr => by rw [h.2] at hfr; cases hfr⟩

theorem StartInv.allocGlobal {s : St} (h : StartInv s) {size al c : Nat} {ro u : Bool}
    {sp : AddrSpace} {r : Region} {p : Ptr} {mm : Mem}
    (e : s.mem.allocGlobal size al ro c u sp r = .ok (p, mm)) : StartInv (s.setMem mm) := by
  obtain ⟨-, -, hold, -⟩ := Equiv.Ops.MemInvInitF4.allocGlobal_eq e
  unfold Mem.allocGlobal at e
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
  refine ⟨fun b hb => ?_, h.2⟩
  obtain ⟨k, hk, hl⟩ := h.1 b hb
  have hlt : b < s.mem.blocks.size := by
    simp only [Mem.meta?] at hk
    exact (Array.getElem?_eq_some_iff.1 hk).1
  exact ⟨k, (hold b hlt).trans hk, hl⟩

theorem StartInv.writeBytes {s : St} (h : StartInv s) (b : BlockId) (o : Nat) (bs : List Byte) :
    StartInv (s.setMem (s.mem.writeBytes b o bs)) := h

section
variable [Who]

theorem kt_argvSetupL_start (file : String) :
    KT StartInv (Equiv.Sim.L.argvSetupL file : M Val) (fun _ => StartInv) := by
  unfold Equiv.Sim.L.argvSetupL
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ => StartInv) fun s hs str mm e => ?_).bind fun str => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    exact StartInv.allocGlobal (s := HasTicks.bump s₀ ChoiceKind.int) h1 e
  refine (KT.memWrite (Q := fun _ => StartInv) fun s hs mm e => ?_).bind fun _ => ?_
  · cases e; exact hs.writeBytes _ _ _
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c2 => ?_
  refine (KT.liftMem (Q := fun _ => StartInv) fun s hs arr mm e => ?_).bind fun arr => ?_
  · obtain ⟨s₀, h1, rfl⟩ := hs
    exact StartInv.allocGlobal (s := HasTicks.bump s₀ ChoiceKind.int) h1 e
  refine (KT.memWrite (Q := fun _ => StartInv) fun s hs mm e => ?_).bind fun _ =>
    KT.pure _ fun _ h => h
  cases e; exact hs.writeBytes _ _ _

theorem kt_mainArgsL_start {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) : KT StartInv args (fun _ => StartInv) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    exact (kt_argvSetupL_start file).bind fun v => KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

end

/-- **`GlobStartCase`**: after `mainSetupG`, block 0 and every block of the address table's globals
are live, and there is no frame. `initModule` from `St.init` gives `FJ` (every non-null block
alive, no frame), the table below the block count (`kt_initModule_FJ`) and block 0 alive
(`null0_of_chains`); `mainArgsL` only allocates globals and writes bytes. -/
theorem globStartCase : GlobStartCase := by
  intro m f args o hC l c s hrun
  have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hC
  obtain ⟨p, file, ⟨hp, -, hc, -, -⟩, hst, -⟩ := hC
  have heval := Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc)
  obtain ⟨fn, ha⟩ := startL_args hst
  have hk : KT (fun s => s = St.init) (Equiv.Whole.mainSetupG m f args) (fun _ => StartInv) := by
    unfold Equiv.Whole.mainSetupG
    refine (KT.and (KT.conseq (@UBFreeOracleIndepB.kt_initModule_FJ Who.main m
        (UBFreeOracleIndepB.globals_of_inF4L hm))
        (fun s hs => by subst hs; exact UBFreeOracleIndepB.FJ.empty) fun _ _ h => h)
      ((@Equiv.Ops.MemInvInitF4.initModule_inv Who.main m heval St.init).conseq (fun _ h => h)
        fun _ _ h => by
          obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := h
          exact @null0_of_chains Who.main _ _ _ _ _ _ hG hF hI)).bind fun _ => ?_
    · refine KT.bind (R := fun _ => StartInv) ?_ fun vs => KT.pure _ fun _ h => h
      refine (@kt_mainArgsL_start Who.main _ _ _ ha).conseq (fun s ⟨⟨hJ, hA⟩, hN⟩ => ?_)
        fun _ _ h => h
      refine ⟨fun b hb => ?_, hJ.2.2.2.1⟩
      rcases hb with rfl | ⟨g, q, hq, rfl⟩
      · obtain ⟨k, hk, hl⟩ := hN
        exact ⟨k, hk, by rw [hl]; decide⟩
      · have hlt := hA.1 q (Array.mem_toList_iff.2 (Array.mem_of_getElem? hq))
        obtain ⟨k, hk⟩ : ∃ k, s.mem.meta? q.blk = some k :=
          ⟨_, Array.getElem?_eq_getElem hlt⟩
        by_cases h0 : q.blk = 0
        · obtain ⟨k', hk', hl⟩ := hN
          rw [h0]
          exact ⟨k', hk', by rw [hl]; decide⟩
        · exact ⟨k, hk, by rw [hJ.2.2.1 _ k hk h0]; decide⟩
  have := hk.run (o := o) (s := St.init) rfl
  rw [hrun] at this
  exact this.globOk

end Equiv.Whole.UBFreeOracleIndepAAux

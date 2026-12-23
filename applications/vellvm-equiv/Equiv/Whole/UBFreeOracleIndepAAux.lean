import Equiv.Whole.UBFreeOracleIndepAReachResume
import Equiv.Sim.NoFrag4MemExamples
import Equiv.Whole.UBFreeOracleIndepAEnvFacts

/-!
# `UBFreeOracleIndepAAux`: `Mem.Wf` and the globals' blocks along `ReachL`

Two facts about every
configuration that `runL`'s machine reaches (`ReachL`, `LibOkExact.lean:57`) in `invOwn4_stmt`'s
setting (`UBFreeOracleIndepAReach.InSetting`). The .ops step case (`vOwned_of_opsBlk`'s `hG`) and
(d) use them:

* **`Mem.Wf`** of the memory.
* **`GlobOk`**: block 0 and the block of every entry of the global address table
  (`s.addrs.globals`) are live (`BlkLive`), and no memory frame owns them.

`auxReach_stmt` is the statement. `hG_of_globOk` turns `GlobOk` into the `hG` premise of .ops's
`vOwned_of_opsBlk`, at any depth `d`.

## What is proved and what is a hypothesis

The induction follows `UBFreeOracleIndepAReach.invOwn4_of_reach`: the set-up, then one continuing
`machineT` step (`machineT_inl`), split over the machine state.

* **`Mem.Wf`** (`wf_of_reach`) is proved for every transition from LLVM2Lean's own `WfK` lemmas:
  the set-up by `kt_initModule_copyStack` and `kt_argvSetupL_wf`, `init` by `viewK_init`,
  `fnStep` by `wfK_fnStep`, `envStep` by `wfK_envStep`, `EnvFrame.resume` by `wfK_envResume`.
  `fnResume` is `wfK_fnResumeL` once it runs as its layer view (`fnResume_eq_layer`). That needs
  `CopiesOK` of the suspended frame's call-site arguments: the one named hypothesis
  **`ResumeCopiesCase`**. In F4 every call-site argument has the default attributes, so no
  argument is `byval` and `CopiesOK` holds without any fact about memory (`copiesOK_of_noByval`).
  `resumeCopiesCase_of` derives it from `UBFreeOracleIndepAReachResume`'s `ResumeF4Stmt` (the suspended frame is
  `FrameF4`), so `Mem.Wf` along `ReachL` has no hypothesis of its own: `wf_of_reach_F4`.
* **`GlobOk`** has two named hypotheses: **`GlobStartCase`** (after `mainSetupG`) and
  **`GlobStepCase`** (one continuing step from a reached configuration whose memory is `Wf` and
  satisfies `GlobOk`). Why they are expected to hold in F4: a block becomes dead only through
  `popFrame`/`endAll` (frame blocks), `lifetime.end` and `stackrestore` (not F4 declarations), or
  a `byval` copy's end (no `byval` in F4). `free` marks heap blocks `.freed`, not `.dead`. A
  frame's `blks` grows only by `alloca`, with a fresh block. `addrs` is fixed after
  `initModule` (`Equiv.Ops.AddrsKeep`).

`auxReach_of_cases` assembles the statement from the three hypotheses.

`builtinExecKeeps_of_aux : auxReach_stmt → BuiltinExecKeeps` discharges `UBFreeOracleIndepAEnvCase`'s second
hypothesis. It is `UBFreeOracleIndepAEnvFacts`' `builtinExecKeeps_of` with `ReachNullOk` replaced by `UBFreeOracleIndepAAux`:
`GlobOk` at block 0 gives null's ownership (`vOwned_null_of_globOk`), so no fact about block 0's
kind is needed.

There is no `sorry`. The case hypotheses are named `Prop`s, not axioms.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept LLVM2Lean.IR.MemInst Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach

set_option autoImplicit false

/-! ## Statements -/

/-- **The globals' blocks are live and owned by no frame**: block 0 (the null pointer's) and the
block of every entry of the global address table. -/
def GlobOk (s : St) : Prop :=
  ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), s.addrs.globals[g]? = some p ∧ p.blk = b) →
    BlkLive s.mem b ∧ ∀ fr ∈ s.mem.frames, b ∉ fr.blks

/-- **`UBFreeOracleIndepAAux` (statement)**: every configuration `runL`'s machine reaches in `invOwn4_stmt`'s
setting has a well-formed memory and satisfies `GlobOk`. -/
def auxReach_stmt : Prop :=
  ∀ m f args o, InSetting m f args o → ∀ x, ReachL m f args o x → x.2.mem.Wf ∧ GlobOk x.2

/-- **`GlobOk` in .ops's `hG` shape** (`vOwned_of_opsBlk`), at every depth: a block that no
memory frame owns satisfies `∀ i, FrameOwns mm i b → i < d` vacuously. -/
theorem hG_of_globOk {s : St} (h : GlobOk s) (d : Nat) :
    ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), s.addrs.globals[g]? = some p ∧ p.blk = b) →
      BlkLive s.mem b ∧ ∀ i, FrameOwns s.mem i b → i < d := by
  intro b hb
  obtain ⟨hl, hf⟩ := h b hb
  refine ⟨hl, fun i ⟨fr, h1, h2⟩ => absurd h2 (hf fr ?_)⟩
  exact List.mem_reverse.1 (List.mem_of_getElem? h1)

/-! ## The case hypotheses -/

/-- **`fnResume` runs as its layer view**: at every reached configuration that resumes a defined
function's frame, the frame's `byval` arguments are marked copies (`CopiesOK`). -/
def ResumeCopiesCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ r fr st s, ReachL m f args o (.ret r (.fn fr :: st), s) →
      CopiesOK fr.site.args fr.callArgs (globOf s.mem)

/-- **`GlobOk` after the set-up** (`mainSetupG` from `St.init`). -/
def GlobStartCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ l c s, (mainSetupG m f args).run o St.init = .ret l (.ok c, s) → GlobOk s

/-- **One continuing machine step keeps `GlobOk`**, from a reached configuration with a
well-formed memory. -/
def GlobStepCase : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ x x' l, ReachL m f args o x → x.2.mem.Wf → GlobOk x.2 →
      machineT {} m o x = .ret l (.inl x') → GlobOk x'.2

/-- Call-site arguments none of which is `byval` satisfy `CopiesOK` for every memory. -/
theorem copiesOK_of_noByval {args : List Arg} (h : ∀ a ∈ args, a.attrs.byval = none)
    (xs : List Val) (g : Glob) : CopiesOK args xs g := by
  intro a x hx hb
  rw [h a (List.of_mem_zip hx).1] at hb
  cases hb

/-- **`ResumeCopiesCase` from `UBFreeOracleIndepAReachResume`'s `ResumeF4Stmt`**: an F4-shaped frame
(`UBFreeOracleIndepB.FrameF4`) has call-site arguments with the default attributes, so none is
`byval`. -/
theorem resumeCopiesCase_of (h : UBFreeOracleIndepAReachResume.ResumeF4Stmt) :
    ResumeCopiesCase := by
  intro m f args o hC r fr st s hx
  have hA := (h m f args o hC r fr st s hx).1.2.2.2.2.1
  exact copiesOK_of_noByval (fun a ha => by rw [hA a ha]) _ _

/-! ## `Mem.Wf` along `ReachL` -/

section
variable [Who]

/-- `mainArgsL`'s set-up keeps `Mem.Wf`. -/
theorem kt_mainArgsL_wf {file : String} {fn : Func} {args : M (List Val)}
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun s : St => s.mem.Wf) args (fun _ s => s.mem.Wf) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    exact (Equiv.Sim.NoFrag4MemExamples.kt_argvSetupL_wf file).bind fun _ =>
      KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

end

/-- What `startL` gives: `mainArgsL`'s set-up of `main`'s arguments. -/
theorem startL_args {m : Module} {file : String} {f : FnId} {args : M (List Val)}
    (hs : Equiv.Whole.startL m file = some (f, args)) :
    ∃ fn, Equiv.Whole.mainArgsL file fn = .ok args := by
  unfold Equiv.Whole.startL at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hs
  revert h
  split
  · rename_i a ha
    intro h
    cases h
    exact ⟨fn, ha⟩
  · intro h; cases h

/-- **The set-up ends in a well-formed memory.** -/
theorem wf_start {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} (hC : InSetting m f args o)
    {l : List Event} {c : CallTarget} {s : St}
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok c, s)) : s.mem.Wf := by
  obtain ⟨p, file, -, hst, -⟩ := hC
  obtain ⟨fn, ha⟩ := startL_args hst
  have hk : KT Equiv.Ops.CSInv (mainSetupG m f args) (fun _ s => s.mem.Wf) := by
    unfold mainSetupG
    refine KT.bind (R := fun _ => Equiv.Ops.CSInv)
      (Equiv.Ops.kt_initModule_copyStack (w := Who.main) m) fun _ => ?_
    exact ((@kt_mainArgsL_wf Who.main _ _ _ ha).conseq (fun (s : St) h => h.1)
      fun _ _ h => h).bind fun _ => KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) ⟨Mem.Wf.empty, Equiv.Ops.CopyStack.empty⟩
  rw [h] at this
  exact this

/-- **`Mem.Wf` at every reached configuration**, given `ResumeCopiesCase`. -/
theorem wf_of_reach (hRC : ResumeCopiesCase) :
    ∀ m f args o, InSetting m f args o → ∀ x, ReachL m f args o x → x.2.mem.Wf := by
  intro m f args o hC x hx
  letI : Who := Who.main
  induction hx with
  | start h => exact wf_start hC h
  | @step x x' l hx hm ih =>
    have h := machineT_inl hm
    obtain ⟨c, s⟩ := x
    obtain ⟨c', s'⟩ := x'
    simp only at h ih ⊢
    match c, hx, ih, h with
    | .call cc st, hx, ih, h =>
      obtain ⟨fr, h1, -⟩ := run_map_ok h
      change (init {} m cc : M CallFrame).run o s = _ at h1
      have := ((viewK_init (w := Who.main) {} m cc).wfK).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.fn fr) st, hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (fnStep {} m fr : M StepRes).run o s = _ at h1
      have := (wfK_fnStep (w := Who.main) {} m fr).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .exec (.env e) st, hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (envStep {} m e : M StepRes).run o s = _ at h1
      have := (wfK_envStep (w := Who.main) {} m e).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .ret r [], hx, ih, h =>
      simp [mstep, SemM.run_pure] at h
    | .ret r (.fn fr :: st), hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (fnResume m fr r : M (CallFrame ⊕ Ret)).run o s = _ at h1
      rw [fnResume_eq_layer (w := Who.main) m fr r o s (hRC m f args o hC r fr st s hx)] at h1
      have := (wfK_fnResumeL (w := Who.main) m fr r).run (o := o) (s := s) ih
      rw [h1] at this
      exact this
    | .ret r (.env e :: st), hx, ih, h =>
      obtain ⟨y, h1, -⟩ := run_map_ok h
      change (EnvFrame.resume e r : M (CallFrame ⊕ Ret)).run o s = _ at h1
      have := (wfK_envResume e r).run (o := o) (s := s) ih
      rw [h1] at this
      exact this

/-- **`Mem.Wf` at every reached configuration**, from `UBFreeOracleIndepAReachResume`'s `ResumeF4Stmt`. -/
theorem wf_of_reach_F4 (h : UBFreeOracleIndepAReachResume.ResumeF4Stmt) :
    ∀ m f args o, InSetting m f args o → ∀ x, ReachL m f args o x → x.2.mem.Wf :=
  wf_of_reach (resumeCopiesCase_of h)

/-! ## The assembly -/

/-- **`UBFreeOracleIndepAAux`, assembled**: `Mem.Wf` from `ResumeCopiesCase`, `GlobOk` from its two cases. -/
theorem auxReach_of_cases (hRC : ResumeCopiesCase) (hGS : GlobStartCase) (hGT : GlobStepCase) :
    auxReach_stmt := by
  intro m f args o hC x hx
  refine ⟨wf_of_reach hRC m f args o hC x hx, ?_⟩
  induction hx with
  | start h => exact hGS m f args o hC _ _ _ h
  | @step x x' l hx hm ih =>
    exact hGT m f args o hC x x' l hx (wf_of_reach hRC m f args o hC x hx) ih hm

/-! ## `UBFreeOracleIndepAEnvCase`'s `BuiltinExecKeeps` from `UBFreeOracleIndepAAux`

`UBFreeOracleIndepAEnvFacts`' `builtinExecKeeps_of` takes `ReachNullOk`: `Mem.Wf` and a null block 0 that is not
dead and not a stack block. Its only use of "not a stack block" is `vOwned_null`'s "no memory frame
owns block 0", which `GlobOk` states directly. So `auxReach_stmt` discharges `BuiltinExecKeeps`
with no fact about block 0's kind. -/

/-- **Null is owned at every depth** under `GlobOk`: block 0 is live and in no memory frame. -/
theorem vOwned_null_of_globOk {s : St} (h : GlobOk s) (d : Nat) :
    VOwned s.mem d (.ptr (.val Ptr.null)) := by
  obtain ⟨hl, hf⟩ := hG_of_globOk h d 0 (.inl rfl)
  refine ⟨.ptr _ hl, fun q hq i fr h1 h2 => ?_⟩
  cases hq
  exact hf i ⟨fr, h1, h2⟩

/-- **`BuiltinExecKeeps` from `UBFreeOracleIndepAAux`**: `UBFreeOracleIndepAEnvFacts`' `builtinExecKeeps_of` with
`vOwned_null_of_globOk` for the null result and `frameBlk_lt_of_wf` for the fresh block. -/
theorem builtinExecKeeps_of_aux (hA : auxReach_stmt) :
    UBFreeOracleIndepAEnvCase.BuiltinExecKeeps := by
  intro m f args o hC e st s hx _ dc fn as s1 l r s2 hd hb e1 h
  letI : Who := Who.main
  obtain ⟨p, file, hs, -, -⟩ := id hC
  obtain ⟨hp4, -, hc, -, -⟩ := hs
  have hdb : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr hc.1 (Equiv.Corr.lower_F4 p hp4)
  obtain ⟨fn', hb', hf⟩ := hdb _ _ hd
  rw [hb] at hb'; cases hb'
  open UBFreeOracleIndepAEnv UBFreeOracleIndepAEnvFacts UBFreeOracleIndepAEnvCase in
  rcases hf with rfl | rfl | rfl | rfl
  · obtain ⟨fam, size, align, sc, c, q, mm1, hm, hs, rfl⟩ := malloc_run e dc as h
    rw [e1] at hm
    obtain ⟨hW, hG⟩ := hA m f args o hC _ hx
    have hq := vOwned_malloc hm (frameBlk_lt_of_wf hW) (vOwned_null_of_globOk hG 0)
    rcases hs with hs | ⟨-, hw⟩
    · rw [hs]
      exact ⟨.of_keeps (memKeeps_malloc hm), fun v hv => by cases hv; exact hq _⟩
    · refine ⟨(MemKeepsE.of_keeps (memKeeps_malloc hm)).trans hw.keepsE, fun v hv => ?_⟩
      cases hv
      exact vOwned_transfer (hq _) (transfer_keepsE hw.keepsE _)
  · obtain ⟨hk, rfl⟩ := free_run e dc as h
    exact ⟨.of_keeps (e1 ▸ hk), fun v hv => by cases hv; exact vOwned_unit _ _⟩
  · have hF := nf_stdio e dc .puts as (.inl rfl) o s1 l r s2 h
    refine ⟨e1 ▸ hF.keepsE, fun v hv => ?_⟩
    exact stdio_rets e dc .puts as (.inl rfl) o s1 l r s2 h v hv _ _
  · have hF := nf_stdio e dc .putchar as (.inr rfl) o s1 l r s2 h
    refine ⟨e1 ▸ hF.keepsE, fun v hv => ?_⟩
    exact stdio_rets e dc .putchar as (.inr rfl) o s1 l r s2 h v hv _ _

end Equiv.Whole.UBFreeOracleIndepAAux

import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBGuard
import Equiv.Whole.UBFreeOracleIndepBAddrs

/-!
# Oracle independence (B): the frame-level relation and the machine lift

The LLVM frame semantics `sem cfg m` of an F4 module without dynamic allocation
is related to itself under `InvB A` (`FrameRSI`; `MemJ A`, `AddrsA A` and no exit handler), with
every frame (`CFAvoid m A`, which exempts `@main`'s argv level), call target (`CTAvoidM m A`) and
result avoiding the argv blocks `A`;
`RSI.runM` lifts it through the machine, and `runM_call_nil` gives the big step of a call
(`Module.call`). The module premises are `ModOkL m`: `InF4L`, `NoDynAllocL`, `NoWrapGepL`,
`DeclAttrsNilL`, `Equiv.Corr.DeclsBuiltin` and `VolFalseL`.

The three frame operations are:
* `init` is `InitStmt`;
* `fstep` of a function frame is `FnStepStmt` (the `fnStep` dispatch), of an environment frame
  `EnvStepStmt` (`envStep`); both are stated here and taken as hypotheses.
  `FnStepStmt` is at `SelfAA` and lifted by `SelfB.ofAA_fixes` (`keeps_fnStep`);
  `EnvStepStmt` is at `SelfB`;
* `resume` of a function frame is `ResumeStmt`, of an environment frame
  `EnvResumeStmt` (`EnvFrame.resume`), stated here and taken as a hypothesis. `init`
  and `fnResume` are lifted by `SelfB.ofA`, `EnvFrame.resume` by `SelfB.ofAA` with
  `envResume_noHandlers`.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-- What a frame step returns, avoiding `A` (`LeaveStmt`'s postcondition). -/
def StepResAvoid (m : Module) (A : List BlockId) : StepRes → Prop
  | .inl f => CFAvoid m A f
  | .inr (.inl r) => RetAvoid A r
  | .inr (.inr (t, f)) => CTAvoidM m A t ∧ CFAvoid m A f

/-- Equal, and avoiding `A`. -/
def EqA {α : Type} (P : α → Prop) (a b : α) : Prop := a = b ∧ P a

/-- A frame step's relation (`SelfA`, `SelfAA` or `SelfB`, at any invariant `I`) gives the
machine's relation on `StepRes`. -/
theorem stepRes_rel {m : Module} {A : List BlockId} {I : St → Prop} {x : M StepRes}
    (h : RSI I (fun a b => a = b ∧ StepResAvoid m A a) x x) :
    RSI I
      (SumRel (EqA (CFAvoid m A)) (SumRel (EqA (RetAvoid A))
        fun p q => EqA (CTAvoidM m A) p.1 q.1 ∧ EqA (CFAvoid m A) p.2 q.2)) x x := by
  refine RSI.mono h fun a b hab => ?_
  obtain ⟨rfl, hP⟩ := hab
  rcases a with f | r | ⟨t, f⟩
  · exact ⟨rfl, hP⟩
  · exact ⟨rfl, hP⟩
  · exact ⟨⟨rfl, hP.1⟩, rfl, hP.2⟩

/-- A resume's relation (at any invariant `I`) gives the machine's relation on `CallFrame ⊕ Ret`. -/
theorem resume_rel {m : Module} {A : List BlockId} {I : St → Prop} {x : M (CallFrame ⊕ Ret)}
    (h : RSI I (fun a b => a = b ∧ (fun x : CallFrame ⊕ Ret => match x with
      | .inl f => CFAvoid m A f | .inr r => RetAvoid A r) a) x x) :
    RSI I (SumRel (EqA (CFAvoid m A)) (EqA (RetAvoid A))) x x := by
  refine RSI.mono h fun a b hab => ?_
  obtain ⟨rfl, hP⟩ := hab
  rcases a with f | r
  · exact ⟨rfl, hP⟩
  · exact ⟨rfl, hP⟩

section
variable [Who]

/-- **`fnStep`** (the dispatch of a function frame's step) from a frame that avoids `A`, at
`SelfAA` (it evaluates operands, so it needs `AddrsA`). It passes
`NoWrapGepL` to `InstStmt` and `DeclAttrsNilL` and `VolFalseL` (no volatile memory
intrinsic) to `BeginCallStmt`; `DeclAttrsNilL` also gives the suspended frame's `FrameF4`
(`calleeRet`, `calleeLate` of a declared callee). -/
def FnStepStmt : Prop :=
  ∀ (cfg : SemCfg), cfg.bulkLimit = none →
    ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    NoWrapGepL m → DeclAttrsNilL m → VolFalseL m →
    ∀ fr : FnFrame, CFAvoid m A (.fn fr) → SelfAA A (StepResAvoid m A) (fnStep cfg m fr : M StepRes)

/-- **`envStep`** (an environment frame's step: the F4 declarations) from a frame that avoids `A`,
at `SelfB` (`DeclsBuiltin` bounds the declarations to malloc/free/puts/putchar,
which register no exit handler, and `exitStep` needs `handlers = []` from the invariant;
`DeclAttrsNilL` because `Libc.prelude`'s `builtinChecks` and `builtinResult` read the
declaration's parameter attributes). -/
def EnvStepStmt : Prop :=
  ∀ (cfg : SemCfg) (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    Equiv.Corr.DeclsBuiltin m → DeclAttrsNilL m →
    ∀ e : EnvFrame, CFAvoid m A (.env e) → SelfB A (StepResAvoid m A) (envStep cfg m e : M StepRes)

/-- **`EnvFrame.resume`** with a result that avoids `A`. It keeps the address table
(`fixes_envResume`) and `handlers = []` (`envResume_noHandlers`), so it is stated at `SelfA` and
lifted to `SelfB` here (`envResume_selfB`). -/
def EnvResumeStmt : Prop :=
  ∀ (m : Module) (A : List BlockId), Equiv.Corr.InF4L m → NoDynAllocL m →
    ∀ (e : EnvFrame) (r : Ret), CFAvoid m A (.env e) → RetAvoid A r →
      SelfA A (fun x : CallFrame ⊕ Ret => match x with
          | .inl f => CFAvoid m A f | .inr r => RetAvoid A r)
        (EnvFrame.resume e r : M (CallFrame ⊕ Ret))

/-- The F4 module premises of the frame level: `InF4L`, `NoDynAllocL`, `NoWrapGepL`,
`DeclAttrsNilL` and `DeclsBuiltin`; and `VolFalseL`. -/
def ModOkL (m : Module) : Prop :=
  Equiv.Corr.InF4L m ∧ NoDynAllocL m ∧ NoWrapGepL m ∧ DeclAttrsNilL m ∧
    Equiv.Corr.DeclsBuiltin m ∧ VolFalseL m

/-- **Share G, frame level**: `sem cfg m` is related to itself under `InvB A` (`MemJ A`, `AddrsA A`,
no exit handler), call targets, frames and results equal and avoiding `A`. -/
def FrameRSIStmt : Prop :=
  ∀ (cfg : SemCfg), cfg.bulkLimit = none → ∀ (m : Module) (A : List BlockId), ModOkL m →
    FrameRSI (InvB A) (sem cfg m : FrameSem M CallTarget CallFrame Ret)
      (sem cfg m) (EqA (CTAvoidM m A)) (EqA (CFAvoid m A)) (EqA (RetAvoid A))

/-- **Share G, machine level**: the machine run and the big step of a call. -/
def RunMStmt : Prop :=
  ∀ (cfg : SemCfg), cfg.bulkLimit = none → ∀ (m : Module) (A : List BlockId), ModOkL m →
    (∀ a b, MRel (EqA (CTAvoidM m A)) (EqA (CFAvoid m A)) (EqA (RetAvoid A)) a b →
      RSI (InvB A) (EqA (RetAvoid A))
        (FVM.runM (sem cfg m : FrameSem M CallTarget CallFrame Ret) a) (FVM.runM (sem cfg m) b)) ∧
    ∀ c : CallTarget, CTAvoidM m A c → SelfB A (RetAvoid A) (Module.call cfg m c : M Ret)

/-- `EnvFrame.resume` keeps the address table. -/
private theorem G.fixes_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.addrs (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  open Equiv.Ops.AddrsKeep in
  cases r <;> unfold EnvFrame.resume <;> simp only [wholeMem_mem] <;> keeps

theorem frameRSI_sem (hI : InitStmt) (hF : FnStepStmt) (hE : EnvStepStmt) (hR : ResumeStmt)
    (hER : EnvResumeStmt) : FrameRSIStmt := by
  intro cfg hbl m A ⟨hm, hd, hg, hda, hdb, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro c _ ⟨rfl, hc⟩
    exact SelfB.ofA (hI cfg m A hm hd c hc) (fixes_init cfg m c) (keeps_init cfg m c)
  · rintro fr _ ⟨rfl, hf⟩
    cases fr with
    | fn fr => exact stepRes_rel (SelfB.ofAA_fixes (hF cfg hbl m A hm hd hg hda hv fr hf)
        (keeps_fnStep cfg m fr))
    | env e => exact stepRes_rel (hE cfg m A hm hd hdb hda e hf)
  · rintro fr _ r _ ⟨rfl, hf⟩ ⟨rfl, hr⟩
    cases fr with
    | fn fr => exact resume_rel (SelfB.ofA (hR m A hm hd fr r hf hr) (fixes_fnResume m fr r)
        (keeps_fnResume m fr r))
    | env e => exact resume_rel (SelfB.ofAA ((hER m A hm hd e r hf hr).toAA
        (G.fixes_envResume e r)) (envResume_noHandlers e r))

theorem runM_sem (hG : FrameRSIStmt) : RunMStmt := by
  intro cfg hbl m A hm
  have h := RSI.runM (hG cfg hbl m A hm)
  refine ⟨h, fun c hc => ?_⟩
  have h1 := h (.call c []) (.call c []) ⟨⟨rfl, hc⟩, .nil⟩
  rw [FVM.runM_call_nil] at h1
  exact h1

/-- **Share G, assembled** from the shares' statements. -/
theorem runM_sem_of (hI : InitStmt) (hF : FnStepStmt) (hE : EnvStepStmt) (hR : ResumeStmt)
    (hER : EnvResumeStmt) : RunMStmt :=
  runM_sem (frameRSI_sem hI hF hE hR hER)

end

end Equiv.Whole.UBFreeOracleIndepB

import FVM.Core.Trace.Exec
import FVM.Core.Effects.Adequacy

/-!
# The executable run of a frame semantics (docs: effects layer, "FVM.Core.Effects.Exec")

`Exec.runCall F st setup o s₀ π tap fuel o₀` runs the setup computation `setup` (which computes the
first call: the program's initialisation, the construction of its arguments) from the state `s₀`,
then the explicit-stack machine of the frame semantics `F` from that call above the stack `st`, in
the fuelled loop `Exec.loop` (`FVM.Core.Trace.Exec`), all at the fixed oracles `o` (docs: effects
layer, "The executable run"). A machine step at fixed oracles is the step on pairs
`SemM.cstep (mstep F) o` over configurations `MState C Fr R × σ`; the observer `tap` sees the
summary `π` of each configuration, taken before its step, so that a summary that keeps no part of
the configuration lets the step update it in place. An outcome of the setup ends the run, and a
setup that diverges is reported as `Halt.stuck`.

**Adequacy.** A finished run is the reference run at the same oracles: the setup followed by the
machine `runM F` from the call it returns (`runCall_done`, from `Exec.loop_done` and
`SemM.run_iter`). So whatever an interpreter built on it reports for a run that ended within its
fuel is what the semantics says, at those oracles.
-/

namespace FVM

namespace Exec

variable {ε σ E C Fr R O P : Type}

/-- **The executable run of a frame semantics**: `setup` from `s₀`, then at most `fuel` machine
steps from the call it returns, above the stack `st`, at fixed oracles `o`, the observer `tap`
folding the summary `π` of each configuration, taken before its step. An outcome of the setup ends
the run. -/
def runCall (F : FrameSem (SemM ε σ E) C Fr R) (st : List Fr) (setup : SemM ε σ E C) (o : Orc)
    (s₀ : σ) (π : MState C Fr R × σ → P) (tap : O → P → List E → O) (fuel : Nat) (o₀ : O) :
    Halt E (MState C Fr R × σ) (Except ε R × σ) × O :=
  match setup.run o s₀ with
  | .ret l (.ok c, s) => loop (SemM.cstep (mstep F) o) π tap fuel l.toArray o₀ (.call c st, s)
  | .ret l (.error e, s) => (.done l.toArray (.error e, s), o₀)
  | .div _ => (.stuck #[], o₀)

/-- **A finished executable run is the reference run** at the same oracles: the setup followed by
the machine from the call it returns. -/
theorem runCall_done (F : FrameSem (SemM ε σ E) C Fr R) (st : List Fr) (setup : SemM ε σ E C)
    (o : Orc) (s₀ : σ) (π : MState C Fr R × σ → P) (tap : O → P → List E → O) (fuel : Nat)
    (o₀ o' : O) (out : Array E) (y : Except ε R × σ)
    (h : runCall F st setup o s₀ π tap fuel o₀ = (.done out y, o')) :
    SemM.run (setup >>= fun c => runM F (.call c st)) o s₀ = .ret out.toList y := by
  rw [SemM.run_bind]
  simp only [runCall] at h
  cases hs : setup.run o s₀ with
  | div s => rw [hs] at h; simp at h
  | ret l p =>
    obtain ⟨r, s⟩ := p
    rw [hs] at h
    cases r with
    | ok c =>
      obtain ⟨t, ht, hi⟩ := loop_done _ _ _ _ _ _ _ _ _ _ h
      simp only [T.ret_bind, runM, SemM.run_iter]
      rw [hi, ht]; simp
    | error e =>
      simp only [Prod.mk.injEq, Halt.done.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      simp

end Exec

end FVM

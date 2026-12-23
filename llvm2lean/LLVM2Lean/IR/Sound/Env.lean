import LLVM2Lean.IR.Sound.Resume

/-!
# Environment frames (docs: calls, "External calls are environment frames")

`EnvFrame.resume` keeps the frame invariant (`FrameSteps.envResume`). The step of an environment
frame (`envStep`: built-in library functions, the C++ runtime, exit processing and the frame step
of an unknown external function) is `EnvStepOk`.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {m : Module} {n : Nat}

section
variable [Who]

/-- **The environment's step** (`envStep`) keeps the frame invariant. -/
def EnvStepOk (cfg : SemCfg) (m : Module) : Prop :=
  ∀ g c e, ST (FrameOk m g c (.env e)) (envStep cfg m e) (StepOk m g c)

end

section
variable {w : Who}

theorem St.Ok.setAtexit {s : St} (h : St.Ok m s) {x : ExitState}
    (hx : ∀ hd ∈ x.handlers, (∃ p, hd.1 = .ptr p) ∧ hd.2.hasTy .ptr = true) :
    St.Ok m (s.setAtexit x) :=
  { globals := h.globals, funcs := h.funcs, decls := h.decls, blocks := h.blocks,
    active := h.active, handlers := hx }

theorem escapeVal_frames (v : Val) : ∀ (mm : Mem), (mm.escapeVal v).frames = mm.frames := by
  intro mm
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons]; rw [ih]; rfl

/-- **`EnvFrame.resume` keeps the frame invariant** (`FrameSteps.envResume`). -/
theorem ST.envResume (g : Nat) (c : CallTarget) (e : EnvFrame) (c' : CallTarget) (r : Ret)
    (hs : Susp m c (.env e) c') :
    ST (Post m g c' r) (EnvFrame.resume e r) (ResumeOk m g c) := by
  obtain ⟨hc, hns, hargs⟩ := hs
  refine (?_ : ST (fun s => c'.RetOk m r ∧ Inv m g s) _ _).pre fun s h => ⟨h.2, h.1⟩
  refine ST.pure_pre fun hr => ?_
  cases r with
  | ret v =>
    simp only [EnvFrame.resume]
    split
    · rename_i hx; rcases hns with h | ⟨_, h⟩ <;> rw [hx] at h <;> cases h
    · exact ST.pure _ fun _ h => ⟨⟨hc, hns, hargs⟩, h⟩
    · refine ST.get.bind fun s₁ => ?_
      refine ST.bind (R := fun _ s => Inv m g s) ?_ fun _ => ?_
      · split
        · exact ST.unsupported _
        · exact ST.pure _ fun _ h => h.2
      refine (ST.modify (Q := fun _ s => Inv m g s) fun s hs =>
        ⟨⟨hs.1.globals, hs.1.funcs, hs.1.decls, hs.1.blocks, hs.1.active, hs.1.handlers⟩,
          hs.2⟩).bind fun _ => ?_
      refine (ST.modify (Q := fun _ s => Inv m g s) fun s hs => hs.noteHeld _ _).bind fun _ => ?_
      refine (ST.memWrite_ok (fun mm => by simp [escapeVal_frames])).bind fun _ => ?_
      exact ST.pure _ fun _ h => ⟨⟨hc, hns, hargs⟩, h⟩
  | unwind _ =>
    simp only [EnvFrame.resume]
    split
    · exact (ST.emit _).bind fun _ => ST.throw (e := .trap) trivial
    · exact ST.unsupported _

end

end LLVM2Lean.IR.Sound

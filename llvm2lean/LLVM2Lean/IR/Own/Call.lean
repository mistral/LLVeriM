import LLVM2Lean.IR.Own.Frame
import LLVM2Lean.IR.Spec.Call
import LLVM2Lean.IR.CallKept.WfCall

/-!
# A whole-state call contract as a local triple

The call-level contracts of the whole-state logic state what the caller keeps by `St.Kept s₀ s`
(`IR/Spec/Call.lean`): the blocks, their contents, the frames, the activations. Over owned memory
the frame rule says it: the memory's view (every cell and record) is a function of the blocks and
the contents, so a run ending with both as they were keeps every owned resource, provided the
invariant `Mem.Wf` holds at its end (`KeptRel`, `keepsOwn_keptRel`).

A whole call keeps `Mem.Wf` at its returns (`Module.call_wf`, `IR/CallKept/WfCall.lean`), so a
contract `⦃s = s₀ ∧ A s⦄ call ⦃P s₀; ET⦄` whose postcondition gives the caller's blocks and contents
is a local triple whose owned memory any caller frames (`ltripleL_call_of_keeps`), with no further
hypothesis. Its two forms:
* `St.Kept s₀ s` at the return, for every `s₀` (`ltripleL_call_of_kept`); its non-memory facts
  (activations, active functions) are not in the local triple, the call rule carries global facts
  (`Module.call_rule`);
* the call-site form a caller's proof assumes of a callee that keeps the state
  (`⦃A ⊓ ∀ s', St.KeptR s s' → Q v⦄ call ⦃Q; (EU, total)⦄` at every `Q`, `EU`), read at the
  caller's state `s₀` (`ltripleL_call_of_spec`): the result `v` and `St.KeptR s₀ s` at the return.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MemInst MProp

/-- **What a call leaves of the memory it started in**: the blocks and their contents, and the
invariant. -/
def KeptRel (m₀ m : Mem) : Prop := m.blocks = m₀.blocks ∧ m.contents = m₀.contents ∧ Mem.Wf m

section
variable {w : Who}

/-- **The blocks and the contents fix the view**: a memory with the same blocks and contents, in
the invariant, owns every resource the first one owns. -/
theorem keepsOwn_keptRel :
    KeepsOwn Mem BlockId (BlockId × Nat) (Option Byte) Live (fun _ => True) KeptRel := by
  rintro m m' X - - ⟨hb, hc, hw⟩ ⟨b, c, hj, hX⟩
  have hcell : (MemModel.cell? m' : BlockId × Nat → Option (Option Byte)) = MemModel.cell? m := by
    funext l; simp only [cell?_eq, cellOf, Mem.meta?, hb, hc]
  have hinfo : (MemModel.info? m' : BlockId → Option Live) = MemModel.info? m := by
    funext k; simp only [info?_eq, infoOf, Mem.meta?, hb]
  refine ⟨hw, b, c, ?_, hX⟩
  have hv : FVM.Memory.view m' = FVM.Memory.view m := by simp only [FVM.Memory.view, hcell, hinfo]
  show Res.Join c b (FVM.Memory.view m')
  rw [hv]; exact hj

/-- **A whole-state call contract that keeps the blocks and the contents, as a local triple**: from
a contract relative to the caller's state `s₀` (`P s₀` at the return, no outcome, termination)
whose postcondition gives `s₀`'s blocks and contents back, any owned memory `F` passes the call;
`Mem.Wf` at the return is `Module.call_wf`'s. -/
theorem ltripleL_call_of_keeps {cfg : SemCfg} {mdl : Module} {c : CallTarget} {A : St → Prop}
    {P : St → Ret → SemM.Assn St Event} (s₀ : St)
    (hc : ⦃fun _ s _ => s = s₀ ∧ A s⦄ (Module.call cfg mdl c : M Ret) ⦃P s₀; ET⦄)
    (hP : ∀ r o s h, P s₀ r o s h →
      s.mem.blocks = s₀.mem.blocks ∧ s.mem.contents = s₀.mem.contents)
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (Module.call cfg mdl c : M Ret) (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun v o s h r => P s₀ v o s h ∧ F r) (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_of_relWf (G := fun _ => True) keepsOwn_keptRel hc (fun m₀ => ?_) F).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1)
  by_cases hm : s₀.mem = m₀
  · subst hm
    refine ⟨fun o s hi ⟨⟨hs, hA⟩, _, hwf, _⟩ => ?_⟩
    have a₁ := hc.le_wp o s hi ⟨hs, hA⟩
    have a₂ := (Module.call_wf (w := w) cfg mdl c).le_wp o s hi hwf
    rw [wp_eq] at a₁ a₂ ⊢
    revert a₁ a₂
    cases (Module.call cfg mdl c : M Ret).run o s with
    | ret l p =>
      obtain ⟨res, s'⟩ := p
      cases res with
      | ok a => exact fun h hw => ⟨(hP _ _ _ _ h).1, (hP _ _ _ _ h).2, hw⟩
      | error e => exact fun h _ => h.elim
    | div t => exact fun _ _ => trivial
  · exact ⟨fun _ s _ ⟨⟨hs, _⟩, _, _, he⟩ => by subst hs; exact absurd he hm⟩

/-- **A whole-state call contract as a local triple.** From the contract relative to the caller's
state (`St.Kept s₀ s` at the return, no outcome, termination), any owned memory `F` passes the
call (`ltripleL_call_of_keeps`). -/
theorem ltripleL_call_of_kept {cfg : SemCfg} {mdl : Module} {c : CallTarget} {A : St → Prop}
    {Q : Ret → SemM.Assn St Event}
    (hc : ∀ s₀, ⦃fun _ s _ => s = s₀ ∧ A s⦄ (Module.call cfg mdl c : M Ret)
      ⦃fun r o s h => Q r o s h ∧ St.Kept s₀ s; ET⦄)
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (Module.call cfg mdl c : M Ret) (fun _ s _ r => A s ∧ F r)
      (fun v o s h r => Q v o s h ∧ F r) (fun _ _ _ _ => False) DivPost.total :=
  (LTriple.exists (A := St) (P := fun s₀ _ s _ r => (s = s₀ ∧ A s) ∧ F r) fun s₀ =>
    (ltripleL_call_of_keeps (P := fun s₀ r o s h => Q r o s h ∧ St.Kept s₀ s) s₀ (hc s₀)
      (fun _ _ _ _ h => ⟨h.2.blocks, h.2.contents⟩) F).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ h => h)).pre
    fun _ s _ _ ⟨hA, hF⟩ => ⟨s, ⟨rfl, hA⟩, hF⟩

/-- **A callee's call-site specification as a call contract over owned memory**: from the
whole-state specification of a callee that keeps the state, at every continuation `Q` and error
assertion (`St.KeptR` to every state after the call, the result `v`, under `A`), read at the
caller's state `s₀`, any owned memory `F` passes the call, which returns `v` and keeps the
state (`St.KeptR s₀`; `ltripleL_call_of_keeps`). -/
theorem ltripleL_call_of_spec {cfg : SemCfg} {mdl : Module} {c : CallTarget} {A : St → Prop}
    {v : Ret}
    (hF : ∀ (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓ fun o s _ => ∀ s' h', St.KeptR s s' → Q v o s' h'⦄
        (Module.call cfg mdl c : M Ret) ⦃Q; (EU, DivPost.total)⦄)
    (s₀ : St) (F : MProp BlockId (BlockId × Nat) (Option Byte) Live) :
    LTriple stL (Module.call cfg mdl c : M Ret) (fun _ s _ r => (s = s₀ ∧ A s) ∧ F r)
      (fun r _ s _ r' => (r = v ∧ St.KeptR s₀ s) ∧ F r') (fun _ _ _ _ => False)
      DivPost.total :=
  ltripleL_call_of_keeps (P := fun s₀ r _ s _ => r = v ∧ St.KeptR s₀ s) s₀
    ⟨fun o s h ⟨hs, hA⟩ => (hF (fun r _ s' _ => r = v ∧ St.KeptR s₀ s')
      (fun _ _ _ => False)).le_wp o s h (by
        rw [meet_apply_3]; subst hs; exact ⟨hA, fun _ _ hk => ⟨rfl, hk⟩⟩)⟩
    (fun _ _ _ _ h => ⟨h.2.blocks, h.2.contents⟩) F

end

end LLVM2Lean.IR.Own

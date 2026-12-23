import LLVM2Lean.IR.Sound.Step

/-!
# Resuming a defined function's frame (docs: calls, "Entering a function and resuming its caller")

`fnResume` keeps the frame invariant (`FrameSteps.fnResume`): a returned value has the call's type
(the callee's, by `Callee.resolve`), so binding it in the call's slot or passing it along the
`invoke`'s normal edge types the environment; an unwinding payload enters the `invoke`'s landing
pad, or the frame ends unwinding, one memory frame less.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat}

theorem ST.padFor (hm : m.wf = .ok ()) (hE : EhOk m) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    {e : Val} (he : e.hasTy Ty.lpad = true) {k : RetK}
    (hk : ∀ normal unwind, k = .invoke normal unwind →
      ∃ cl, b.term = .invoke cl normal unwind) :
    ST (Inv m n) (IR.padFor m fn k e) (fun r s => (∀ j e', r = some (j, e') →
      ∃ normal cl, k = .invoke normal j ∧ b.term = .invoke cl normal j ∧ e'.hasTy Ty.lpad = true) ∧
      Inv m n s) := by
  unfold IR.padFor
  cases k with
  | inst => exact ST.pure _ fun _ h => ⟨(fun _ _ h => nomatch h), h⟩
  | invoke normal unwind =>
    obtain ⟨cl, hterm⟩ := hk normal unwind rfl
    have hedge : (⟨fn.endCtx l, [Ty.lpad], Bool.true, unwind⟩ : Edge) ∈ b.term.edges (fn.endCtx l) := by
      rw [hterm]; simp [Term.edges]
    obtain ⟨t, lp, ht, hlp⟩ := unwind_landing hm hf hb hedge rfl
    simp only
    rw [Func.block?_eq ht, pure_bind]
    simp only [hlp]
    refine (hE.2 lp e n he).bind fun r => ?_
    refine ST.pure _ fun s ⟨hr, h⟩ => ⟨fun j e' hj => ?_, h⟩
    cases r with
    | none => cases hj
    | some e'' =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨normal, cl, rfl, hterm, hr _ rfl⟩

/-- **`fnResume` keeps the frame invariant** (`FrameSteps.fnResume`). -/
theorem ST.fnResume (hm : m.wf = .ok ()) (hC : ConstOk m) (hE : EhOk m) (g : Nat) (c : CallTarget) (fr : FnFrame) (c' : CallTarget) (r : Ret)
    (hs : Susp m c (.fn fr) c') :
    ST (Post m (g + 1) c' r) (IR.fnResume m fr r) (ResumeOk m g c) := by
  obtain ⟨hc, fn, hf, fty, hcode, b, hb, hsite, hcr, hρ, hk⟩ := hs
  have hcr' : fr.calleeRet.derefOnPtr fr.site.fty.ret = true := by rw [hsite]; exact hcr
  have hbIn : b ∈ fn.blocks := Array.mem_of_getElem? hb
  have hdb := (derefOnPtrs_func hm hf).2 b hbIn
  have hgb := gepSigned_block hm hf hb
  -- the call site's return attributes fit its type
  have hsiteRet : fr.site.retAttrs.derefOnPtr fr.site.fty.ret = true := by
    rcases hk with ⟨hi, -⟩ | ⟨-, normal, unwind, hterm, -⟩
    · have := List.all_eq_true.mp hdb.1 _ (List.mem_of_getElem? hi)
      simp only [Inst.derefOnPtrs, LLVM2Lean.IR.Call.derefOnPtrs, Bool.and_eq_true] at this
      exact this.2
    · have := hdb.2; rw [hterm] at this
      simp only [Term.derefOnPtrs, LLVM2Lean.IR.Call.derefOnPtrs, Bool.and_eq_true] at this
      exact this.2
  -- the scope at an `invoke` is the block's end scope
  have hend : ∀ normal unwind, fr.k = .invoke normal unwind →
      fr.pc = b.insts.length ∧ b.term = .invoke fr.site normal unwind ∧
        Env.Typed (fn.endCtx fr.blk) fr.env := fun normal unwind hkk => by
    rcases hk with ⟨-, hk'⟩ | ⟨hpc, normal', unwind', hterm, hk'⟩
    · rw [hk'] at hkk; cases hkk
    · rw [hk'] at hkk; cases hkk
      exact ⟨hpc, hterm, by rw [Func.endCtx_eq_ctx hb, ← hpc]; exact hρ⟩
  refine (?_ : ST (fun s => c'.RetOk m r ∧ Inv m (g + 1) s) _ _).pre fun s h => ⟨h.2, h.1⟩
  refine ST.pure_pre fun hr => ?_
  cases r with
  | ret v =>
    have hv : v.hasTy fr.site.fty.ret = true := by rw [hsite]; exact hr fty hcode
    unfold IR.fnResume
    refine (ST.releaseCopies _).bind fun _ => ?_
    rw [Module.func?_eq hf, pure_bind]
    dsimp only
    split
    refine (ST.hideFrame fn _ _).bind fun _ => ?_
    all_goals
      refine (ST.callResult hv hcr' hsiteRet).bind fun v' => ?_
      refine ST.pure_pre fun hv' => ?_
      split
      · rename_i hkk
        rcases hk with ⟨hi, -⟩ | ⟨-, normal, unwind, -, hk'⟩
        · exact ST.pure _ fun s h => ⟨hc, ⟨fn, hf, placed_step hb hρ hi hv' rfl rfl rfl⟩, h⟩
        · rw [hk'] at hkk; cases hkk
      · rename_i normal unwind hkk
        obtain ⟨hpc, hterm, hρ'⟩ := hend normal unwind hkk
        have he : (⟨(fn.endCtx fr.blk).push fr.site.fty.ret, [], Bool.false, normal⟩ : Edge) ∈
            b.term.edges (fn.endCtx fr.blk) := by rw [hterm]; simp [Term.edges]
        refine (ST.takeJump hm hC hf hb he hρ' (by simpa using hρ'.push hv') rfl
          (Term.gepSigned_jump hgb.2 he)).bind fun cf => ?_
        exact ST.pure _ fun s ⟨fr', hcf, hfn, hpl, h⟩ => by
          subst hcf; exact ⟨hfn ▸ hc, ⟨fn, hfn ▸ hf, hpl⟩, h⟩
  | unwind e =>
    have he : e.hasTy Ty.lpad = true := hr
    unfold IR.fnResume
    refine (ST.releaseCopies _).bind fun _ => ?_
    rw [Module.func?_eq hf, pure_bind]
    dsimp only
    split
    refine (ST.hideFrame fn _ _).bind fun _ => ?_
    all_goals
      split
      · exact ST.ub_bind _
      · refine (ST.unwindArgs _ _).bind fun _ => ?_
        refine (ST.padFor hm hE hf hb he fun normal unwind hkk =>
          ⟨fr.site, (hend normal unwind hkk).2.1⟩).bind fun pr => ?_
        refine ST.intro fun s₀ ⟨hpr, hs₀⟩ => ?_
        refine ((ST.unwindCopies _ _).pre fun s h => h ▸ hs₀).bind fun _ => ?_
        refine ST.intro fun s₁ hs₁ => ?_
        split
        · rename_i j e' hpr'
          obtain ⟨normal, cl, hkk, hterm, he'⟩ := hpr'.1 j e' rfl
          have hρ' := (hend normal j hkk).2.2
          have hedge : (⟨fn.endCtx fr.blk, [Ty.lpad], Bool.true, j⟩ : Edge) ∈
              b.term.edges (fn.endCtx fr.blk) := by rw [hterm]; simp [Term.edges]
          refine ((ST.takeJump hm hC hf hb hedge hρ' (by simpa using hρ')
            (by simp [Val.haveTys, he']) (Term.gepSigned_jump hgb.2 hedge)).pre
            fun s h => h ▸ hs₁).bind fun cf => ?_
          exact ST.pure _ fun s ⟨fr', hcf, hfn, hpl, h⟩ => by
            subst hcf; exact ⟨hfn ▸ hc, ⟨fn, hfn ▸ hf, hpl⟩, h⟩
        · refine ((ST.vaExit fn).pre fun s h => h ▸ hs₁).bind fun _ => ?_
          split
          · exact ST.ub_bind _
          · refine (ST.exitParams _ _ _ _ _).bind fun _ => ?_
            exact ST.popFrame.bind fun _ => ST.pure _ fun s h => ⟨h, he⟩

end LLVM2Lean.IR.Sound

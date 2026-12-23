import LLVM2Lean.IR.Sound.Init

/-!
# Jumps and function exit

(docs: semantics, "A jump enters its basic block at the start"; reading a module, "Phis as block
parameters"; calls, "How a frame ends: return or unwind")

`takeJump` along an edge of a checked terminator enters a placed frame at the target; `leave`
pops exactly one memory frame and keeps the state invariant.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat} {f : FnId} {fn : Func} {l : Label} {b : Block}

/-- A jump environment cut within the source scope ignores what was appended after it. -/
theorem Env.jump_append_of_le {ρ σ : Env} {k : Nat} (vs : List Val) (h : k ≤ ρ.size) :
    Env.jump (ρ ++ σ) k vs = Env.jump ρ k vs := by
  apply Array.ext_getElem?
  intro i
  rw [Env.getElem?_jump, Env.getElem?_jump, Array.size_append]
  have e1 : min k (ρ.size + σ.size) = k := by omega
  have e2 : min k ρ.size = k := by omega
  rw [e1, e2]
  split
  · rw [Array.getElem?_append_left (by omega)]
  · rfl

/-- **A jump along an edge of a checked terminator** enters a placed frame of the same function:
the target exists, and the environment it builds (the inherited prefix of `ρ`, then `pushed`, then
the arguments read in `ρ ++ visible`) has the target's context. -/
theorem ST.takeJump (hm : m.wf = .ok ()) (hC : ConstOk m) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {e : Edge} (he : e ∈ b.term.edges (fn.endCtx l)) {fr : FnFrame}
    {ρ : Env} (hρ : Env.Typed (fn.endCtx l) ρ) {visible pushed : List Val}
    (hvis : Env.Typed e.ctx (ρ ++ visible.toArray)) (hpush : Val.haveTys pushed e.extra = true)
    (hg : ∀ o ∈ e.jump.args, o.gepSigned = true) :
    ST (Inv m n) (IR.takeJump fn fr ρ visible pushed e.jump)
      (fun cf s => ∃ fr', cf = .fn fr' ∧ fr'.fn = fr.fn ∧ fr'.Placed fn ∧ Inv m n s) := by
  obtain ⟨t, ht, -, hlen, hargs, hjump⟩ := jump_typed hm hf hb he
  obtain ⟨t', ht', hinh⟩ := jump_inherit_le hm hf hb he
  rw [ht] at ht'; cases ht'
  unfold IR.takeJump
  rw [Func.block?_eq ht, pure_bind]
  refine (ST.opdEvalList hC hvis hlen hargs hg).bind fun args => ?_
  refine ST.pure _ fun s ⟨hargs', hs⟩ => ⟨_, rfl, rfl, ⟨t, ht, Nat.zero_le _, ?_⟩, hs⟩
  have := hjump _ pushed args hvis hpush hargs'
  rwa [Env.jump_append_of_le _ (by rw [hρ.size]; exact hinh)] at this

/-- `popFrame` leaves one frame less and keeps `St.Ok` (the active stack loses its head). -/
theorem ST.popFrame : ST (Inv m (n + 1)) IR.popFrame (fun _ s => Inv m n s) := by
  rw [popFrame_mem]
  refine (ST.memWrite_inv (k := n) (fun s hs => Mem.popFrame_noIll ?_) fun s mm hs h => ?_).bind
    fun _ => ST.modify fun s hs => ?_
  · intro h0; have := hs.frames; rw [h0] at this; cases this
  · have := Mem.popFrame_frames h; rw [hs.frames] at this; omega
  · refine ⟨{ globals := hs.ok.globals, funcs := hs.ok.funcs, decls := hs.ok.decls,
               blocks := hs.ok.blocks, active := fun g hg => ?_, handlers := hs.ok.handlers },
      hs.frames⟩
    exact hs.ok.active g (List.mem_of_mem_tail (by simpa using hg))

/-- The `dead_on_*` parameters of a function at its exit (`poisonParam` in a loop). -/
theorem ST.forIn_unit {γ : Type} (xs : List γ) {f : γ → PUnit → M (ForInStep PUnit)}
    (hf : ∀ x ∈ xs, ST (Inv m n) (f x PUnit.unit) (fun _ s => Inv m n s)) :
    ST (Inv m n) (forIn xs PUnit.unit f) (fun _ s => Inv m n s) :=
  ST.forIn_list (fun _ s => Inv m n s) fun x hx b => by cases b; exact hf x hx

/-- A variadic definition's exit check (`vaExit`): reads the state, may be UB. -/
theorem ST.vaExit (fn : Func) : ST (Inv m n) (IR.vaExit fn : M Unit) (fun _ s => Inv m n s) := by
  unfold IR.vaExit
  repeat' (first
    | exact ST.ub _
    | exact ST.pure _ fun _ h => h
    | refine ST.get.bind fun _ => ST.intro fun _ ⟨h₁, h₂⟩ => ?_
    | (subst_vars; exact ST.pure _ fun _ h => h ▸ h₂)
    | split)

/-- `leave` ends the frame with `r`, one memory frame less. -/
theorem ST.leave (fn : Func) (ρ : Env) (r : Ret) :
    ST (Inv m (n + 1)) (IR.leave fn ρ r) (fun res s => res = .inr (.inl r) ∧ Inv m n s) := by
  unfold IR.leave
  dsimp only
  refine (ST.vaExit fn).bind fun _ => ?_
  split
  · split
    · exact ST.ub_bind _
    · exact (ST.exitParams _ _ _ _ _).bind fun _ => ST.popFrame.bind fun _ =>
        ST.pure _ fun _ h => ⟨rfl, h⟩
  · split
    · exact ST.ub_bind _
    · refine (ST.exitParams _ _ _ _ _).bind fun _ => (ST.retCapturedM _ _).bind fun _ =>
        ST.popFrame.bind fun _ => ?_
      refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
      split
      · refine ST.get.bind fun s₁ => ?_
        split
        · exact ST.unsupported _
        · exact ST.pure _ fun _ h => h.2
      · exact ST.pure _ fun _ h => h

end LLVM2Lean.IR.Sound

import LLVM2Lean.IR.CallKept.Attrs
import LLVM2Lean.IR.CallKept.Tail

/-!
# The resumption obligations: `envResume` and `fnResume`

After a callee that started at `g'` returns with `CallKept g'` (`Post g'`), the suspended frame's
link from its own snapshot `g` to `g'` gives its frame assertion back:

* an environment frame (`EnvFrame.resume`): its link is `CallKept g g'`; resuming writes only
  `escaped` flags (the callback's result escapes, `escapeVal`) and state outside the memory;
* a defined function's frame (`fnResume`): its link is `SuspKept`; a `tail` call's reveal
  (`hideFrame fn ρ false`) makes the `byval` parameter blocks visible again, which gives `FnKept`;
  the rest keeps `CallKept`, and unwinding past the frame pops it (`callKept_popFrame`,
  `IR/CallKept/Mem.lean`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-- **The `envResume` obligation.** -/
theorem envResume_kept (g g' : Glob) (e : EnvFrame) (r : Ret) (hg : CallKept g g') :
    KT (Post g') (EnvFrame.resume e r) (ResumeA g) := by
  refine KT.conseq (P := fun s => CallKept g (globOf s.mem)) ?_ (fun _ hs => hg.trans hs)
    (fun _ _ h => h)
  unfold EnvFrame.resume; simp only [wholeMem_mem]
  cases r with
  | ret v =>
    dsimp only
    split
    · refine Keeps.kt_bind (Keeps.modify ?_) (post_ext g) fun _ => KT.pure _ fun _ h => h
      intro; rfl
    · exact KT.pure _ fun _ h => h
    · refine (KT.get (P := fun s => CallKept g (globOf s.mem))).bind fun s₁ => ?_
      refine KT.conseq (P := fun s => CallKept g (globOf s.mem)) ?_ (fun _ h => h.2)
        (fun _ _ h => h)
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        refine Keeps.kt_bind (Keeps.modify ?_) (post_ext g) fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.modify ?_) (post_ext g) fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.memWrite ?_) (post_ext g) fun _ => KT.pure _ fun _ h => h
        intro mm mm' h
        cases h; exact callKept_escapeVal mm v
  | unwind _ =>
    dsimp only
    split
    · exact Keeps.kt_bind (Keeps.emit _) (post_ext g) fun _ => KT.throw _
    · exact KT.throw _

/-! ## The C++ runtime's landing pads -/

theorem keeps_excBlock {what : String} {v : Val} : Keeps (Eh.excBlock what v) := by
  unfold Eh.excBlock
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asPtr
    | ck_keeps_leaf)

theorem keeps_getField {p : Ptr} {o : Nat} {t : Ty} : Keeps (Eh.getField p o t) := by
  unfold Eh.getField; ck_keeps

theorem keeps_setField {p : Ptr} {o : Nat} {t : Ty} {v : Val} : Keeps (Eh.setField p o t v) := by
  unfold Eh.setField
  exact Keeps.memWrite fun _ _ h => callKept_store h

theorem keeps_getPtrField {what : String} {p : Ptr} {o : Nat} : Keeps (Eh.getPtrField what p o) := by
  unfold Eh.getPtrField
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_getField
    | with_reducible exact keeps_asPtr
    | ck_keeps_leaf)

theorem keeps_thrownType {what : String} {p : Ptr} : Keeps (Eh.thrownType what p) := by
  unfold Eh.thrownType
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_getPtrField
    | with_reducible exact Keeps.getAddrs
    | ck_keeps_leaf)

theorem keeps_catches {m : Module} {h t : GlobalId} : Keeps (Eh.catches m h t) := by
  unfold Eh.catches; ck_keeps

theorem keeps_firstCatch {m : Module} {t : GlobalId} :
    ∀ cs : List CatchClause, Keeps (Eh.firstCatch m t cs)
  | [] => by unfold Eh.firstCatch; ck_keeps
  | .all :: _ => by unfold Eh.firstCatch; ck_keeps
  | .typeinfo _ :: cs => by
    unfold Eh.firstCatch
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_catches
      | with_reducible exact keeps_firstCatch cs
      | ck_keeps_leaf)

theorem keeps_adjustedFor {m : Module} {p : Ptr} {c : CatchClause} :
    Keeps (Eh.adjustedFor m p c) := by
  unfold Eh.adjustedFor
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_getField
    | ck_keeps_leaf)

theorem keeps_landing {m : Module} {lp : LandingPad} {e : Val} : Keeps (Eh.landing? m lp e) := by
  unfold Eh.landing?
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_excBlock
    | with_reducible exact keeps_thrownType
    | with_reducible exact keeps_firstCatch _
    | with_reducible exact keeps_setField
    | with_reducible exact keeps_adjustedFor
    | ck_keeps_leaf)

theorem keeps_padFor {m : Module} {fn : Func} {k : RetK} {e : Val} : Keeps (padFor m fn k e) := by
  unfold padFor
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_blockQ
    | with_reducible exact keeps_landing
    | ck_keeps_leaf)

/-! ## `fnResume` -/

/-- **Leaving a function** (`popFrame`): from a running frame's assertion, the call's
postcondition. -/
theorem post_popFrame (g : Glob) :
    KT (fun s => FnKept g (globOf s.mem)) IR.popFrame (fun _ s => Post g s) := by
  rw [popFrame_mem]
  exact KT.bind (R := fun _ s => Post g s) (KT.memWrite fun _ h _ hm => callKept_popFrame h hm)
    fun _ => KT.modify fun _ h => h

/-- A jump continues a defined function's frame. -/
theorem kt_takeJump_inl {g : Glob} {fn : Func} {fr : FnFrame} {ρ : Env} {vis pushed : List Val}
    {j : Jump} :
    KT (fun s => FnKept g (globOf s.mem))
      (takeJump fn fr ρ vis pushed j >>= fun x => pure (Sum.inl x)) (ResumeA g) :=
  kt_takeJump_sumInl fun _ _ h => h

/-- The rest of `fnResume` after the reveal, under a precondition that `CallKept` extends (`hP`,
as `Keeps.kt_bind` asks): `ret` closes the continuation after a returned call's result, `jump` a
jump, `fin` the end of the frame after an unwinding no pad catches. Used from a running frame's
assertion (`fnResume_kept`) and from `CallKept` at the caller (`kt_fnResume_callKept`,
`IR/CallKept/Steps.lean`). -/
macro "fnResume_rest_with" hP:term:max ret:term:max jump:term:max fin:term:max :
    tactic => `(tactic| (
  split
  · refine keeps_callResult.kt_bind $hP fun _ => ?_
    split
    · exact KT.pure _ $ret
    · exact $jump
  · split
    · exact KT.throw_bind _
    · refine (keeps_unwindArgs _ _).kt_bind $hP fun _ => ?_
      refine keeps_padFor.kt_bind $hP fun _ => ?_
      refine (keeps_unwindCopies _ _).kt_bind $hP fun _ => ?_
      split
      · exact $jump
      · refine keeps_vaExit.kt_bind $hP fun _ => ?_
        split
        · exact KT.throw_bind _
        · exact $fin))

/-- `fnResume_rest_with` from a running frame's assertion at the snapshot `g`. -/
macro "fnResume_rest" g:term:max : tactic => `(tactic| fnResume_rest_with (fnKept_ext $g)
  (fun _ h => h) kt_takeJump_inl
  ((keeps_exitParams _ _).kt_bind (fnKept_ext $g) fun _ =>
    (post_popFrame $g).bind fun _ => KT.pure _ fun _ h => h))

/-- **The `fnResume` obligation.** -/
theorem fnResume_kept (m : Module) (g g' : Glob) (fr : FnFrame) (r : Ret)
    (hl : SuspKept m g fr g') : KT (Post g') (fnResume m fr r) (ResumeA g) := by
  refine KT.conseq (P := fun s => SuspKept m g fr (globOf s.mem)) ?_
    (fun _ hs => hl.callKept hs) (fun _ _ h => h)
  unfold fnResume
  refine (KT.releaseCopies (Q' := fun _ s => SuspKept m g fr (globOf s.mem)) (fun _ _ h => h)
    fun _ h => suspKept_uncharged h).bind fun _ => ?_
  refine KT.bind kt_funcQ fun fn => KT.intro fun s₀ ⟨hf, hs₀⟩ => ?_
  refine KT.conseq (P := fun s => SuspKept m g fr (globOf s.mem)) ?_ (fun _ h => h ▸ hs₀)
    (fun _ _ h => h)
  dsimp only
  -- After the reveal, the running frame's assertion; then the rest keeps it or ends the frame.
  split
  · refine (fnKept_hideFrame_reveal hf).bind fun _ => ?_
    fnResume_rest g
  · rename_i ht
    refine KT.conseq ?_ (fun _ h => h.fnKept (by simpa using ht)) (fun _ _ h => h)
    fnResume_rest g

end LLVM2Lean.IR.CallKept

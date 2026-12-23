import Equiv.Whole.LibOkExact
import Equiv.Whole.LibCallL4
import Equiv.Corr.FragmentF4
import Equiv.Whole.LibOkExactF4Stmt

/-!
# `ReachL` closure lemmas

LLVM2Lean-only facts that move `ReachL` (the configurations of `runL`'s machine, `LibOkExact`)
along a run, for LibOk''s discharge: the per-call facts are stated at a
reached cursor, and these lemmas show the cursors a MidBlockF4 walk visits are reached.

* **One step** (`reachL_mstep`): a reached configuration whose `mstep` run continues reaches the
  next one. Its forms per machine transition: `reachL_fstep` (a frame continues),
  `reachL_fstep_call` (a frame calls), `reachL_init` (a call enters its frame), `reachL_resume`
  and `reachL_fnResume` (a result resumes the caller).
* **(B1)** `reachL_inst`: one non-call, non-`alloca` instruction at a reached cursor, as
  `fnStep`'s generic arm (`instRun`), gives the next cursor with the value pushed.
  `run_fnStep_alloca` and `run_fnStep_callInline` are the `alloca` and inline-call arms, for
  `reachL_fstep`. On the walk side (`instsB`, the shape of `MidBlockF4`'s `cl.run`),
  `blockStep_stepI_inst` shows Spec/Block's `stepI` is the same `instRun`, and `run_instsB_inst`,
  `run_instsB_alloca` and `run_instsB_callInline` advance the walk at the same run equations.
* **(B2)** `reachL_libCall`: a reached call of any tail kind whose `beginCall` returns a
  declaration's target reaches that declaration's environment frame (`started = false`,
  `exit = none`, attributes `dc.attrs.meet site`) at the state after `beginCall` and the tail hide
  (`hideIf fn ρ (tailB c.tail)`: `hideFrame fn ρ true` at `tail`/`musttail`, nothing otherwise,
  `hideIf_run_nt`): `retAttrs` and `init` do not touch the state. `reachL_libCall_plain`
  instantiates it at `LibCallL4.beginCall_decl`'s plain shape, where `beginCall` leaves the
  cursor's own state; at a non-tail call (`reachL_libCall_plain_nt`) so does the hide, so every
  counter is unchanged.
* **Tail calls.** Every call-side lemma (`run_fnStep_callDecl`, `run_fnStep_callOut`,
  `run_instsB_call`, `cursorL_libCall`, `cursorL_call`, `cursorL_enter`) takes the hide's run
  `hh` as a premise instead of excluding `tail`, and the caller resumes at `resumeI … (tailB
  c.tail)`, which reveals the frame again (`fnResume` at `fr.tail = tailB c.tail`). `musttail`
  is covered by the same equations; F4 never admits it.
* **(B3)** `reachL_ret_of_call`: a reached call whose big step (`Module.call`) returns `r` reaches
  `.ret r st` at the returned state. It runs the callee's small steps above `st`, by stack
  extension (`appSt`, `mstep_app`, `cstep_app`) of the halting run `callBig`'s `iter` makes
  (`halts_app`, `callBig_app`). Then `reachL_fnResume` takes the caller's frame on.
* **Cursors** (`CursorL`): the reached side of a walk position, a reached frame at block `b` with
  `isr = b.insts.drop pc` still to run. `cursorL_of_reachL` starts one at a reached frame, and
  `cursorL_inst`, `cursorL_alloca`, `cursorL_callInline` and `cursorL_call` (a defined or declared
  callee that returns, through `run_fnStep_callOut`, (B3) and `resumeI`) move it past one
  instruction; `cursorL_libCall` is (B2) at a cursor. `cursorL_jump` (an F4 terminator, through
  `fnStep_term_eq`: `fnStep` at the terminator is the walk's `termB`) and `cursorL_enter` (a
  defined callee's entry) start the next block's cursor. `run_instsB_call` is the walk side of
  `cursorL_call`.
* **(B4)** `run_fnStep_br` (a `br` terminator through `takeJump`, for `reachL_fstep`) and
  `reachL_enterFn` (a defined non-variadic callee's entry through `initFn`, at block 0, `pc` 0).

Rule 6: `toy_app_live` meets `mstep_app`'s `Live` premise on a toy frame semantics, and
`toy_app_halt` shows the stack extension fails at the halting configuration `.ret r []`.
-/

namespace Equiv.Whole.LibOkExactReach

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExact (From stepL)
open Equiv.Whole.LibOkExactF4Stmt (tailB hideIf hideIf_false)

section Generic
variable {C Fr R : Type}

/-- `x` with `tail` appended below its suspended frames. -/
def appSt (tail : List Fr) : MState C Fr R → MState C Fr R
  | .call c st => .call c (st ++ tail)
  | .exec fr st => .exec fr (st ++ tail)
  | .ret r st => .ret r (st ++ tail)

/-- `appSt` on a step's continuation; a result is kept. -/
def appK (tail : List Fr) : MState C Fr R ⊕ R → MState C Fr R ⊕ R
  | .inl x => .inl (appSt tail x)
  | .inr r => .inr r

/-- Not a result on the empty stack (the machine's only halting configuration). -/
def Live : MState C Fr R → Prop
  | .ret _ [] => False
  | _ => True

theorem mstep_app {m : Type → Type} [Monad m] [LawfulMonad m] (F : FrameSem m C Fr R)
    (tail : List Fr) : ∀ x : MState C Fr R, Live x → mstep F (appSt tail x) = appK tail <$> mstep F x
  | .call c st, _ => by
    simp only [appSt, mstep_call, Functor.map_map]; rfl
  | .exec fr st, _ => by
    simp only [appSt, mstep_exec, Functor.map_map]
    congr; funext r; rcases r with fr' | r | ⟨c, susp⟩ <;> rfl
  | .ret r (susp :: st), _ => by
    simp only [appSt, List.cons_append, mstep_ret_cons, Functor.map_map]
    congr; funext r; cases r <;> rfl

/-- `mstep` away from the halting configuration always continues: its result is `.inl`. -/
theorem mstep_live {m : Type → Type} [Monad m] [LawfulMonad m] (F : FrameSem m C Fr R) :
    ∀ x : MState C Fr R, Live x → ∃ g : m (MState C Fr R), mstep F x = Sum.inl <$> g
  | .call c st, _ => ⟨(fun fr => .exec fr st) <$> F.init c, by
      simp only [mstep_call, Functor.map_map]⟩
  | .exec fr st, _ => ⟨(fun r => match execK st r with | .inl y => y | .inr _ => .exec fr st) <$> F.fstep fr, by
      simp only [mstep_exec, Functor.map_map]
      congr; funext r; rcases r with fr' | r | ⟨c, susp⟩ <;> rfl⟩
  | .ret r (susp :: st), _ => ⟨(fun r => match retK st r with | .inl y => y | .inr _ => .exec susp st) <$>
      F.resume susp r, by
      simp only [mstep_ret_cons, Functor.map_map]
      congr; funext r; cases r <;> rfl⟩

end Generic

section Cfg
variable {ε σ E C Fr R : Type}

/-- `appSt` on a configuration with its state. -/
def appC (tail : List Fr) (p : MState C Fr R × σ) : MState C Fr R × σ := (appSt tail p.1, p.2)

/-- `appC` on a configuration step's outcome; an end is kept. -/
def appR (tail : List Fr) : (MState C Fr R × σ) ⊕ (Except ε R × σ) → (MState C Fr R × σ) ⊕ (Except ε R × σ)
  | .inl p => .inl (appC tail p)
  | .inr e => .inr e

theorem route_appK (tail : List Fr) (p : Except ε (MState C Fr R ⊕ R) × σ) :
    route (p.1.map (appK tail), p.2) = appR tail (route p) := by
  obtain ⟨r, s⟩ := p
  rcases r with e | x | r <;> rfl

/-- **Stack extension of one configuration step**: away from the halting configuration, the step
of `x` with `tail` below its frames is `x`'s step with `tail` below the next configuration. -/
theorem cstep_app (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) (tail : List Fr)
    (x : MState C Fr R × σ) (hx : Live x.1) :
    SemM.cstep (mstep F) o (appC tail x) = appR tail <$> SemM.cstep (mstep F) o x := by
  obtain ⟨x, s⟩ := x
  simp only [SemM.cstep, appC, mstep_app F tail x hx, SemM.run_map, Functor.map_map]
  congr; funext p; exact route_appK tail p

/-- A live configuration's step never ends with a result. -/
theorem cstep_live (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc)
    (x : MState C Fr R × σ) (hx : Live x.1) {l : List E} {r : R} {s' : σ}
    (h : SemM.cstep (mstep F) o x = .ret l (.inr (.ok r, s'))) : False := by
  obtain ⟨x, s⟩ := x
  obtain ⟨g, hg⟩ := mstep_live F x hx
  simp only [SemM.cstep, hg, SemM.run_map, Functor.map_map] at h
  cases hq : (g.run o s) with
  | div _ => rw [hq] at h; cases h
  | ret l' p =>
    rw [hq, T.map_ret] at h
    obtain ⟨q, s''⟩ := p
    rcases q with e | y <;> cases h

/-- **A halting run, below a tail**: if the run of `x` halts with result `r` in state `s'`, and
`P` holds of `x` with `tail` below its frames and is closed under configuration steps that
continue, then `P` holds of the result configuration `.ret r tail` at `s'`. -/
theorem halts_app (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc) (tail : List Fr)
    (P : MState C Fr R × σ → Prop)
    (hP : ∀ x x' l, P x → SemM.cstep (mstep F) o x = .ret l (.inl x') → P x') :
    ∀ {x : MState C Fr R × σ} {t : List E} {y : Except ε R × σ},
      TStep.Halts (toTStep (SemM.cstep (mstep F) o)) x t y →
      ∀ {r : R} {s' : σ}, y = (.ok r, s') → P (appC tail x) → P (.ret r tail, s') := by
  intro x t y h
  induction h with
  | ret x es y hs =>
    intro r s' hy hx; subst hy
    unfold toTStep at hs
    split at hs
    · rename_i l z hf
      cases hs
      by_cases hl : Live x.1
      · exact (cstep_live F o x hl hf).elim
      · obtain ⟨xm, s⟩ := x
        rcases xm with _ | _ | ⟨r', _ | _⟩ <;> try exact (hl trivial).elim
        simp only [SemM.cstep, mstep_ret_nil, SemM.run_pure, T.map_ret] at hf
        cases hf
        exact hx
    · cases hs
  | next x x' es t y hs _ ih =>
    intro r s' hy hx
    unfold toTStep at hs
    split at hs
    · rename_i l z hf
      cases hs
      by_cases hl : Live x.1
      · refine ih hy (hP _ _ es hx ?_)
        rw [cstep_app F o tail x hl, hf, T.map_ret]; rfl
      · obtain ⟨xm, s⟩ := x
        rcases xm with _ | _ | ⟨r', _ | _⟩ <;> try exact (hl trivial).elim
        simp only [SemM.cstep, mstep_ret_nil, SemM.run_pure, T.map_ret] at hf
        cases hf
    · cases hs
      exact ih hy hx

/-- **A big-step call that returns, as machine steps below a tail**: if `callBig F c` returns `r`
in state `s'` from `s`, and `P` holds of `.call c tail` at `s` and is closed under configuration
steps, then `P` holds of `.ret r tail` at `s'`. -/
theorem callBig_app (F : FrameSem (SemM ε σ E) C Fr R) (o : Orc)
    (tail : List Fr) (P : MState C Fr R × σ → Prop)
    (hP : ∀ x x' l, P x → SemM.cstep (mstep F) o x = .ret l (.inl x') → P x')
    {c : C} {s s' : σ} {l : List E} {r : R}
    (h : (callBig F c).run o s = .ret l (.ok r, s')) (hc : P (.call c tail, s)) :
    P (.ret r tail, s') := by
  rw [← runM_call_nil, runM, SemM.run_iter] at h
  exact halts_app F o tail P hP (halts_toTStep_of_iter h) rfl (by simpa [appC, appSt] using hc)

end Cfg

/-! ## (B3) A call that returns, in `ReachL` -/

/-- `ReachL` is closed under the machine's configuration steps (`ReachL.step`, in `cstep` form). -/
theorem reachL_cstep {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ x x' l, ReachL m f args o x →
      (haveI : Who := Who.main; SemM.cstep (mstep (sem {} m)) o x) = .ret l (.inl x') →
      ReachL m f args o x' :=
  fun _ _ _ hx h => .step hx h

/-- **(B3) A reached call that returns**: if the call `.call tgt st` is reached, and the callee's
big step (`Module.call {} m tgt`, LLVM2Lean's semantics of the call) returns `r` from the reached
state, then the result configuration `.ret r st` is reached, at the state the call returns in. -/
theorem reachL_ret_of_call {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {tgt : CallTarget} {st : List CallFrame} {s1 s2 : St} {l : List Event} {r : Ret}
    (hR : ReachL m f args o (.call tgt st, s1))
    (h : (haveI : Who := Who.main; (Module.call {} m tgt : M Ret)).run o s1 = .ret l (.ok r, s2)) :
    ReachL m f args o (.ret r st, s2) :=
  by
  letI : Who := Who.main
  unfold Module.call at h
  have hP := @reachL_cstep m f args o
  have := callBig_app (ε := Outcome) (σ := St) (E := Event) (sem {} m) o st (ReachL m f args o)
  exact this hP h hR

/-! ## One machine step from its run -/

/-- **A machine step read off its run**: if `x` is reached and the run of its step `mstep` at the
reached state continues with `x'` in `s'`, then `(x', s')` is reached. -/
theorem reachL_mstep {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {x x' : MState CallTarget CallFrame Ret} {s s' : St} {l : List Event}
    (hR : ReachL m f args o (x, s))
    (h : (haveI : Who := Who.main; (mstep (sem {} m) x : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o s
      = .ret l (.ok (.inl x'), s')) :
    ReachL m f args o (x', s') := by
  refine .step hR (l := l) ?_
  simp only [machineT, SemM.cstep, h, T.map_ret]
  rfl

/-- **The resume step**: a reached result above a suspended frame `susp`, whose `resume` runs to
`y`, reaches `retK stk y`'s configuration (the caller's frame continuing, or the next result). -/
theorem reachL_resume {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {r : Ret} {susp : CallFrame} {stk : List CallFrame} {s s' : St} {l : List Event}
    {y : CallFrame ⊕ Ret}
    (hR : ReachL m f args o (.ret r (susp :: stk), s))
    (h : (haveI : Who := Who.main; ((sem {} m).resume susp r : M (CallFrame ⊕ Ret))).run o s
      = .ret l (.ok y, s')) :
    ReachL m f args o (match y with | .inl fr => .exec fr stk | .inr r' => .ret r' stk, s') := by
  refine reachL_mstep hR (l := l) ?_
  simp only [mstep_ret_cons, SemM.run_map, h, T.map_ret]
  rcases y <;> rfl

/-- **A function frame resumed after a returned call** (`fnResume`'s `.inst` arm, at the caller
cursor): a reached `.ret (.ret w) (.fn fr :: stk)` whose `fnResume` continues with frame `fr'`
reaches `.exec fr' stk`. -/
theorem reachL_fnResume {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {r : Ret} {fr : FnFrame} {fr' : CallFrame} {stk : List CallFrame} {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.ret r (.fn fr :: stk), s))
    (h : (haveI : Who := Who.main; (fnResume m fr r : M (CallFrame ⊕ Ret))).run o s
      = .ret l (.ok (.inl fr'), s')) :
    ReachL m f args o (.exec fr' stk, s') :=
  reachL_resume (y := .inl fr') hR h

/-- **A frame step that continues**: a reached `.exec fr stk` whose `fstep` gives the frame `fr'`
reaches `.exec fr' stk` (B1: an instruction or a jump at a cursor). -/
theorem reachL_fstep {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr fr' : CallFrame} {stk : List CallFrame} {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.exec fr stk, s))
    (h : (haveI : Who := Who.main; ((sem {} m).fstep fr : M (CallFrame ⊕ (Ret ⊕ CallTarget × CallFrame)))).run o s
      = .ret l (.ok (.inl fr'), s')) :
    ReachL m f args o (.exec fr' stk, s') := by
  refine reachL_mstep hR (l := l) ?_
  simp only [mstep_exec, SemM.run_map, h, T.map_ret]
  rfl

/-- **A frame step that calls** (B2's first half): a reached `.exec fr stk` whose `fstep` calls
`tgt` suspending `susp` reaches `.call tgt (susp :: stk)`. -/
theorem reachL_fstep_call {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr susp : CallFrame} {tgt : CallTarget} {stk : List CallFrame} {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.exec fr stk, s))
    (h : (haveI : Who := Who.main; ((sem {} m).fstep fr : M (CallFrame ⊕ (Ret ⊕ CallTarget × CallFrame)))).run o s
      = .ret l (.ok (.inr (.inr (tgt, susp))), s')) :
    ReachL m f args o (.call tgt (susp :: stk), s') := by
  refine reachL_mstep hR (l := l) ?_
  simp only [mstep_exec, SemM.run_map, h, T.map_ret]
  rfl

/-- **A call's entry** (B2's second half, B4's callee entry): a reached `.call tgt stk` whose
`init` gives frame `fr` reaches `.exec fr stk`. -/
theorem reachL_init {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {tgt : CallTarget} {fr : CallFrame} {stk : List CallFrame} {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.call tgt stk, s))
    (h : (haveI : Who := Who.main; ((sem {} m).init tgt : M CallFrame)).run o s
      = .ret l (.ok fr, s')) :
    ReachL m f args o (.exec fr stk, s') := by
  refine reachL_mstep hR (l := l) ?_
  simp only [mstep_call, SemM.run_map, h, T.map_ret]
  rfl

/-! ## (B2) A library call at a reached cursor -/

/-- At a call that is not `tail`/`musttail`, the hide is the identity: any run of
`hideIf fn ρ (tailB tk)` from `s` to `s'` is `hideIf_false`'s. -/
theorem hideIf_run_nt {fn : Func} {ρ : Env} {tk : TailKind} {o : Orc} {s : St}
    (htk : tailB tk = false) : (hideIf fn ρ (tailB tk)).run o s = .ret [] (.ok (), s) := by
  rw [htk]; exact hideIf_false fn ρ o s

/-- **`fnStep` at a call that leaves the function**: at an instruction `.call c` of any tail kind,
if `beginCall` returns the target `tgt` of a declaration `d` (an external call) in `s1`, and the
tail hide (`hideIf fn ρ (tailB c.tail)`: `hideFrame fn ρ true` at a `tail`/`musttail` call,
nothing otherwise) runs from `s1` to `s1'`, then `fnStep` suspends the caller's frame (marked
`tail := tailB c.tail`) and calls `tgt`, in `s1'`, with the events of both (`tgt.retAttrs` only
reads the declaration). -/
theorem run_fnStep_callDecl {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call} {tgt : CallTarget} {d : DeclId} {dc : Decl} {s s1 s1' : St}
    {l lh : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call c))
    (hbc : (haveI : Who := Who.main; (beginCall cfg m fn fr.env c : M _)).run o s
      = .ret l (.ok (.inl tgt), s1))
    (hh : (hideIf fn fr.env (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hd : tgt.code = .decl d) (hdc : m.decls[d]? = some dc) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret (l ++ lh) (.ok (.inr (.inr (tgt, .fn { fr with
          k := .inst, tail := tailB c.tail, site := c, calleeRet := dc.retAttrs,
          callArgs := tgt.args, copyCharge := c.copyCharge cfg,
          calleeLate := CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code }))),
        s1') := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin]
  rw [SemM.run_bind, hbc, T.ret_bind]
  unfold hideIf tailB at hh
  cases htl : (c.tail == .tail || c.tail == .musttail)
  · simp only [htl, Bool.false_eq_true, ↓reduceIte, SemM.run_pure] at hh ⊢
    cases hh
    simp only [CallTarget.retAttrs, Code.retAttrs, hd, Module.decl?, hdc, pure_bind]
    simp [T.prepend, tailB, htl]
  · simp only [htl, ↓reduceIte] at hh ⊢
    rw [SemM.run_bind_ok hh]
    simp only [CallTarget.retAttrs, Code.retAttrs, hd, Module.decl?, hdc, pure_bind]
    simp [T.prepend, tailB, htl]

/-- **`init` at a declaration** builds its environment frame and reads nothing: the frame has
`started = false`, `exit = none`, and the declaration's and the call site's attributes. -/
theorem run_init_decl {cfg : SemCfg} {m : Module} {o : Orc} {tgt : CallTarget} {d : DeclId}
    {dc : Decl} {s : St} (hd : tgt.code = .decl d) (hdc : m.decls[d]? = some dc) :
    (haveI : Who := Who.main; (init cfg m tgt : M CallFrame)).run o s
      = .ret [] (.ok (.env {
          decl := d, args := tgt.args, argTys := tgt.argTys, attrs := dc.attrs.meet tgt.site }), s) := by
  letI : Who := Who.main
  unfold init
  simp only [hd, Module.decl?, hdc, pure_bind]
  rfl

/-- **(B2) A reached library call reaches its environment frame**: at a reached cursor whose
instruction is a `.call c` of any tail kind, if `beginCall` returns the target `tgt` of declaration
`d` in state `s1`, and the tail hide (`hideIf … (tailB c.tail)`) runs from `s1` to `s1'`, then the
environment frame of `d` (not started, no exit, attributes `dc.attrs.meet tgt.site`) is reached at
`s1'`, above the suspended caller. Neither `tgt.retAttrs` nor `init` touch the state, so the ticks
at `s1'` are those after `beginCall` and the hide (`s1' = s1` at a non-tail call). -/
theorem reachL_libCall {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr : FnFrame} {stk : List CallFrame} {fn : Func} {b : Block} {c : Call} {tgt : CallTarget}
    {d : DeclId} {dc : Decl} {s s1 s1' : St} {l lh : List Event}
    (hR : ReachL m f args o (.exec (.fn fr) stk, s))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call c))
    (hbc : (haveI : Who := Who.main; (beginCall {} m fn fr.env c : M _)).run o s
      = .ret l (.ok (.inl tgt), s1))
    (hh : (hideIf fn fr.env (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hd : tgt.code = .decl d) (hdc : m.decls[d]? = some dc) :
    ∃ susp, ReachL m f args o
      (.exec (.env {
          decl := d, args := tgt.args, argTys := tgt.argTys, attrs := dc.attrs.meet tgt.site }) (susp :: stk), s1') :=
  ⟨_, reachL_init (reachL_fstep_call hR (run_fnStep_callDecl hfn hb hin hbc hh hd hdc))
    (run_init_decl hd hdc)⟩

/-- **(B2) at a plain library call** (`LibCallL4.beginCall_decl`'s shape: a non-variadic
declaration and call with no attributes, of any tail kind `tk`, arguments that evaluate with no
event and pass the plain checks): `beginCall` leaves the state at `s`, so the environment frame
`⟨d, vs, tys, dc.attrs.meet {}⟩` (not started, no exit) is reached at the state `s'` the tail hide
leaves from `s` (`hideIf fn ρ (tailB tk)`); at a non-tail call that is `s` itself
(`reachL_libCall_plain_nt`). -/
theorem reachL_libCall_plain {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr : FnFrame} {stk : List CallFrame} {fn : Func} {b : Block} {d : DeclId} {dc : Decl}
    {fty : FnTy} {cargs : List Arg} {tk : TailKind} {cc : Option CallConv} {vs : List Val}
    {s s' : St} {lh : List Event}
    (hR : ReachL m f args o (.exec (.fn fr) stk, s))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call ⟨.external d, fty, cargs, {}, {}, tk, {}, cc⟩))
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : cargs.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (hlen : cargs.length = vs.length)
    (hev : haveI : Who := Who.main; ∀ p ∈ cargs.zip vs, (p.1.val.eval fr.env : M Val).run o s
      = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2)
    (hh : (hideIf fn fr.env (tailB tk)).run o s = .ret lh (.ok (), s')) :
    ∃ susp, ReachL m f args o
      (.exec (.env {
          decl := d, args := vs, argTys := cargs.map (·.ty), attrs := dc.attrs.meet {} }) (susp :: stk), s') :=
  reachL_libCall (tgt := ⟨.decl d, vs, cargs.map (·.ty), {}⟩) hR hfn hb hin
    (by letI : Who := Who.main; exact LibCallL4.beginCall_decl hd hty hva hat hpa hra hrt hlen hev)
    hh rfl hd

/-- `reachL_libCall_plain` at a non-tail call: the frame is reached at the cursor's own state
`s`, so every counter (`St.ticks`) is the cursor's. -/
theorem reachL_libCall_plain_nt {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr : FnFrame} {stk : List CallFrame} {fn : Func} {b : Block} {d : DeclId} {dc : Decl}
    {fty : FnTy} {cargs : List Arg} {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hR : ReachL m f args o (.exec (.fn fr) stk, s))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call ⟨.external d, fty, cargs, {}, {}, tk, {}, cc⟩))
    (htk : tailB tk = false)
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : cargs.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (hlen : cargs.length = vs.length)
    (hev : haveI : Who := Who.main; ∀ p ∈ cargs.zip vs, (p.1.val.eval fr.env : M Val).run o s
      = .ret [] (.ok p.2, s) ∧ LibCallL4.PlainVAt o s p.2) :
    ∃ susp, ReachL m f args o
      (.exec (.env {
          decl := d, args := vs, argTys := cargs.map (·.ty), attrs := dc.attrs.meet {} }) (susp :: stk), s) :=
  reachL_libCall_plain hR hfn hb hin hd hty hva hat hpa hra hrt hlen hev (hideIf_run_nt htk)

/-! ## (B1) One instruction at a reached cursor -/

/-- `fnStep`'s generic instruction arm (`checkInstEffect`, `exec`, `checkCasWrite`,
`poisonInits`, `nosyncLate`): the value of a non-call, non-`alloca` instruction `i` of `fn` at
block `l`, in scope `ρ`. -/
def instRun (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) (i : Inst) : M Val :=
  haveI : Who := Who.main
  do
    let (ur, pz) ← checkInstEffect ρ i
    let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
    checkCasWrite ρ i v
    poisonInits pz
    nosyncLate m i
    return v

/-- **`fnStep` at a non-call, non-`alloca` instruction** steps to the next cursor, with the
instruction's value pushed (`instRun`). -/
theorem run_fnStep_inst {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {i : Inst} {v : Val} {s s' : St} {l : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun cfg m fn fr.blk fr.env i).run o s = .ret l (.ok v, s')) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret l (.ok (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })), s') := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind]
  split
  · rename_i c hc'
    rw [hin] at hc'; cases hc'; exact absurd rfl (hc c)
  · rename_i hc'
    rw [hin] at hc'; cases hc'; exact absurd rfl (ha _ _ _ _ _)
  · rename_i i' _ _ hc'
    rw [hin] at hc'; cases hc'
    have : (instRun cfg m fn fr.blk fr.env i >>= fun v =>
        (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) : M StepRes)).run o s
        = .ret l (.ok (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })), s') := by
      rw [SemM.run_bind, h, T.ret_bind]; simp [T.prepend]
    simpa only [instRun, bind_assoc, pure_bind] using this
  · rename_i hc'
    rw [hin] at hc'; cases hc'

/-- **(B1) One instruction at a reached cursor**: a reached function frame at a non-call,
non-`alloca` instruction `i`, whose run (`instRun`) gives `v` in `s'`, reaches the next cursor
with `v` pushed, at `s'`. -/
theorem reachL_inst {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {fr : FnFrame} {stk : List CallFrame} {fn : Func} {b : Block} {i : Inst} {v : Val}
    {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.exec (.fn fr) stk, s))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun {} m fn fr.blk fr.env i).run o s = .ret l (.ok v, s')) :
    ReachL m f args o (.exec (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) stk, s') :=
  reachL_fstep hR (run_fnStep_inst hfn hb hin hc ha h)

/-- **`fnStep` at an `alloca`** steps to the next cursor with `allocaStep`'s value pushed. -/
theorem run_fnStep_alloca {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {t : Ty} {cw : Nat} {count : Opd} {align : Nat} {sd : Bool} {v : Val}
    {s s' : St} {l : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.alloca t cw count align sd))
    (h : (haveI : Who := Who.main;
      (allocaStep cfg fr.env (allocaStatic fr.blk count) sd t cw count align : M Val)).run o s
        = .ret l (.ok v, s')) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret l (.ok (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })), s') := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin]
  rw [SemM.run_bind, h, T.ret_bind]; simp [T.prepend]

/-- **`fnStep` at a call answered inline** (`beginCall` returns a value: an intrinsic or a
built-in it runs itself) steps to the next cursor with that value pushed. -/
theorem run_fnStep_callInline {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call} {v : Val} {s s' : St} {l : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call c))
    (h : (haveI : Who := Who.main; (beginCall cfg m fn fr.env c : M _)).run o s
      = .ret l (.ok (.inr v), s')) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret l (.ok (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })), s') := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin]
  rw [SemM.run_bind, h, T.ret_bind]; simp [T.prepend]

/-! ## (B1) The walk side: `instsB` at the same run -/

section Walk
local instance whoMain : Who := Who.main

/-- **`stepI` at a non-call, non-`alloca` instruction is `instRun`** (Spec/Block's direct-style
walk, `execK`/`execMemK`/`execCasK`): the walk's instruction step and the machine's `fnStep` run the
same computation (`checkInstEffect` .. `nosyncLate`), so one run equation moves both. -/
theorem blockStep_stepI_inst {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {l : Label} {ρ : Env} {k : Val → BMl Ret} {i : Inst}
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd) :
    (blockStep (stepI cfg m call f fn l ρ k i) : M _) =
      (instRun cfg m fn l ρ i >>= fun v => blockStep (k v)) := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca => exact absurd rfl (ha _ _ _ _ _)
  | load | store | atomicrmw | fence =>
    simp [instRun, stepI, execMemK, checkCasWrite, Inst.i2pSlice]
  | cmpxchg => simp [instRun, stepI, execCasK, Inst.i2pSlice]
  | _ => simp [instRun, stepI, IR.execK, checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.i2pSlice]
/-- **(B1) on the walk side**: a run of `instRun` from `s` to `s'` with value `v` advances
`instsB` by one instruction, pushing `v`. With `reachL_inst` at the same run equation, the walk
(`instsB`, `MidBlockF4`'s `cl.run`) and the reached cursor move in lock step. -/
theorem run_instsB_inst {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {t : Term} {ρ : Env} {i : Inst} {isr : List Inst} {o : Orc}
    {v : Val} {s s' : St} {l : List Event}
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun cfg m fn lb ρ i).run o s = .ret l (.ok v, s')) :
    (blockStep (instsB cfg m call f fn lb t ρ (i :: isr))).run o s
      = T.prepend l ((blockStep (instsB cfg m call f fn lb t (ρ.push v) isr)).run o s') := by
  simp only [instsB]; rw [blockStep_stepI_inst hc ha, SemM.run_bind_ok h]
/-- The walk's `alloca` step, at the run `run_fnStep_alloca` takes. -/
theorem run_instsB_alloca {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {t : Term} {ρ : Env} {isr : List Inst} {o : Orc}
    {ty : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    {v : Val} {s s' : St} {l : List Event}
    (h : (allocaStep cfg ρ (allocaStatic lb count) sd ty cw count al : M Val).run o s = .ret l (.ok v, s')) :
    (blockStep (instsB cfg m call f fn lb t ρ (.alloca ty cw count al sd :: isr))).run o s
      = T.prepend l ((blockStep (instsB cfg m call f fn lb t (ρ.push v) isr)).run o s') := by
  simp only [instsB, stepI, blockStep_lift_bind]; rw [SemM.run_bind_ok h]
/-- The walk's inline call (`beginCall` returns a value), at the run `run_fnStep_callInline`
takes. -/
theorem run_instsB_callInline {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {t : Term} {ρ : Env} {c : Call} {isr : List Inst} {o : Orc}
    {v : Val} {s s' : St} {l : List Event}
    (h : (beginCall cfg m fn ρ c : M _).run o s = .ret l (.ok (.inr v), s')) :
    (blockStep (instsB cfg m call f fn lb t ρ (.call c :: isr))).run o s
      = T.prepend l ((blockStep (instsB cfg m call f fn lb t (ρ.push v) isr)).run o s') := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [instsB, stepI, blockStep_lift_bind]
  rw [SemM.run_bind_ok h]

/-- **(B3) on the walk side**: a call of any tail kind whose tail hide (`hideIf … (tailB c.tail)`)
runs, whose callee (`call`, the walk's meaning of calls) returns `r` and whose `resumeI` (at
`tl := tailB c.tail`, which reveals the frame again at a tail call) binds `v` advances `instsB`
past the call, at the run equations `cursorL_call` takes (with `call := Module.call {} m` there). -/
theorem run_instsB_call {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {t : Term} {ρ : Env} {c : Call} {isr : List Inst} {o : Orc}
    {tgt : CallTarget} {cra : ParamAttrs} {r : Ret} {v : Val} {s s1 s1' s2 s3 s4 : St}
    {l1 lh l2 l3 l4 : List Event}
    (hbc : (beginCall cfg m fn ρ c : M _).run o s = .ret l1 (.ok (.inl tgt), s1))
    (hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (tgt.retAttrs m : M ParamAttrs).run o s1' = .ret l2 (.ok cra, s2))
    (hcall : (call tgt).run o s2 = .ret l3 (.ok r, s3))
    (hres : (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code) (tailB c.tail)
        (c.copyCharge cfg) r : M (Val ⊕ Ret)).run o s3 = .ret l4 (.ok (.inl v), s4)) :
    (blockStep (instsB cfg m call f fn lb t ρ (.call c :: isr))).run o s
      = T.prepend l1 (T.prepend lh (T.prepend l2 (T.prepend l3 (T.prepend l4
          ((blockStep (instsB cfg m call f fn lb t (ρ.push v) isr)).run o s4))))) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨code, vs, tys, site⟩ := tgt
  simp only [instsB, stepI, blockStep_lift_bind]
  rw [SemM.run_bind_ok hbc]
  unfold hideIf tailB at hh
  unfold tailB at hres
  simp only at hh hres
  cases htl : (tk == .tail || tk == .musttail)
  · simp only [htl, Bool.false_eq_true, ↓reduceIte, SemM.run_pure] at hh hres ⊢
    cases hh
    simp only [blockStep_lift_bind]
    rw [SemM.run_bind_ok hra, SemM.run_bind_ok hcall, SemM.run_bind_ok hres, T.prepend_nil]
  · simp only [htl, ↓reduceIte] at hh hres ⊢
    simp only [blockStep_lift_bind]
    rw [SemM.run_bind_ok hh, SemM.run_bind_ok hra, SemM.run_bind_ok hcall, SemM.run_bind_ok hres]

end Walk

/-! ## (B4) Jumps and the callee's entry -/

/-- **`fnStep` at a `br`**: at the terminator (no instruction at `pc`), an unconditional branch
whose `takeJump` gives `fr'` steps to `fr'`. -/
theorem run_fnStep_br {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {j : Jump} {fr' : CallFrame} {s s' : St} {l : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = none) (ht : b.term = .br j)
    (h : (haveI : Who := Who.main; (takeJump fn fr fr.env [] [] j : M CallFrame)).run o s
      = .ret l (.ok fr', s')) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret l (.ok (.inl fr'), s') := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin, ht]
  rw [SemM.run_bind, h, T.ret_bind]; simp [T.prepend]

/-- **The callee's entry**: a reached call of a defined, non-variadic function `g`, with no
call-site `norecurse` it lacks, whose `initFn` gives `fr`, reaches `fr` (block 0, `pc` 0). -/
theorem reachL_enterFn {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {tgt : CallTarget} {g : FnId} {fn : Func} {fr : FnFrame} {stk : List CallFrame}
    {s s' : St} {l : List Event}
    (hR : ReachL m f args o (.call tgt stk, s))
    (hc : tgt.code = .fn g) (hg : m.funcs[g]? = some fn)
    (hnr : (tgt.site.norecurse && !fn.attrs.norecurse) = false) (hva : fn.ty.varargs = false)
    (h : (haveI : Who := Who.main; (initFn {} m g tgt.args tgt.site : M FnFrame)).run o s
      = .ret l (.ok fr, s')) :
    ReachL m f args o (.exec (.fn fr) stk, s') := by
  letI : Who := Who.main
  refine reachL_init hR (l := l) ?_
  show (init {} m tgt : M CallFrame).run o s = _
  unfold init
  simp only [hc, Module.func?, hg, pure_bind, hnr, hva, Bool.false_eq_true, ↓reduceIte]
  simp only [h, bind_pure_comp, SemM.run_map, T.map_ret]
  rfl

/-! ## Cursors along the walk -/

/-- **A reached cursor of the walk**: function `g` is `fn`, its block `lb` is `b`, and some reached
frame `fr` of `g` (above the stack `stk`, at state `s`) is at block `lb` with scope `ρ` and the
instructions `isr` still to run (`b.insts.drop fr.pc = isr`). This is the reached side of a
MidBlockF4 walk position, whose run is `blockStep (instsB … lb b.term ρ isr)` (`MidBlockF4` has
`b.insts = isp ++ isr`, so `fr.pc = isp.length`). -/
def CursorL (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (g : FnId) (fn : Func)
    (lb : Label) (b : Block) (ρ : Env) (isr : List Inst) (stk : List CallFrame) (s : St) : Prop :=
  m.funcs[g]? = some fn ∧ fn.blocks[lb]? = some b ∧
  ∃ fr : FnFrame, fr.fn = g ∧ fr.blk = lb ∧ fr.env = ρ ∧ b.insts.drop fr.pc = isr ∧
    ReachL m f args o (.exec (.fn fr) stk, s)

/-- The head of `is.drop pc` is `is[pc]`, and its tail is `is.drop (pc + 1)`. -/
theorem getElem?_of_drop {is isr : List Inst} {pc : Nat} {i : Inst} (h : is.drop pc = i :: isr) :
    is[pc]? = some i ∧ is.drop (pc + 1) = isr := by
  have hlt : pc < is.length := by
    have := congrArg List.length h; simp at this; omega
  rw [← List.getElem_cons_drop hlt] at h
  exact ⟨by rw [List.getElem?_eq_getElem hlt]; exact congrArg some (List.cons.inj h).1,
    (List.cons.inj h).2⟩

/-- **(B1) at a cursor**: a non-call, non-`alloca` head whose `instRun` gives `v` moves the cursor
past it with `v` pushed (`reachL_inst`). -/
theorem cursorL_inst {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId} {fn : Func}
    {lb : Label} {b : Block} {ρ : Env} {i : Inst} {isr : List Inst} {stk : List CallFrame}
    {v : Val} {s s' : St} {l : List Event}
    (hC : CursorL m f args o g fn lb b ρ (i :: isr) stk s)
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun {} m fn lb ρ i).run o s = .ret l (.ok v, s')) :
    CursorL m f args o g fn lb b (ρ.push v) isr stk s' := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  obtain ⟨hin, hd'⟩ := getElem?_of_drop hd
  exact ⟨hfn, hb, { fr with pc := fr.pc + 1, env := fr.env.push v }, rfl, rfl, rfl, hd',
    reachL_inst hR hfn hb hin hc ha h⟩

/-- **(B1) `alloca` at a cursor**, through `fnStep`'s `alloca` arm (`run_fnStep_alloca`). -/
theorem cursorL_alloca {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId} {fn : Func}
    {lb : Label} {b : Block} {ρ : Env} {isr : List Inst} {stk : List CallFrame}
    {ty : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
    {v : Val} {s s' : St} {l : List Event}
    (hC : CursorL m f args o g fn lb b ρ (.alloca ty cw count al sd :: isr) stk s)
    (h : (haveI : Who := Who.main; (allocaStep {} ρ (allocaStatic lb count) sd ty cw count al : M Val)).run o s
      = .ret l (.ok v, s')) :
    CursorL m f args o g fn lb b (ρ.push v) isr stk s' := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  obtain ⟨hin, hd'⟩ := getElem?_of_drop hd
  exact ⟨hfn, hb, { fr with pc := fr.pc + 1, env := fr.env.push v }, rfl, rfl, rfl, hd',
    reachL_fstep hR (run_fnStep_alloca hfn hb hin h)⟩

/-- A resumption run that returns `.inl v` returns `.inl (F v)` when it builds `F a` from the
same value: the map form of `fnResume` against `resumeI` (Spec/Block). -/
theorem run_resume_map {o : Orc} {x : M Unit} {y : M Val} {F : Val → CallFrame}
    {s s' : St} {l : List Event} {v : Val}
    (h : (do x; let a ← y; pure (Sum.inl a) : M (Val ⊕ Ret)).run o s = .ret l (.ok (.inl v), s')) :
    (do x; let a ← y; pure (Sum.inl (F a)) : M (CallFrame ⊕ Ret)).run o s
      = .ret l (.ok (.inl (F v)), s') := by
  have hm : (do x; let a ← y; pure (Sum.inl (F a)) : M (CallFrame ⊕ Ret))
      = Sum.map F id <$> (do x; let a ← y; pure (Sum.inl a) : M (Val ⊕ Ret)) := by
    simp only [map_bind, map_pure, Sum.map_inl]
  rw [hm, SemM.run_map, h, T.map_ret]
  rfl

/-- `run_resume_map` with two leading effects: the resumption of a tail call, which reveals the
frame (`hideFrame fn ρ false`) after giving the copies back. -/
theorem run_resume_map2 {o : Orc} {x x' : M Unit} {y : M Val} {F : Val → CallFrame}
    {s s' : St} {l : List Event} {v : Val}
    (h : (do x; x'; let a ← y; pure (Sum.inl a) : M (Val ⊕ Ret)).run o s
      = .ret l (.ok (.inl v), s')) :
    (do x; x'; let a ← y; pure (Sum.inl (F a)) : M (CallFrame ⊕ Ret)).run o s
      = .ret l (.ok (.inl (F v)), s') := by
  have hm : (do x; x'; let a ← y; pure (Sum.inl (F a)) : M (CallFrame ⊕ Ret))
      = Sum.map F id <$> (do x; x'; let a ← y; pure (Sum.inl a) : M (Val ⊕ Ret)) := by
    simp only [map_bind, map_pure, Sum.map_inl]
  rw [hm, SemM.run_map, h, T.map_ret]
  rfl

/-- **(B1) an inline call at a cursor**: a `call` whose `beginCall` returns a value `v` (an
intrinsic run in place) moves the cursor with `v` pushed (`run_fnStep_callInline`). -/
theorem cursorL_callInline {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId}
    {fn : Func} {lb : Label} {b : Block} {ρ : Env} {c : Call} {isr : List Inst}
    {stk : List CallFrame} {v : Val} {s s' : St} {l : List Event}
    (hC : CursorL m f args o g fn lb b ρ (.call c :: isr) stk s)
    (h : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s = .ret l (.ok (.inr v), s')) :
    CursorL m f args o g fn lb b (ρ.push v) isr stk s' := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  obtain ⟨hin, hd'⟩ := getElem?_of_drop hd
  exact ⟨hfn, hb, { fr with pc := fr.pc + 1, env := fr.env.push v }, rfl, rfl, rfl, hd',
    reachL_fstep hR (run_fnStep_callInline hfn hb hin h)⟩

/-- **(B2) at a cursor**: a `call` of any tail kind whose `beginCall` gives a declaration's
target reaches that declaration's environment frame, at the state the tail hide leaves
(`reachL_libCall`). -/
theorem cursorL_libCall {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId}
    {fn : Func} {lb : Label} {b : Block} {ρ : Env} {c : Call} {isr : List Inst}
    {stk : List CallFrame} {tgt : CallTarget} {d : DeclId} {dc : Decl} {s s1 s1' : St}
    {l lh : List Event}
    (hC : CursorL m f args o g fn lb b ρ (.call c :: isr) stk s)
    (hbc : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s
      = .ret l (.ok (.inl tgt), s1))
    (hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hd : tgt.code = .decl d) (hdc : m.decls[d]? = some dc) :
    ∃ susp, ReachL m f args o
      (.exec (.env {
          decl := d, args := tgt.args, argTys := tgt.argTys, attrs := dc.attrs.meet tgt.site }) (susp :: stk), s1') := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd0, hR⟩ := hC
  exact reachL_libCall hR hfn hb (getElem?_of_drop hd0).1 hbc hh hd hdc

/-- **`fnStep` at a call that leaves the frame**, of any tail kind: `beginCall` gives a target
`tgt`, the tail hide runs (`hideIf … (tailB c.tail)`), and the return attributes run to `cra`, so
the frame suspends in the call (`.inr (.inr (tgt, …))`, marked `tail := tailB c.tail`). Unlike
`run_fnStep_callDecl`, the target may be a defined function, and `retAttrs` may run. -/
theorem run_fnStep_callOut {cfg : SemCfg} {m : Module} {o : Orc} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call} {tgt : CallTarget} {cra : ParamAttrs} {s s1 s1' s2 : St}
    {l lh lr : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some (.call c))
    (hbc : (haveI : Who := Who.main; (beginCall cfg m fn fr.env c : M _)).run o s
      = .ret l (.ok (.inl tgt), s1))
    (hh : (hideIf fn fr.env (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret lr (.ok cra, s2)) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret (l ++ (lh ++ lr)) (.ok (.inr (.inr (tgt, .fn { fr with
          k := .inst, tail := tailB c.tail, site := c, calleeRet := cra, callArgs := tgt.args,
          copyCharge := c.copyCharge cfg, calleeLate := CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code }))),
        s2) := by
  letI : Who := Who.main
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind, hin]
  rw [SemM.run_bind, hbc, T.ret_bind]
  unfold hideIf tailB at hh
  cases htl : (c.tail == .tail || c.tail == .musttail)
  · simp only [htl, Bool.false_eq_true, ↓reduceIte, SemM.run_pure] at hh ⊢
    cases hh
    rw [SemM.run_bind_ok hra]
    simp [T.prepend, tailB, htl]
  · simp only [htl, ↓reduceIte] at hh ⊢
    rw [SemM.run_bind_ok hh]
    rw [SemM.run_bind_ok hra]
    simp [T.prepend, tailB, htl]

/-- **(B3) at a cursor**: a `call` of any tail kind whose tail hide runs, whose callee
(`Module.call`, the big step) returns `w`, and whose resumption (Spec/Block's `resumeI` at
`tl := tailB c.tail`, which reveals the frame again at a tail call) binds `v`, moves the cursor with
`v` pushed. It runs `run_fnStep_callOut`, `reachL_ret_of_call` and `reachL_fnResume`. -/
theorem cursorL_call {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId}
    {fn : Func} {lb : Label} {b : Block} {ρ : Env} {c : Call} {isr : List Inst}
    {stk : List CallFrame} {tgt : CallTarget} {cra : ParamAttrs} {w v : Val}
    {s s1 s1' s2 s3 s4 : St} {l1 lh l2 l3 l4 : List Event}
    (hC : CursorL m f args o g fn lb b ρ (.call c :: isr) stk s)
    (hbc : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s
      = .ret l1 (.ok (.inl tgt), s1))
    (hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret l2 (.ok cra, s2))
    (hcall : (haveI : Who := Who.main; (Module.call {} m tgt : M Ret)).run o s2
      = .ret l3 (.ok (.ret w), s3))
    (hres : (haveI : Who := Who.main; (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code)
        (tailB c.tail) (c.copyCharge {}) (.ret w) : M (Val ⊕ Ret))).run o s3 = .ret l4 (.ok (.inl v), s4)) :
    CursorL m f args o g fn lb b (ρ.push v) isr stk s4 := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  obtain ⟨hin, hd'⟩ := getElem?_of_drop hd
  have h1 := reachL_fstep_call hR (run_fnStep_callOut hfn hb hin hbc hh hra)
  have h2 := reachL_ret_of_call h1 hcall
  let fr' : FnFrame :=
    { fn := fr.fn, blk := fr.blk, pc := fr.pc + 1, env := fr.env.push v }
  refine ⟨hfn, hb, fr', rfl, rfl, rfl, hd', reachL_fnResume h2 (l := l4) ?_⟩
  letI : Who := Who.main
  unfold fnResume
  simp only [Module.func?, hfn]
  unfold resumeI at hres
  simp only [pure_bind]
  cases htl : tailB c.tail
  · simp only [htl, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    exact run_resume_map
      (F := fun w => CallFrame.fn ⟨fr.fn, fr.blk, fr.pc + 1, fr.env.push w, .inst, false, default,
        {}, [], 0, {}⟩) hres
  · simp only [htl, ↓reduceIte] at hres ⊢
    exact run_resume_map2
      (F := fun w => CallFrame.fn ⟨fr.fn, fr.blk, fr.pc + 1, fr.env.push w, .inst, false, default,
        {}, [], 0, {}⟩) hres

/-- **A cursor at a reached frame**: every reached function frame whose function and block exist
is a cursor, with the block's instructions from `pc` on still to run. With `reachL_enterFn` (a
callee's entry, `pc` 0) and `reachL_fstep` + `run_fnStep_br` (a jump), this starts a block's
walk at `b.insts`. -/
theorem cursorL_of_reachL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {fr : FnFrame}
    {fn : Func} {b : Block} {stk : List CallFrame} {s : St}
    (hR : ReachL m f args o (.exec (.fn fr) stk, s))
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b) :
    CursorL m f args o fr.fn fn fr.blk b fr.env (b.insts.drop fr.pc) stk s :=
  ⟨hfn, hb, fr, rfl, rfl, rfl, rfl, hR⟩

/-! ## Cursors at a terminator and at a callee's entry -/

/-- A block result as a frame step of `f`: a jump enters its target at `pc` 0 (`entry`), a
return returns. -/
def stepOfB (f : FnId) : (Label × Env) ⊕ Ret → StepRes
  | .inl j => .inl (entry f j)
  | .inr r => .inr (.inl r)

/-- **`fnStep` at an F4 terminator is Spec/Block's `termB`** (the walk's terminator, `instsB … ρ []`):
`br`/`condBr`/`switch` jump through `takeJump` to `entry` (`pc` 0), `ret` leaves, `unreachable`
is UB on both sides. The F4 terminators are `termL4`'s. -/
theorem fnStep_term_eq {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {fr : FnFrame}
    {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = none) (ht : Equiv.Corr.termL4 b.term = true) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)) =
      (haveI : Who := Who.main;
        blockStep (termB cfg m call fr.fn fn fr.env b.term) >>= fun x => pure (stepOfB fr.fn x)) := by
  letI : Who := Who.main
  simp only [fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hin]
  cases htm : b.term with
  | ret v => cases v <;> simp [termB, leave_eq, leaveB, stepOfB]
  | br j => simp [termB, jumpB, takeJump, stepOfB, entry]
  | condBr c t e =>
    simp only [termB, blockStep_lift_bind, bind_assoc]
    congr 1; funext x; congr 1; funext cv
    split <;> simp [jumpB, takeJump, stepOfB, entry, *]
  | switch w c dflt cases =>
    simp only [termB, blockStep_lift_bind, bind_assoc]
    congr 1; funext x; congr 1; funext cv
    cases hfind : cases.find? (·.1 == cv) <;> simp [jumpB, takeJump, stepOfB, entry]
  | unreachable => simp [termB]
  | _ => simp [htm, Equiv.Corr.termL4] at ht

/-- `fnStep_term_eq` at a run equation of the walk's terminator. -/
theorem run_fnStep_term {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {o : Orc}
    {fr : FnFrame} {fn : Func} {b : Block} {x : (Label × Env) ⊕ Ret} {s s' : St}
    {l : List Event}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = none) (ht : Equiv.Corr.termL4 b.term = true)
    (h : (haveI : Who := Who.main; (blockStep (termB cfg m call fr.fn fn fr.env b.term) : M _)).run o s
      = .ret l (.ok x, s')) :
    (haveI : Who := Who.main; (fnStep cfg m fr : M StepRes)).run o s
      = .ret l (.ok (stepOfB fr.fn x), s') := by
  letI : Who := Who.main
  rw [fnStep_term_eq (call := call) hfn hb hin ht, SemM.run_bind_ok h]
  simp [T.prepend]

/-- **(B4) a jump at a cursor**: at the end of the block (`isr = []`), an F4 terminator whose walk
run (`termB`, i.e. `instsB … ρ []`) jumps to `(lb', ρ')` gives the cursor at the start of `lb'`. -/
theorem cursorL_jump {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g : FnId}
    {fn : Func} {lb lb' : Label} {b b' : Block} {ρ ρ' : Env} {stk : List CallFrame}
    {call : CallTarget → M Ret} {s s' : St} {l : List Event}
    (hC : CursorL m f args o g fn lb b ρ [] stk s) (ht : Equiv.Corr.termL4 b.term = true)
    (h : (haveI : Who := Who.main; (blockStep (termB {} m call g fn ρ b.term) : M _)).run o s
      = .ret l (.ok (.inl (lb', ρ')), s'))
    (hb' : fn.blocks[lb']? = some b') :
    CursorL m f args o g fn lb' b' ρ' b'.insts stk s' := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  have hin : b.insts[fr.pc]? = none :=
    List.getElem?_eq_none (List.drop_eq_nil_iff.mp hd)
  exact ⟨hfn, hb', { fn := fr.fn, blk := lb', pc := 0, env := ρ' }, rfl, rfl, rfl, rfl,
    reachL_fstep hR (run_fnStep_term hfn hb hin ht h)⟩

/-- **(B4) the callee's entry at a cursor**: a call of any tail kind of a defined function `g'`
(the tail hide runs, its `retAttrs` run, then `enterFn` gives `ρ'`) reaches `g'`'s entry cursor:
block 0, `ρ'`, the whole block to run, above the suspended caller. -/
theorem cursorL_enter {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {g g' : FnId}
    {fn fn' : Func} {lb : Label} {b b' : Block} {ρ ρ' : Env} {c : Call} {isr : List Inst}
    {stk : List CallFrame} {tgt : CallTarget} {cra : ParamAttrs} {s s1 s1' s2 s3 : St}
    {l1 lh l2 l3 : List Event}
    (hC : CursorL m f args o g fn lb b ρ (.call c :: isr) stk s)
    (hbc : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s
      = .ret l1 (.ok (.inl tgt), s1))
    (hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret l2 (.ok cra, s2))
    (hc : tgt.code = .fn g') (hg : m.funcs[g']? = some fn') (hb' : fn'.blocks[0]? = some b')
    (he : (haveI : Who := Who.main; (enterFn {} m g' tgt.args tgt.site : M Env)).run o s2
      = .ret l3 (.ok ρ', s3)) :
    ∃ susp, CursorL m f args o g' fn' 0 b' ρ' b'.insts (susp :: stk) s3 := by
  obtain ⟨hfn, hb, fr, rfl, rfl, rfl, hd, hR⟩ := hC
  have h1 := reachL_fstep_call hR (run_fnStep_callOut hfn hb (getElem?_of_drop hd).1 hbc hh hra)
  refine ⟨_, hg, hb', { fn := g', blk := 0, pc := 0, env := ρ' }, rfl, rfl, rfl, rfl,
    reachL_init h1 (l := l3) ?_⟩
  letI : Who := Who.main
  obtain ⟨code, vs, tys, site⟩ := tgt
  simp only at hc; subst hc
  show (init {} m ⟨.fn g', vs, tys, site⟩ : M CallFrame).run o s2 = _
  rw [init_eq, SemM.run_bind_ok he]
  simp [T.prepend]

/-! ## Rule 6: the stack extension's `Live` premise -/

/-- A toy frame semantics: a frame `n` ends with `n`, and a result `r` resumed into the
suspended frame `fr` ends it with `fr + r`. -/
def toyF : FrameSem Option Unit Nat Nat where
  init _ := some 0
  fstep n := some (.inr (.inl n))
  resume fr r := some (.inr (fr + r))

/-- Instance: at a live configuration, extending the stack by `[5]` commutes with the step
(`mstep_app`'s premise is met, and its conclusion computes). -/
theorem toy_app_live :
    mstep toyF (appSt [5] (.exec 0 [] : MState Unit Nat Nat))
      = appK [5] <$> mstep toyF (.exec 0 []) ∧
    mstep toyF (appSt [5] (.exec 0 [] : MState Unit Nat Nat)) = some (.inl (.ret 0 [5])) :=
  ⟨mstep_app toyF [5] _ trivial, rfl⟩

/-- Mutation: at the halting configuration `.ret 1 []` (not `Live`), the extended stack resumes
the frame `5` instead of ending, so `mstep_app` fails without `Live`. -/
theorem toy_app_halt :
    mstep toyF (appSt [5] (.ret 1 [] : MState Unit Nat Nat))
      ≠ appK [5] <$> mstep toyF (.ret 1 []) := by
  simp [appSt, appK, mstep, retK, toyF]

end Equiv.Whole.LibOkExactReach

import LLVM2Lean
import LLVM2Lean.IR.Sem.RunSimp
import LLVM2Lean.IR.Spec.Run
import Equiv.Obs
open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Sim.L
variable [Who] {α β : Type} {P P' : St → Prop} {Q Q' : α → St → Prop} {x : M α}

/-- **A quiet total run**: from a state of `P`, every run of `x` returns at once, emitting no
event, raising no outcome, in a state of `Q a`. `TST` with the event list pinned to `[]`. -/
def QT (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  ∀ o s, P s → ∃ a s', x.run o s = .ret [] (.ok a, s') ∧ Q a s'

theorem QT.pure (a : α) (h : ∀ s, P s → Q a s) : QT P (pure a : M α) Q :=
  fun _ s hs => ⟨a, s, rfl, h s hs⟩

theorem QT.bind {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop} (hx : QT P x R)
    (hf : ∀ a, QT (R a) (f a) Q) : QT P (x >>= f) Q := by
  intro o s hs
  obtain ⟨a, s₁, h₁, hr⟩ := hx o s hs
  rw [run_bind_ret h₁]
  exact hf a o s₁ hr

theorem QT.conseq (h : QT P x Q) (hp : ∀ s, P' s → P s) (hq : ∀ a s, Q a s → Q' a s) :
    QT P' x Q' := fun o s hs =>
  let ⟨a, s', hr, hq'⟩ := h o s (hp s hs); ⟨a, s', hr, hq a s' hq'⟩

theorem QT.pre (h : QT P x Q) (hp : ∀ s, P' s → P s) : QT P' x Q := h.conseq hp fun _ _ h => h
theorem QT.post (h : QT P x Q) (hq : ∀ a s, Q a s → Q' a s) : QT P x Q' :=
  h.conseq (fun _ h => h) hq

theorem QT.pure_pre {φ : Prop} (h : φ → QT P x Q) : QT (fun s => φ ∧ P s) x Q :=
  fun o s ⟨hφ, hs⟩ => h hφ o s hs

theorem QT.false (h : ∀ s, P s → False) : QT P x Q := fun _ s hs => (h s hs).elim

theorem QT.modify {f : St → St} {Q : Unit → St → Prop} (h : ∀ s, P s → Q () (f s)) :
    QT P (modify f : M Unit) Q :=
  fun _ s hs => ⟨(), f s, rfl, h s hs⟩

theorem QT.chooseInt : QT P (chooseInt : M Nat)
    (fun _ s => ∃ s₀, P s₀ ∧ s = HasTicks.bump s₀ .int) :=
  fun _ s hs => ⟨_, _, rfl, s, hs, rfl⟩

theorem QT.liftMem {f : Mem → Except Outcome (α × Mem)}
    (h : ∀ s, P s → match f s.mem with | .ok (a, m) => Q a (s.setMem m) | .error _ => False) :
    QT P (IR.liftMem f) Q := fun o s hs => by
  have := h s hs
  revert this
  cases hf : f s.mem with
  | error e => exact False.elim
  | ok p =>
    obtain ⟨a, mm⟩ := p
    intro hq
    refine ⟨a, s.setMem mm, ?_, hq⟩
    rw [run_liftMem, hf]

theorem QT.forIn_list {γ : Type} {xs : List γ} {b : β} {f : γ → β → M (ForInStep β)}
    (I : β → St → Prop) (hf : ∀ x ∈ xs, ∀ b, QT (I b) (f x b) (fun r s => I r.value s)) :
    QT (I b) (forIn xs b f) I := by
  induction xs generalizing b with
  | nil => exact QT.pure b fun _ h => h
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (hf x (List.mem_cons_self ..) b).bind fun r => ?_
    cases r with
    | done b' => exact QT.pure b' fun _ h => h
    | yield b' => exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))

theorem QT.forIn_prefix {γ : Type} {f : γ → β → M (ForInStep β)} (I : List γ → β → St → Prop)
    (hf : ∀ pre x b, QT (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), QT (I pre b) (forIn xs b f) (I (pre ++ xs))
  | [], pre, b => by
    rw [List.forIn_nil, List.append_nil]; exact QT.pure b fun _ h => h
  | x :: xs, pre, b => by
    rw [List.forIn_cons]
    refine (hf pre x b).bind fun r => ?_
    cases r with
    | done b' => exact QT.false fun _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine ((QT.forIn_prefix I hf xs (pre ++ [x]) b').pre fun s ⟨b'', h, hs⟩ => ?_).post
        fun _ _ h => by simpa using h
      cases h; exact hs

theorem QT.allocCode {J : St → Prop} {u : Nat → Bool} (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (ha : ∀ s c i p mm, J s → s.mem.allocFunc c (u i) = .ok (p, mm) → J (s.setMem mm))
    (n : Nat) : QT J (IR.allocCode n u) (fun ps s => ps.size = n ∧ J s) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (QT.forIn_prefix (fun pre ps s => ps.size = pre.length ∧ J s) (fun pre x ps => ?_) _ []
    #[]).pre (fun s h => ⟨rfl, h⟩) |>.bind fun ps =>
      QT.pure ps fun s ⟨h1, h2⟩ => ⟨by simpa [Std.Legacy.Range.size] using h1, h2⟩
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem
    (P := fun s => ∃ s₀, (ps.size = pre.length ∧ J s₀) ∧ s = HasTicks.bump s₀ .int)
    (Q := fun p s => ps.size = pre.length ∧ J s) fun s hs => ?_).bind fun p => ?_
  · obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c (u x) Bool.false
    rw [h]
    exact ⟨h1, ha _ c x p mm (hb _ _ h2) h⟩
  · exact QT.pure _ fun s ⟨h1, h2⟩ => ⟨_, rfl, by simp [h1], h2⟩

/-- **A module without global variables or kernels initialises quietly**: no event, no outcome,
at every oracle, keeping an assertion that oracle choices, memory updates and the address table
keep (as `TST.initModule_of_globals`, with the events pinned to `[]`). -/
theorem QT.initModule_of_globals {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {I : St → Prop}
    (hb : ∀ s k, I s → I (HasTicks.bump s k)) (hm : ∀ s mm, I s → I (s.setMem mm))
    (ha : ∀ s a, I s → I (s.setAddrs a)) : QT I (IR.initModule m) (fun _ => I) := by
  unfold IR.initModule
  rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
  dsimp only
  rw [hg]
  simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
  rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
  have hc : ∀ s c u p mm, I s → s.mem.allocFunc c u = .ok (p, mm) → I (s.setMem mm) :=
    fun s _ _ _ mm h _ => hm s mm h
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun funcs =>
    QT.pure_pre fun _ => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun decls =>
    QT.pure_pre fun _ => ?_
  refine QT.bind (R := fun _ => I) ?_ fun bl => ?_
  · refine QT.forIn_list (fun _ => I) fun x _ b => ?_
    refine (QT.forIn_list (fun _ => I) fun l _ b' => ?_).bind fun r => QT.pure _ fun s h => h
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun _ => I) fun s hs => ?_).bind fun p => QT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact hm _ _ (hb _ _ h₀)
  exact (QT.modify (Q := fun _ => I) fun s hs => ha s _ hs).bind fun _ =>
    QT.pure (Q := fun _ => I) () fun _ h => h



theorem run_enterFn {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args site = true)
    {o : Orc} {s : St} (ha : s.active.reverse.dropWhile (· != f) = []) (hr : FrameRoom cfg f s.mem) :
    (enterFn cfg m f args site).run o s =
      .ret [] (.ok args.toArray, enterSt cfg f (fn.attrs.meet site) s) := by
  have hun : (fn.attrs.meet site).unchecked = none := by
    simp only [entryOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok; exact hok.1.1.1.2
  rw [enterFn_eq hf hok]
  unfold enterActive pushAct
  simp only [hun, bind_assoc]
  rw [run_bind_ret (run_get o s)]
  simp only [ha, List.forIn_nil, pure_bind]
  rw [run_bind_ret (run_modify _ o s), run_bind_ret (run_access_actMark _ o _),
    run_bind_ret (run_modify _ o _)]
  have hr' : FrameRoom cfg f (((s.setActive (f :: s.active)).setActs
      ((fn.attrs.meet site).act (s.setActive (f :: s.active)).mem.blocks.size ::
        (s.setActive (f :: s.active)).acts)).mem) := hr
  rw [run_pushFrameB_pure hr']
  rfl

theorem run_runBM_ret {α : Type} {body : Label × Env → BMl α} {j : Label × Env} {o : Orc} {s s' : St}
    {l : List Event} {r : α} (h : (blockStep (body j)).run o s = .ret l (.ok (.inr r), s')) :
    (runBM body j).run o s = .ret l (.ok r, s') := by
  rw [runBM_unfold, SemM.run_bind, h]
  simp only [T.ret_bind, kont_inr, SemM.run_pure, T.prepend_ret, List.append_nil]

theorem run_runBM_jump {α : Type} {body : Label × Env → BMl α} {j j' : Label × Env} {o : Orc}
    {s s' : St} {l : List Event}
    (h : (blockStep (body j)).run o s = .ret l (.ok (.inl j'), s')) :
    (runBM body j).run o s = T.prepend l ((runBM body j').run o s') := by
  rw [runBM_unfold, SemM.run_bind, h]
  simp only [T.ret_bind, kont_inl]





/-- A block that jumps quietly: one `runBM` iteration, no event, the state unchanged. -/
theorem run_runBM_fnjump {body : Label × Env → BMl Ret} {j : Label × Env} {l : Label} {a : Env}
    {o : Orc} {s : St} (h : body j = jump l a) :
    (runBM body j).run o s = (runBM body (l, a)).run o s := by
  rw [run_runBM_jump (j' := (l, a)) (s' := s) (l := []) (by rw [h, blockStep_jump]; rfl)]
  cases (runBM body (l, a)).run o s <;> rfl

/-- **A `call` instruction** to a defined function, not `tail`: `beginCall` resolves the target
quietly (`hb`), the callee runs (`hc`, with its events `l`), `resumeI` binds its value `v` (`hr`),
then the rest of the block. -/
theorem run_blockStep_call {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {lb : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {tgt : CallTarget}
    {cra : ParamAttrs} {r : Ret} {v : Val} {o : Orc} {s s₁ s₂ : St} {l : List Event}
    (hb : (beginCall cfg m fn ρ c : M _).run o s = .ret [] (.ok (.inl tgt), s))
    (htl : (c.tail == .tail || c.tail == .musttail) = false)
    (hra : (CallTarget.retAttrs m tgt : M _).run o s = .ret [] (.ok cra, s))
    (hc : (call tgt).run o s = .ret l (.ok r, s₁))
    (hr : (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code) false
      (c.copyCharge cfg) r).run o s₁ = .ret [] (.ok (.inl v), s₂)) :
    (blockStep (stepI cfg m call f fn lb ρ k (.call c))).run o s =
      T.prepend l ((blockStep (k v)).run o s₂) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨code, vs, tys, site⟩ := tgt
  simp only at htl
  simp only [stepI, blockStep_lift_bind, htl, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [blockStep_lift_bind]
  rw [run_bind_ret hra, SemM.run_bind, hc]
  simp only [T.ret_bind]
  rw [SemM.run_bind, hr]
  simp only [T.ret_bind, T.prepend_nil]

/-- **Leaving a function with a value**, on the fast path: not variadic, not `noreturn`, no
parameter end to run, no outer claim, a frame to pop. `hc` excludes v0.3.1's `retCaptured` refusal
(`Spec/Block.lean:909-920`): a `ret` of a pointer rooted in an argument whose `captures` restricts
it, already the recorded difference D-0030 (the pointer returned through `captures(none)`). -/
theorem run_leaveU_ret {fn : Func} {ρ : Env} {v : Val} {o : Orc} {s : St} {m' : Mem}
    (hva : fn.ty.varargs = false) (hnr : fn.attrs.noreturn = false)
    (hx : exitParams true false (ρ[·]?) fn.paramAttrs 0 = (pure () : M Unit))
    (hw : (fn.outerWhy? ρ v).isSome = false) (hc : (capRestr fn.paramAttrs && v.argRooted) = false)
    (hp : s.mem.popFrame = .ok m') :
    (leaveU fn ρ (.ret v)).run o s =
      .ret [] (.ok (), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  have hn : (fn.retAttrs.noalias && v.nonNullPtr) = false := by
    rw [Func.outerWhy?_isSome, Bool.or_eq_false_iff] at hw; exact hw.2
  rw [leaveU_ret_eq fn ρ v hva]
  simp only [hnr, Bool.false_eq_true, ↓reduceIte, hx, hw, hc, hn, pure_bind, popFrame_mem, bind_assoc]
  rw [run_bind_ret (by rw [run_memWrite, hp])]
  rw [run_bind_ret (run_modify _ o _)]
  rfl

/-- **A `ret` terminator** whose operand (with the return attributes' checks) evaluates quietly to
`v`, then the fast-path exit: the block's step stops with `ret v`. -/
theorem run_blockStep_ret {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {ρ : Env} {op : Opd} {v : Val} {o : Orc} {s s₁ s₂ : St}
    (he : (do checkAttrs s!"return value of @{fn.name}" fn.retAttrs (← op.eval ρ) : M Val).run o s =
      .ret [] (.ok v, s₁))
    (hl : (leaveU fn ρ (.ret v)).run o s₁ = .ret [] (.ok (), s₂)) :
    (blockStep (termB cfg m call f fn ρ (.ret (some op)))).run o s =
      .ret [] (.ok (.inr (.ret v)), s₂) := by
  simp only [termB, leaveB, blockStep_lift_bind, blockStep_pure]
  rw [run_bind_ret he, run_bind_ret hl]
  rfl




/-- The run through initialisation, the call, the exit processing. -/
theorem runAt_of_call {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {l₁ l₂ : List Event} {s₁ s₂ : St} {v : Val}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret l₁ (.ok (), s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m ⟨.fn f, args, [], {}⟩).run o s₁ = .ret l₂ (.ok (.ret v), s₂))
    (hh : s₂.atexit.handlers = []) :
    runAt cfg m f args o =
      .ret (l₁ ++ l₂) (.ok (.ret v), s₂.setAtexit { s₂.atexit with exiting := true }) := by
  haveI : Who := Who.main
  unfold runAt IR.run
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [runM_call_rootStack, bind_assoc, SemM.run_bind, hc]
  simp only [T.ret_bind]
  rw [SemM.run_bind, runM_rootStack_ret cfg m v o hh]
  simp only [T.ret_bind, SemM.run_pure, T.prepend_ret, List.append_nil]


/-- The block at a label the function has: `fnBody` is that block's body. -/
theorem fnBody_of {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) (ρ : Env) :
    fnBody cfg m call f fn (l, ρ) = blockB cfg m call f fn l b ρ := by
  simp only [fnBody, Func.block?, hb]
  simp only [liftM, monadLift, MonadLift.monadLift, ExceptT.lift_pure, pure_bind]

/-- The block at a label the function has, as its instructions then its terminator. -/
theorem fnBody_insts {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) (ρ : Env) :
    fnBody cfg m call f fn (l, ρ) = instsB cfg m call f fn l b.term ρ b.insts :=
  fnBody_of hb ρ

/-- A block with no instruction left is its terminator. -/
theorem instsB_nil {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} {l : Label} {t : Term} (ρ : Env) :
    instsB cfg m call f fn l t ρ [] = termB cfg m call f fn ρ t := rfl

/-- **The call of a defined function**, run: entering it quietly (`run_enterFn`), then its
blocks from the entry block 0. -/
theorem run_call_fn {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args {} = true)
    {o : Orc} {s : St} (ha : s.active.reverse.dropWhile (· != f) = []) (hr : FrameRoom cfg f s.mem) :
    (Module.call cfg m ⟨.fn f, args, tys, {}⟩).run o s =
      (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, args.toArray)).run o
        (enterSt cfg f (fn.attrs.meet {}) s) := by
  rw [Module.call_fn cfg m hf, run_bind_ret (run_enterFn hf hok ha hr)]

/-- `ObsL` of a run that returned `v` after events in scope. -/
theorem ObsL_of_ret {r : FVM.T Event (Except Outcome Ret × St)} {l : List Event} {v : Val} {s : St}
    {o : Equiv.Out} (hr : r = .ret l (.ok (.ret v), s)) (he : Equiv.L.events l = (o, none)) :
    Equiv.ObsL r = .fin o (.ret v) := by
  subst hr; simp only [Equiv.ObsL, he, Equiv.L.finish]

omit [Who] in
/-- No argument with plain attributes is refused by `siteDeadRefusal?` (v0.3.1
`Sem/Frame.lean:1284`) when the callee's declared parameters are plain too, whatever the
`unwinds`/`builtin` flags: no call-site `dead_on_*` extent, and no `dead_on_*` parameter. -/
theorem siteDeadRefusal_plain (u b : Bool) {ps : List ParamAttrs} (hp : ps.all (· == {}) = true) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true →
      siteDeadRefusal? u b ps i args = none
  | _, [], _ => rfl
  | i, ⟨t, op, a⟩ :: as, hs => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    have hpi : ps.getD i {} = {} := by
      simp only [List.getD_eq_getElem?_getD]
      cases hi : ps[i]? with
      | none => rfl
      | some x =>
        have := List.all_eq_true.1 hp x (List.mem_of_getElem? hi)
        simpa [beq_iff_eq] using this
    rw [siteDeadRefusal?]
    simp only [hpi]
    have h1 : ((({} : ParamAttrs).byval.isNone && (!deadCovered {} {} false ||
        (!deadCovered {} {} true && u))) = true) = False := by
      simp [deadCovered, ParamAttrs.deadExtent]
    have h2 : (((({} : ParamAttrs).deadOnReturn || ({} : ParamAttrs).deadOnUnwind) && b) = true)
        = False := by simp [ParamAttrs.deadOnReturn, ParamAttrs.deadOnUnwind]
    simp only [h1, h2, ↓reduceIte]
    exact siteDeadRefusal_plain u b hp (i + 1) as hs

end Equiv.Sim.L

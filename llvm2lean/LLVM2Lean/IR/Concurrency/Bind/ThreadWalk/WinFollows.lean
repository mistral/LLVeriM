import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Win
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlAtexit
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.ViewsAll

/-!
# `winAuto`'s `Follows`, `Births.Follows` and their invariant `WinInv`

`winAuto_follows_apart` (the armed-children route) from `WinInv` (`WinInv`: shapes of the controls,
well-formed controls with well-formed stacks, or the start frame's exit or a call of no function
(`CtlWfE`), the address table resolving function addresses, the root's exit handlers empty, no
rooted activation or window, and the closure condition), with `WinSigs` (no `byval` parameter;
`winSigs_of` gives it in the fragment), `NoRootKeep` (no move roots an activation or a window,
`noRoot_keep`, `ThreadWalk/Mark.lean`) and the module conditions `m.spawns`, `m.rootsNoParam`,
`m.SumFrag`, `m.entryBlocks`. The per-kind signatures (`Bind/ThreadWalk/Views{Acc,Ctl,Lib}.lean`)
give every move's views; `sig_exitFrame` adds the start frame's exit processing, which `CtlWf`
leaves out. `ctl_exec'` sharpens `ctl_exec` (a suspended call is of a definition or a declaration, a
`ret` returns a value), proved from `fnStep_ctlK`'s walk. `ctl_init_addrs'` is `ctl_init_addrs`
through `constEval_addrs` (`ctl_init_addrs`'s hypothesis `hev` does not hold).

`winAuto_followsB` (the one-thread-per-function route, births `winBirths`) from the same invariant
under `OneThreadFns` (which gives `RootApart`, `oneThread_rootApart`): with `once`, at the root,
the given routines' create sites are behind the frame of the root's creating function `fc`
(`GivenOk`, `PastFrom`, through `SiteFrom`: a site at or after a point of `fc`'s CFG), so a create
site is passed once (`not_siteFrom_past`: a site is on no cycle, `onCycle_of_reach`, and is its
routine's only one, `site_unique`). That frame is `f₀`'s bottom frame, or, when `f₀` is not `fc`
(the start link's start function, which calls `main`), the frame directly above it, which `f₀`'s
one call of `fc` makes once (`BelowFc`, `CallFrom`, `call_once`: the call is on no cycle of `f₀`
and no other function calls `fc`, `Module.OnceVia`). The given
children are the thread's earlier ones (`GivenFresh`), so the child a spawn gives is the one it
starts (`giveOf_cons`); a move's spawn views are its end's (`SpawnLink`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LLVM2Lean.IR.ThreadWalk

local macro "ysteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

/-! ## A function frame's step, sharpened: a suspended call is not of an intrinsic, a `ret`
returns a value -/

section Exec
variable {pick : Pick} {m : Module}

theorem beginCall_tgt' {w : Who} (fn : Func) (ρ : Env) (c : Call) :
    Yields (beginCall (H := GMem pick) {} m fn ρ c) fun r => ∀ t, r = .inl t →
      (∀ g, c.callee = .defined g → t.code = .fn g) ∧ (∀ d, c.callee = .external d → t.code = .decl d) ∧
      (∀ x, c.callee ≠ .intrinsic x) := by
  cases hc : c.callee with
  | intrinsic x =>
    exact (beginCall_intrinsic {} m fn ρ hc).mono fun _ ⟨v, h⟩ t ht => by subst h; cases ht
  | defined g =>
    exact (beginCall_defined {} m fn ρ hc).mono fun _ ⟨t', h, h'⟩ t ht => by
      subst h; cases ht
      exact ⟨fun g' hg => (by cases hg; exact h'), fun _ hd => (by cases hd), fun _ hx => by cases hx⟩
  | external d =>
    exact (beginCall_external fn ρ hc).mono fun _ ⟨t', h, h'⟩ t ht => by
      subst h; cases ht
      exact ⟨fun _ hg => (by cases hg), fun d' hd => (by cases hd; exact h'), fun _ hx => by cases hx⟩
  | indirect p =>
    exact fun _ _ _ _ _ _ _ _ => ⟨fun _ hg => (by cases hg), fun _ hd => (by cases hd), fun _ hx => by cases hx⟩

/-- `FnCtlK`, sharpened. -/
def FnCtlK' (b : Block) (fr : FnFrame) : StepRes → Prop
  | .inl (.fn f') => f'.fn = fr.fn ∧
      ((∃ i, b.insts[fr.pc]? = some i ∧ f'.blk = fr.blk ∧ f'.pc = fr.pc + 1) ∨
        (b.insts[fr.pc]? = none ∧ f'.pc = 0 ∧ ∃ j ∈ b.term.jumps, f'.blk = j.target))
  | .inr (.inl r) => b.insts[fr.pc]? = none ∧ ((∃ o, b.term = .ret o) ∨ ∃ e, b.term = .resume e) ∧
      ∀ o, b.term = .ret o → ∃ v, r = .ret v
  | .inr (.inr (t, .fn fr')) => fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc ∧
      ∃ c, (b.insts[fr.pc]? = some (.call c) ∨ (b.insts[fr.pc]? = none ∧ ∃ n u, b.term = .invoke c n u)) ∧
        (∀ g, c.callee = .defined g → t.code = .fn g) ∧ (∀ d, c.callee = .external d → t.code = .decl d) ∧
        (∀ x, c.callee ≠ .intrinsic x)
  | _ => False

theorem fnStep_ctlK' {w : Who} (fr : FnFrame) :
    Yields (fnStep (H := GMem pick) {} m fr) fun r => ∃ fn b, m.funcs[fr.fn]? = some fn ∧
      fn.blocks[fr.blk]? = some b ∧ FnCtlK' b fr r := by
  unfold fnStep
  refine Yields.bind (func?_yields m fr.fn) fun fn hf => ?_
  refine Yields.bind (block?_yields fn fr.blk) fun b hb => ?_
  refine Yields.mono (P := FnCtlK' b fr) ?_ fun r hr => ⟨fn, b, hf, hb, hr⟩
  split
  · rename_i c hc
    refine Yields.bind (beginCall_tgt' fn _ c) fun r hr => ?_
    rcases r with tgt | v
    · obtain ⟨h1, h2, h3⟩ := hr tgt rfl
      try dsimp only
      ysteps
      all_goals exact ⟨rfl, rfl, rfl, c, .inl hc, h1, h2, h3⟩
    · exact Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · rename_i hc
    exact Yields.bind_any fun _ => Yields.pure' ⟨rfl, .inl ⟨_, hc, rfl, rfl⟩⟩
  · rename_i i hnc _ hi
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.pure' ⟨rfl, .inl ⟨i, hi, rfl, rfl⟩⟩
  · rename_i hn
    have hj : ∀ j ∈ b.term.jumps, ∀ ρ v p,
        Yields (takeJump (H := GMem pick) fn fr ρ v p j >>= fun x => pure (.inl x)) (FnCtlK' b fr) :=
      fun j hj ρ v p => Yields.bind (takeJump_ctl fn fr ρ v p j) fun _ ⟨f', h, h1, h2, h3⟩ =>
        Yields.pure' (h ▸ ⟨h1, .inr ⟨hn, h3, j, hj, h2⟩⟩)
    have hret : ∀ ρ r, ((∃ o, b.term = .ret o) ∨ ∃ e, b.term = .resume e) →
        (∀ o, b.term = .ret o → ∃ v, r = .ret v) →
        Yields (leave (H := GMem pick) fn ρ r) (FnCtlK' b fr) :=
      fun ρ r ht hv => (leave_ret fn ρ r).mono fun _ h => by subst h; exact ⟨hn, ht, hv⟩
    split
    · rename_i j ht; exact hj j (by simp [ht, Term.jumps]) _ _ _
    · rename_i c t e ht
      refine Yields.bind_any fun _ => Yields.bind_any fun _ => ?_
      split
      · exact hj t (by simp [ht, Term.jumps]) _ _ _
      · exact hj e (by simp [ht, Term.jumps]) _ _ _
    · rename_i w c dflt cases ht
      refine Yields.bind_any fun _ => Yields.bind_any fun cv => ?_
      refine hj _ ?_ _ _ _
      rw [ht]; simp only [Term.jumps]
      cases hfd : cases.find? (·.1 == cv) with
      | none => simp
      | some p =>
        simp only [Option.map_some, Option.getD_some]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hfd, rfl⟩)
    · rename_i ht; exact hret _ _ (.inl ⟨_, ht⟩) fun _ _ => ⟨_, rfl⟩
    · rename_i o ht
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ (.inl ⟨_, ht⟩) fun _ _ => ⟨_, rfl⟩
    · exact Yields.throw'
    · rename_i e ht
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => hret _ _ (.inr ⟨_, ht⟩)
        fun o ho => by rw [ht] at ho; cases ho
    · rename_i a targets ht
      refine Yields.bind_any fun _ => Yields.bind_any fun p => ?_
      split
      · refine Yields.bind_any fun _ => ?_
        try dsimp only
        split
        · split
          · exact Yields.throw'
          · split
            · rename_i j hfind
              exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
            · exact Yields.throw'
        · exact Yields.throw'
      · refine Yields.bind_any fun _ => ?_
        split
        · exact Yields.throw'
        · refine Yields.bind_any fun _ => ?_
          try dsimp only
          split
          · split
            · exact Yields.throw'
            · split
              · rename_i j hfind
                exact hj j (by rw [ht]; exact List.mem_of_find?_eq_some hfind) _ _ _
              · exact Yields.throw'
          · exact Yields.throw'
        · exact Yields.throw'
        · exact Yields.throw'
      · exact Yields.throw'
    · rename_i c normal unwind ht
      refine Yields.bind (beginCall_tgt' fn _ c) fun r hr => ?_
      rcases r with tgt | v
      · obtain ⟨h1, h2, h3⟩ := hr tgt rfl
        try dsimp only
        ysteps
        all_goals exact ⟨rfl, rfl, rfl, c, .inr ⟨hn, normal, unwind, ht⟩, h1, h2, h3⟩
      · exact hj normal (by simp [ht, Term.jumps]) _ _ _

theorem mstep_exec_ctlK' {w : Who} (fr : FnFrame) (st : List CallFrame) :
    Yields (mstep (sem (H := GMem pick) {} m) (.exec (.fn fr) st)) fun y =>
      ∃ r, (∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ FnCtlK' b fr r) ∧
        y = execK st r := by
  rw [mstep_exec]
  exact Yields.map (fnStep_ctlK' fr) fun r hr => ⟨r, hr, rfl⟩

end Exec

/-- `FnNextC`, sharpened: a suspended call is of a defined function or a declaration (not an
intrinsic), a `ret` terminator returns a value. -/
def FnNextC' {pick : Pick} (m : Module) (fr : FnFrame) (st : List CallFrame) : NxC pick → Prop :=
  fun nx =>
  (∃ fr', nx = .cont (.mach (.exec (.fn fr') st)) ∧ PcNext m fr fr') ∨
  (∃ ct fr' c, nx = .cont (.mach (.call ct (.fn fr' :: st))) ∧ fr'.fn = fr.fn ∧ fr'.blk = fr.blk ∧
    fr'.pc = fr.pc ∧ CallAt m fr c ∧
    (∀ g, c.callee = .defined g → ct.code = .fn g) ∧
    (∀ d, c.callee = .external d → ct.code = .decl d) ∧ (∀ x, c.callee ≠ .intrinsic x)) ∨
  (∃ r, nx = .cont (.mach (.ret r st)) ∧ ((∃ o, TermAt m fr (.ret o) ∧ ∃ v, r = .ret v) ∨
    ∃ e, TermAt m fr (.resume e)))

section Kinds2
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

theorem ctl_exec' {fr : FnFrame} (hsp : m.spawns = true) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ (FnNextC' m fr st) :=
  stepCtlN_mach hsp rfl (fun _ => mstep_exec_ctlK' fr st) fun nx h => by
    rcases h with ⟨s', rfl, r, ⟨fn, b, hf, hb, hr⟩, hx⟩ | ⟨r', _, _, r, -, hx⟩
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩)
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2⟩ := hr
        refine .inl ⟨f', rfl, h1, fn, b, hf, hb, ?_⟩
        rcases h2 with ⟨i, hi, h3, h4⟩ | ⟨hn, h3, j, hj, h4⟩
        · exact .inl ⟨h3, h4, (List.getElem?_eq_some_iff.mp hi).1⟩
        · refine .inr ⟨h3, ?_⟩
          simp only [Func.succs, hb, Option.map_some, Option.getD_some, List.mem_map]
          exact ⟨j, hj, h4.symm⟩
      · exact hr.elim
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨hn, ht, hv⟩ := hr
        refine .inr (.inr ⟨r', rfl, ?_⟩)
        rcases ht with ⟨o, ht⟩ | ⟨e, ht⟩
        · exact .inl ⟨o, ⟨fn, b, hf, hb, hn, ht⟩, hv o ht⟩
        · exact .inr ⟨e, fn, b, hf, hb, hn, ht⟩
      · simp only [execK, Sum.inl.injEq] at hx; subst hx
        obtain ⟨h1, h2, h3, c, hc, h4, h5, h6⟩ := hr
        refine .inr (.inl ⟨t, f', c, rfl, h1, h2, h3, ?_, h4, h5, h6⟩)
        rcases hc with hc | ⟨hn, n, u, ht⟩
        · exact .inl ⟨fn, b, hf, hb, hc⟩
        · exact .inr ⟨n, u, fn, b, hf, hb, hn, ht⟩
      · exact hr.elim
    · rcases r with (f' | e) | (r' | ⟨t, f' | e⟩) <;> simp [execK] at hx

/-- **The start frame's exit processing never steps** (`ctl_exitMain`'s proof, its claim `False`). -/
theorem ctl_exitMain' {e : EnvFrame} (hsp : m.spawns = true) (he : e.exit = some .main) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun _ => False := by
  refine stepCtlN_of hsp ?_
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  letI : Who := Who.ofTid i
  refine rets_tstepT_mach (P := fun _ => False) hn ?_ (fun _ h => h) (fun _ h => h)
  show Rets _ (execK st <$> envStep (H := GMem pick) {} m e)
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
  unfold envStep
  simp only [he]
  unfold exitStep
  rets_steps

end Kinds2

/-! ## Views `winAuto` reads -/

/-- **A view `winAuto` reads**: a window entry or a spawn. -/
def LView.winRel : LView → Bool
  | .winIn _ _ | .spawn _ => true
  | _ => false

/-- **No view `winAuto` reads.** -/
def QuietV (vs : List LView) : Prop := ∀ v ∈ vs, v.winRel = false

section Reading
variable {m : Module} {f₀ : FnId} {once : Bool}

theorem winAutoV_reads_quiet {q : WinQ} {vs : List LView} (h : QuietV vs) :
    (winAutoV m f₀ once).Reads q vs q := by
  induction vs with
  | nil => exact .nil _
  | cons v vs ih =>
    refine .cons ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hv := h v List.mem_cons_self
    cases v <;> simp_all [LView.winRel, winAutoV, winStepV]

theorem quietV_sublist {vs ws : List LView} (h : QuietV vs) (hs : List.Sublist ws vs) : QuietV ws :=
  fun v hv => h v (hs.subset hv)

/-- **Every sublist of a quiet signature, or of one view `winAuto` steps over, is read.** -/
def Steppable (m : Module) (f₀ : FnId) (once : Bool) (q : WinQ) (vs : List LView) : Prop :=
  ∀ ws, List.Sublist ws vs → ∃ q', (winAutoV m f₀ once).Reads q ws q'

theorem steppable_quiet {q : WinQ} {vs : List LView} (h : QuietV vs) : Steppable m f₀ once q vs :=
  fun ws hs => ⟨q, winAutoV_reads_quiet (quietV_sublist h hs)⟩

theorem steppable_single {q q' : WinQ} {v : LView} (h : winStepV m f₀ once q v q') :
    Steppable m f₀ once q [v] := by
  intro ws hs
  have hl := hs.length_le
  rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩
  · exact ⟨q, .nil _⟩
  · have hw := hs.subset (List.mem_singleton_self w)
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨q', .cons h (.nil _)⟩
  · simp at hl

end Reading

theorem movSig_filter_sublist {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (l : List (Ev Event BAcc)) (p : Ev Event BAcc → Bool) :
    List.Sublist (movSig sm race obs (l.filter p)) (movSig sm race obs l) := by
  unfold movSig movLabs
  exact ((((List.filter_sublist (l := l)).map Prod.snd).filterMap _).map _).filter _

/-! ## CFG reachability, create sites -/

/-- **Label `l` is reachable in `fn`'s CFG from the labels `S`** (through `Func.succs`). -/
inductive Reach (fn : Func) (S : List Label) : Label → Prop
  | base {l : Label} : l ∈ S → Reach fn S l
  | step {a b : Label} : Reach fn S a → b ∈ fn.succs a → Reach fn S b

/-- A walk from `S` through the labels `w` to `x`. -/
def WalkFrom (fn : Func) : List Label → List Label → Label → Prop
  | S, [], x => x ∈ S
  | S, a :: w, x => a ∈ S ∧ WalkFrom fn (fn.succs a) w x

section Walks
variable {fn : Func}

theorem walk_mono {S T w : List Label} {x : Label} (h : WalkFrom fn S w x) (hST : ∀ y ∈ S, y ∈ T) :
    WalkFrom fn T w x := by
  cases w with
  | nil => exact hST _ h
  | cons a w => exact ⟨hST _ h.1, h.2⟩

theorem walk_snoc : ∀ {S w : List Label} {a b : Label}, WalkFrom fn S w a → b ∈ fn.succs a →
    WalkFrom fn S (w ++ [a]) b
  | _, [], _, _, h, hb => ⟨h, hb⟩
  | _, _ :: _, _, _, h, hb => ⟨h.1, walk_snoc h.2 hb⟩

theorem walk_of_reach {S : List Label} {x : Label} (h : Reach fn S x) : ∃ w, WalkFrom fn S w x := by
  induction h with
  | base h => exact ⟨[], h⟩
  | step _ hb ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, walk_snoc hw hb⟩

theorem walk_drop : ∀ {S w₂ : List Label} {y : Label} {w₃ : List Label} {x : Label},
    WalkFrom fn S (w₂ ++ y :: w₃) x → WalkFrom fn (fn.succs y) w₃ x
  | _, [], _, _, _, h => h.2
  | _, _ :: _, _, _, _, h => walk_drop h.2

theorem walk_cut : ∀ {S w₁ : List Label} {y : Label} {w₂ w₃ : List Label} {x : Label},
    WalkFrom fn S (w₁ ++ y :: (w₂ ++ y :: w₃)) x → WalkFrom fn S (w₁ ++ y :: w₃) x
  | _, [], _, _, _, _, h => ⟨h.1, walk_drop h.2⟩
  | _, _ :: _, _, _, _, _, h => ⟨h.1, walk_cut h.2⟩

theorem succs_valid {a b : Label} (h : b ∈ fn.succs a) : a < fn.blocks.size := by
  unfold Func.succs at h
  cases hb : fn.blocks[a]? with
  | none => simp [hb] at h
  | some bk => exact (Array.getElem?_eq_some_iff.mp hb).1

theorem walk_valid : ∀ {S w : List Label} {x : Label}, WalkFrom fn S w x → ∀ a ∈ w, a < fn.blocks.size
  | _, [], _, _, _, ha => by cases ha
  | _, c :: w, _, h, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · cases w with
        | nil => exact succs_valid h.2
        | cons d w => exact succs_valid h.2.1
      · exact walk_valid h.2 a ha

theorem dup_split : ∀ {w : List Label}, ¬ w.Nodup → ∃ w₁ y w₂ w₃, w = w₁ ++ y :: (w₂ ++ y :: w₃)
  | [], h => absurd List.nodup_nil h
  | a :: w, h => by
    by_cases ha : a ∈ w
    · obtain ⟨w₂, w₃, rfl⟩ := List.append_of_mem ha
      exact ⟨[], a, w₂, w₃, rfl⟩
    · have hw : ¬ w.Nodup := fun hw => h (List.nodup_cons.mpr ⟨ha, hw⟩)
      obtain ⟨w₁, y, w₂, w₃, rfl⟩ := dup_split hw
      exact ⟨a :: w₁, y, w₂, w₃, rfl⟩

theorem walk_nodup {S : List Label} {x : Label} (n : Nat) : ∀ (w : List Label), w.length ≤ n →
    WalkFrom fn S w x → ∃ w', w'.Nodup ∧ WalkFrom fn S w' x := by
  induction n with
  | zero =>
    intro w hl hw
    cases w with
    | nil => exact ⟨[], List.nodup_nil, hw⟩
    | cons _ _ => simp at hl
  | succ n ih =>
    intro w hl hw
    by_cases hnd : w.Nodup
    · exact ⟨w, hnd, hw⟩
    · obtain ⟨w₁, y, w₂, w₃, rfl⟩ := dup_split hnd
      exact ih _ (by simp only [List.length_append, List.length_cons] at hl ⊢; omega) (walk_cut hw)

theorem nodup_len_le : ∀ {N : Nat} {w : List Nat}, w.Nodup → (∀ a ∈ w, a < N) → w.length ≤ N
  | 0, [], _, _ => Nat.le_refl _
  | 0, a :: _, _, h => absurd (h a List.mem_cons_self) (Nat.not_lt_zero _)
  | N + 1, w, hnd, h => by
    by_cases hN : N ∈ w
    · have h1 := List.length_erase_of_mem hN
      have h2 : (w.erase N).length ≤ N := nodup_len_le (hnd.erase N) fun a ha => by
        have ha' := (hnd.mem_erase_iff).mp ha
        have := h a ha'.2
        omega
      have h3 : 0 < w.length := List.length_pos_of_mem hN
      omega
    · have : w.length ≤ N := nodup_len_le hnd fun a ha => by
        have := h a ha
        have hne : a ≠ N := fun e => hN (e ▸ ha)
        omega
      omega

theorem reachN_of_mem : ∀ {n : Nat} {S : List Label} {x : Label}, x ∈ S → x ∈ fn.reachN n S
  | 0, _, _, h => h
  | n + 1, _, _, h => reachN_of_mem (n := n) (List.mem_append_left _ h)

theorem reachN_of_walk : ∀ {n : Nat} {S w : List Label} {x : Label}, w.length ≤ n →
    WalkFrom fn S w x → x ∈ fn.reachN n S
  | 0, _, [], _, _, h => h
  | 0, _, _ :: _, _, hl, _ => by simp at hl
  | _ + 1, _, [], _, _, h => reachN_of_mem h
  | n + 1, S, a :: w, x, hl, h => by
      show x ∈ fn.reachN n (S ++ _)
      refine reachN_of_walk (n := n) (by simp only [List.length_cons] at hl; omega)
        (walk_mono h.2 fun y hy => ?_)
      by_cases hyS : y ∈ S
      · exact List.mem_append_left _ hyS
      · exact List.mem_append_right _
          (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a, h.1, hy⟩, by simpa using hyS⟩)

/-- **A block reachable from its own successors is on a cycle** (`Func.onCycle`'s bounded search
finds it: a shortest walk visits distinct blocks). -/
theorem onCycle_of_reach {l : Label} (h : Reach fn (fn.succs l) l) : fn.onCycle l = true := by
  obtain ⟨w, hw⟩ := walk_of_reach h
  obtain ⟨w', hnd, hw'⟩ := walk_nodup w.length w (Nat.le_refl _) hw
  have hlen := nodup_len_le hnd (walk_valid hw')
  unfold Func.onCycle
  simpa using reachN_of_walk hlen hw'

end Walks

section Lists
variable {α β : Type}

theorem sublist_flatMap_of_mem' {G : α → List β} : ∀ {L : List α} {x : α}, x ∈ L → List.Sublist (G x) (L.flatMap G)
  | _ :: _, _, List.Mem.head _ => List.sublist_append_left _ _
  | _ :: _, _, List.Mem.tail _ h => (sublist_flatMap_of_mem' h).trans (List.sublist_append_right _ _)

theorem pair_sublist_flatMap {G : α → List β} : ∀ {L : List α} {i j : Nat} (hi : i < j)
    (hj : j < L.length) {a b : β}, a ∈ G (L[i]'(by omega)) → b ∈ G L[j] → List.Sublist [a, b] (L.flatMap G)
  | c :: L, 0, j + 1, _, hj, a, b, ha, hb => by
    have hj' : j < L.length := by simpa using hj
    have hb' : b ∈ L.flatMap G := List.mem_flatMap.mpr ⟨L[j]'hj', List.getElem_mem _, hb⟩
    exact List.Sublist.append (List.singleton_sublist.mpr ha) (List.singleton_sublist.mpr hb')
  | c :: L, i + 1, j + 1, hi, hj, a, b, ha, hb =>
    (pair_sublist_flatMap (L := L) (i := i) (j := j) (by omega) (by simpa using hj) ha hb).trans
      (List.sublist_append_right _ _)

theorem pair_sublist_filterMap {F : α → Option β} : ∀ {L : List α} {i j : Nat} (hi : i < j)
    (hj : j < L.length) {a b : β}, F (L[i]'(by omega)) = some a → F L[j] = some b →
    List.Sublist [a, b] (L.filterMap F)
  | c :: L, 0, j + 1, _, hj, a, b, ha, hb => by
    have hj' : j < L.length := by simpa using hj
    have hb' : b ∈ L.filterMap F := List.mem_filterMap.mpr ⟨L[j]'hj', List.getElem_mem _, hb⟩
    simp only [List.getElem_cons_zero] at ha
    rw [List.filterMap_cons, ha]
    exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr hb')
  | c :: L, i + 1, j + 1, hi, hj, a, b, ha, hb => by
    have := pair_sublist_filterMap (L := L) (i := i) (j := j) (by omega) (by simpa using hj) ha hb
    rw [List.filterMap_cons]
    split
    · exact this
    · exact this.cons _

end Lists

section Sites
variable {m : Module} {f₀ : FnId}

/-- In the fragment, a create site is a `call` instruction. -/
theorem siteAt_frag (hfr : m.SumFrag = true) {fn : Func} {f : FnId} {l : Label} {b : Block}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) {i : Nat} {h : FnId}
    (hs : siteAt m b i = some h) :
    ∃ (hi : i < b.insts.length) (c : Call), b.insts[i] = .call c ∧ m.createdFn? c = some h := by
  have ht := (frag_blk hfr hf hb).1
  unfold siteAt at hs
  by_cases hi : i < b.insts.length
  · simp only [hi, ↓reduceDIte] at hs
    generalize hx : b.insts[i] = x at hs
    cases x <;> first | exact ⟨hi, _, hx, hs⟩ | simp at hs
  · simp only [hi, ↓reduceDIte] at hs
    generalize hx : b.term = t at hs ht
    cases t <;> simp_all [Term.inFrag]

/-- **Each start routine has one create site** (`startRoutines` has no duplicate). -/
theorem site_unique (hfr : m.SumFrag = true) (hnd : m.startRoutines.Nodup) {fn : Func}
    (hf : m.funcs[f₀]? = some fn) {l₁ l₂ : Label} {b₁ b₂ : Block} {i₁ i₂ : Nat} {h : FnId}
    (hb₁ : fn.blocks[l₁]? = some b₁) (hb₂ : fn.blocks[l₂]? = some b₂)
    (hs₁ : siteAt m b₁ i₁ = some h) (hs₂ : siteAt m b₂ i₂ = some h) : l₁ = l₂ ∧ i₁ = i₂ := by
  have hno : ¬ List.Sublist [h, h] ((m.fnCalls f₀).filterMap m.createdFn?) := fun hs => by
    have hf0 : f₀ < m.funcs.size := (Array.getElem?_eq_some_iff.mp hf).1
    have h1 := List.Sublist.trans hs (sublist_flatMap_of_mem'
      (G := fun g => (m.fnCalls g).filterMap m.createdFn?) (List.mem_range.mpr hf0))
    have h2 := hnd.sublist h1
    simp at h2
  have hG : (m.fnCalls f₀).filterMap m.createdFn? =
      fn.blocks.toList.flatMap fun b => b.calls.filterMap m.createdFn? := by
    simp only [Module.fnCalls, hf, List.filterMap_flatMap]
  rw [hG] at hno
  obtain ⟨hi₁, c₁, hc₁, hcr₁⟩ := siteAt_frag hfr hf hb₁ hs₁
  obtain ⟨hi₂, c₂, hc₂, hcr₂⟩ := siteAt_frag hfr hf hb₂ hs₂
  obtain ⟨hl₁, hbe₁⟩ := Array.getElem?_eq_some_iff.mp hb₁
  obtain ⟨hl₂, hbe₂⟩ := Array.getElem?_eq_some_iff.mp hb₂
  have hmem : ∀ (b : Block) i (hi : i < b.insts.length) c, b.insts[i] = .call c →
      m.createdFn? c = some h → h ∈ b.calls.filterMap m.createdFn? := by
    intro b i hi c hc hcr
    refine List.mem_filterMap.mpr ⟨c, ?_, hcr⟩
    unfold Block.calls
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, List.getElem_mem hi, by rw [hc]⟩)
  have hpair : ∀ (b : Block) i j (hij : i < j) (hj : j < b.insts.length) c c',
      b.insts[i] = .call c → b.insts[j] = .call c' → m.createdFn? c = some h →
      m.createdFn? c' = some h → List.Sublist [h, h] (b.calls.filterMap m.createdFn?) := by
    intro b i j hij hj c c' hc hc' hcr hcr'
    unfold Block.calls
    rw [List.filterMap_append, List.filterMap_filterMap]
    refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
    exact pair_sublist_filterMap hij hj (by rw [hc]; exact hcr) (by rw [hc']; exact hcr')
  have hin : ∀ (b : Block) (l : Label), fn.blocks[l]? = some b →
      List.Sublist (b.calls.filterMap m.createdFn?)
        (fn.blocks.toList.flatMap fun b => b.calls.filterMap m.createdFn?) := by
    intro b l hb
    obtain ⟨hl, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
    exact sublist_flatMap_of_mem' (G := fun b => b.calls.filterMap m.createdFn?) (L := fn.blocks.toList)
      (x := b) (by rw [← hbe]; exact Array.getElem_mem_toList hl)
  rcases Nat.lt_trichotomy l₁ l₂ with hl | rfl | hl
  · exact absurd (pair_sublist_flatMap (L := fn.blocks.toList) hl (by simpa using hl₂)
      (by simpa [hbe₁] using hmem b₁ i₁ hi₁ c₁ hc₁ hcr₁)
      (by simpa [hbe₂] using hmem b₂ i₂ hi₂ c₂ hc₂ hcr₂)) hno
  · rw [hb₁] at hb₂
    cases hb₂
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact absurd ((hpair b₁ i₁ i₂ hi hi₂ c₁ c₂ hc₁ hc₂ hcr₁ hcr₂).trans (hin b₁ l₁ hb₁)) hno
    · rfl
    · exact absurd ((hpair b₁ i₂ i₁ hi hi₁ c₂ c₁ hc₂ hc₁ hcr₂ hcr₁).trans (hin b₁ l₁ hb₁)) hno
  · exact absurd (pair_sublist_flatMap (L := fn.blocks.toList) hl (by simpa using hl₁)
      (by simpa [hbe₂] using hmem b₂ i₂ hi₂ c₂ hc₂ hcr₂)
      (by simpa [hbe₁] using hmem b₁ i₁ hi₁ c₁ hc₁ hcr₁)) hno

/-- **A create site of `s` in `f₀` lies at or after point (`blk`, `pc`)** of `f₀`'s CFG: at an
index of `blk` not before `pc`, or in a block reachable from `blk`'s successors. -/
def SiteFrom (m : Module) (f₀ s : FnId) (blk : Label) (pc : Nat) : Prop :=
  ∃ fn l b i, m.funcs[f₀]? = some fn ∧ fn.blocks[l]? = some b ∧ siteAt m b i = some s ∧
    ((l = blk ∧ pc ≤ i) ∨ Reach fn (fn.succs blk) l)

theorem siteFrom_le {s : FnId} {blk : Label} {pc d : Nat} (h : SiteFrom m f₀ s blk (pc + d)) :
    SiteFrom m f₀ s blk pc := by
  obtain ⟨fn, l, b, i, h1, h2, h3, h4 | h4⟩ := h
  · exact ⟨fn, l, b, i, h1, h2, h3, .inl ⟨h4.1, by omega⟩⟩
  · exact ⟨fn, l, b, i, h1, h2, h3, .inr h4⟩

theorem reach_trans {fn : Func} {S : List Label} {a l : Label} (ha : Reach fn S a)
    (h : Reach fn (fn.succs a) l) : Reach fn S l := by
  induction h with
  | base hb => exact .step ha hb
  | step _ hb ih => exact .step ih hb

/-- **A step of `f₀`'s frame leaves no site behind it that lay ahead.** -/
theorem siteFrom_pcNext {s : FnId} {fr fr' : FnFrame} (hf : fr.fn = f₀) (hpc : PcNext m fr fr')
    (h : SiteFrom m f₀ s fr'.blk fr'.pc) : SiteFrom m f₀ s fr.blk fr.pc := by
  obtain ⟨-, fn, bk, hfn, hbk, ⟨hb, hp, -⟩ | ⟨-, hsucc⟩⟩ := hpc
  · rw [hb, hp] at h; exact siteFrom_le h
  · rw [hf] at hfn
    obtain ⟨fn', l, b, i, h1, h2, h3, h4 | h4⟩ := h
    · rw [hfn] at h1; cases h1
      exact ⟨fn, l, b, i, hfn, h2, h3, .inr (h4.1 ▸ .base hsucc)⟩
    · rw [hfn] at h1; cases h1
      exact ⟨fn, l, b, i, hfn, h2, h3, .inr (reach_trans (.base hsucc) h4)⟩

/-- **The create call at `f₀`'s frame's point is a site of its routine at that point.** -/
theorem siteFrom_here {fr : FnFrame} {c : Call} {h : FnId} (hf : fr.fn = f₀)
    (hi : InstAt m fr (.call c)) (hc : m.createdFn? c = some h) : SiteFrom m f₀ h fr.blk fr.pc := by
  obtain ⟨fn, bk, hfn, hbk, hi⟩ := hi
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨fn, fr.blk, bk, fr.pc, hf ▸ hfn, hbk, ?_, .inl ⟨rfl, Nat.le_refl _⟩⟩
  unfold siteAt
  simp only [hlt, ↓reduceDIte, hget]
  exact hc

/-- **Past its create call, `f₀`'s frame has its routine's only site behind it**: the site is on no
CFG cycle (`createsAcyclic`) and is the routine's only one (`startRoutines` has no duplicate). -/
theorem not_siteFrom_past (hfr : m.SumFrag = true) (hnd : m.startRoutines.Nodup)
    (hac : m.createsAcyclic f₀ = true) {fr : FnFrame} {c : Call} {h : FnId} (hf : fr.fn = f₀)
    (hi : InstAt m fr (.call c)) (hc : m.createdFn? c = some h) :
    ¬ SiteFrom m f₀ h fr.blk (fr.pc + 1) := by
  intro hs
  obtain ⟨fn, bk, hfn, hbk, hi'⟩ := hi
  have hsa0 : siteAt m bk fr.pc = some h := by
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi'
    unfold siteAt
    simp only [hlt, ↓reduceDIte, hget]
    exact hc
  rw [hf] at hfn
  obtain ⟨fn', l, b, i, hf', hb, hsa, hpos⟩ := hs
  rw [hfn] at hf'; cases hf'
  obtain ⟨rfl, rfl⟩ := site_unique hfr hnd hfn hb hbk hsa hsa0
  rcases hpos with ⟨-, hle⟩ | hr
  · omega
  · have hcyc := onCycle_of_reach hr
    have hcr : m.isCreate c = true := by
      unfold Module.createdFn? at hc
      split at hc
      · assumption
      · cases hc
    have hcm : c ∈ bk.calls := by
      unfold Block.calls
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hi', rfl⟩)
    have hlt : fr.blk < fn.blocks.size := (Array.getElem?_eq_some_iff.mp hbk).1
    unfold Module.createsAcyclic at hac
    simp only [hfn, List.all_eq_true] at hac
    have := hac fr.blk (List.mem_range.mpr hlt)
    rw [hbk] at this
    have hall : (bk.calls.all fun c => !m.isCreate c) = false := by
      rw [List.all_eq_false]; exact ⟨c, hcm, by simp [hcr]⟩
    simp [hall, hcyc] at this


/-- **A call of `g` in `f₀` lies at or after point (`blk`, `pc`)** of `f₀`'s CFG
(`Block.calleeAt`): at an index of `blk` not before `pc`, or in a block reachable from `blk`'s
successors. -/
def CallFrom (m : Module) (f₀ g : FnId) (blk : Label) (pc : Nat) : Prop :=
  ∃ fn l b i, m.funcs[f₀]? = some fn ∧ fn.blocks[l]? = some b ∧ b.calleeAt i = some g ∧
    ((l = blk ∧ pc ≤ i) ∨ Reach fn (fn.succs blk) l)

theorem callFrom_le {g : FnId} {blk : Label} {pc d : Nat} (h : CallFrom m f₀ g blk (pc + d)) :
    CallFrom m f₀ g blk pc := by
  obtain ⟨fn, l, b, i, h1, h2, h3, h4 | h4⟩ := h
  · exact ⟨fn, l, b, i, h1, h2, h3, .inl ⟨h4.1, by omega⟩⟩
  · exact ⟨fn, l, b, i, h1, h2, h3, .inr h4⟩

/-- **A step of `f₀`'s frame leaves no call behind it that lay ahead.** -/
theorem callFrom_pcNext {g : FnId} {fr fr' : FnFrame} (hf : fr.fn = f₀) (hpc : PcNext m fr fr')
    (h : CallFrom m f₀ g fr'.blk fr'.pc) : CallFrom m f₀ g fr.blk fr.pc := by
  obtain ⟨-, fn, bk, hfn, hbk, ⟨hb, hp, -⟩ | ⟨-, hsucc⟩⟩ := hpc
  · rw [hb, hp] at h; exact callFrom_le h
  · rw [hf] at hfn
    obtain ⟨fn', l, b, i, h1, h2, h3, h4 | h4⟩ := h
    · rw [hfn] at h1; cases h1
      exact ⟨fn, l, b, i, hfn, h2, h3, .inr (h4.1 ▸ .base hsucc)⟩
    · rw [hfn] at h1; cases h1
      exact ⟨fn, l, b, i, hfn, h2, h3, .inr (reach_trans (.base hsucc) h4)⟩

/-- **The call of `g` at a frame's point** is a point that calls `g` (`Block.calleeAt`). -/
theorem calleeAt_of_inst {fr : FnFrame} {c : Call} {g : FnId} (hi : InstAt m fr (.call c))
    (hc : c.callee = .defined g) :
    ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧ bk.calleeAt fr.pc = some g := by
  obtain ⟨fn, bk, hfn, hbk, hi⟩ := hi
  exact ⟨fn, bk, hfn, hbk, by simp [Block.calleeAt, hi, Call.defined?, hc]⟩

/-- **The call of `g` at `f₀`'s frame's point is a call of `g` at that point.** -/
theorem callFrom_here {fr : FnFrame} {c : Call} {g : FnId} (hf : fr.fn = f₀)
    (hi : InstAt m fr (.call c)) (hc : c.callee = .defined g) : CallFrom m f₀ g fr.blk fr.pc := by
  obtain ⟨fn, bk, hfn, hbk, hca⟩ := calleeAt_of_inst hi hc
  exact ⟨fn, fr.blk, bk, fr.pc, hf ▸ hfn, hbk, hca, .inl ⟨rfl, Nat.le_refl _⟩⟩

/-- **A point that calls `g` is in the body's points that call it** (`Func.callPoints`). -/
theorem mem_callPoints {fn : Func} {g : FnId} {l : Label} {b : Block} {i : Nat}
    (hb : fn.blocks[l]? = some b) (hc : b.calleeAt i = some g) : (l, i) ∈ fn.callPoints g := by
  have hl : l < fn.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hi : i < b.insts.length + 1 := by
    unfold Block.calleeAt at hc
    split at hc
    · rename_i c hic; have := (List.getElem?_eq_some_iff.mp hic).1; omega
    · rename_i hic; have := (List.getElem?_eq_some_iff.mp hic).1; omega
    · split at hc
      · omega
      · cases hc
  simp only [Func.callPoints, List.mem_flatMap, List.mem_range]
  refine ⟨l, hl, ?_⟩
  rw [hb]
  exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [hc]⟩, rfl⟩

/-- **A point that calls `g` is a call of its block**, so `g` is a direct callee of the
function. -/
theorem calleeAt_callees {f g : FnId} {fn : Func} {l : Label} {b : Block} {i : Nat}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) (hc : b.calleeAt i = some g) :
    g ∈ m.directCallees f := by
  have hbm : b ∈ fn.blocks.toList := by
    obtain ⟨hl, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [← hbe]; exact Array.getElem_mem_toList hl
  have hcm : ∃ c ∈ b.calls, c.defined? = some g := by
    unfold Block.calleeAt at hc
    split at hc
    · rename_i c hic
      refine ⟨c, ?_, hc⟩
      unfold Block.calls
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hic, rfl⟩)
    · cases hc
    · split at hc
      · split at hc
        · rename_i c _ _ ht
          refine ⟨c, ?_, hc⟩
          unfold Block.calls
          rw [ht]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · cases hc
      · cases hc
  obtain ⟨c, hcb, hcd⟩ := hcm
  simp only [Module.directCallees, Module.fnCalls, hf, List.mem_filterMap, List.mem_flatMap]
  exact ⟨c, ⟨b, hbm, hcb⟩, hcd⟩

/-- **No call of `f₀` in `f₀`** (`Module.notCalled`). -/
theorem not_callFrom_self (h : m.notCalled f₀ = true) {blk : Label} {pc : Nat} :
    ¬ CallFrom m f₀ f₀ blk pc := by
  rintro ⟨fn, l, b, i, hf, hb, hc, -⟩
  have hmem := calleeAt_callees hf hb hc
  have hlt : f₀ < m.funcs.size := (Array.getElem?_eq_some_iff.mp hf).1
  simp only [Module.notCalled, List.all_eq_true, List.mem_range] at h
  have := h f₀ hlt
  simp [hmem] at this

/-- **A call of the function `f₀` reaches once** is of `f₀`'s frame, at its one call of it, on
no CFG cycle: so the frame, once past it, has no call of it ahead (`Module.OnceVia`). -/
theorem call_once {fc : FnId} (hnc : m.notCalled f₀ = true) (ho : m.OnceVia f₀ fc = true)
    {fr : FnFrame} {c : Call} (hi : InstAt m fr (.call c)) (hc : c.callee = .defined fc) :
    fr.fn = f₀ ∧ CallFrom m f₀ fc fr.blk fr.pc ∧ ¬ CallFrom m f₀ fc fr.blk (fr.pc + 1) := by
  obtain ⟨fn, bk, hfn, hbk, hca⟩ := calleeAt_of_inst hi hc
  have hmem := calleeAt_callees hfn hbk hca
  have hlt : fr.fn < m.funcs.size := (Array.getElem?_eq_some_iff.mp hfn).1
  by_cases he : f₀ = fc
  · subst he
    simp only [Module.notCalled, List.all_eq_true, List.mem_range] at hnc
    have := hnc fr.fn hlt
    simp [hmem] at this
  · simp only [Module.OnceVia, Bool.or_eq_true, beq_iff_eq, he, false_or, Bool.and_eq_true,
      List.all_eq_true, List.mem_range] at ho
    obtain ⟨hon, hcl⟩ := ho
    have hf0 : fr.fn = f₀ := by
      rcases hcl fr.fn hlt with h' | h'
      · simpa using h'
      · simp [hmem] at h'
    refine ⟨hf0, callFrom_here hf0 hi hc, ?_⟩
    rw [hf0] at hfn
    rw [hfn] at hon
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, Bool.not_eq_true'] at hon
    obtain ⟨hone, hacyc⟩ := hon
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hone
    have hpt : (fr.blk, fr.pc) ∈ fn.callPoints fc := mem_callPoints hbk hca
    rintro ⟨fn', l, b, i, hf', hb, hcb, hpos⟩
    rw [hfn] at hf'; cases hf'
    have hli : (l, i) ∈ fn.callPoints fc := mem_callPoints hb hcb
    rw [hp, List.mem_singleton] at hpt hli
    rw [← hpt] at hli
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hli
    rcases hpos with ⟨-, hle⟩ | hr
    · omega
    · have hcyc := onCycle_of_reach hr
      have := hacyc (fr.blk, fr.pc) (by rw [hp, ← hpt]; exact List.mem_singleton_self _)
      simp [hcyc] at this

end Sites

section Past
variable {pick : Pick} {m : Module} {f₀ fc : FnId} {gv : List (Nat × FnId)}

/-- **The stack below the creating function `fc`'s frame**: `f₀`'s frame alone (environment frames
aside), past its call of `fc` (`Module.OnceVia`). -/
def BelowFc (m : Module) (f₀ fc : FnId) : List CallFrame → Prop
  | [] => False
  | .env _ :: rest => BelowFc m f₀ fc rest
  | .fn fr :: rest => framesFns rest = [] ∧ fr.fn = f₀ ∧ ¬ CallFrom m f₀ fc fr.blk (fr.pc + 1)

/-- **The function frames of a stack, past the gv routines' sites** (`d`: the top frame's own
point counts as passed, a return or a spawn above it done): a frame of the creating function `fc`
past the gv routines' create sites; the bottom frame `f₀`'s, past its call of `fc` once a routine
is gv; the frames above it of other functions (`Module.notCalled`), `fc`'s directly above it
(`BelowFc`). With `fc = f₀` (an entry function that creates), the bottom frame is `fc`'s and no
other frame is. -/
def PastFrom (m : Module) (f₀ fc : FnId) (gv : List (Nat × FnId)) : List CallFrame → Nat → Prop
  | [], _ => True
  | .env _ :: rest, d => PastFrom m f₀ fc gv rest d
  | .fn fr :: rest, d =>
    (fr.fn = fc → ∀ x ∈ gv, ¬ SiteFrom m fc x.2 fr.blk (fr.pc + d)) ∧
    if framesFns rest = [] then fr.fn = f₀ ∧ (gv ≠ [] → ¬ CallFrom m f₀ fc fr.blk (fr.pc + d))
    else fr.fn ≠ f₀ ∧ (fr.fn = fc → BelowFc m f₀ fc rest) ∧ PastFrom m f₀ fc gv rest 1

/-- **The `once` clause on a control**, for the root's creating function `m.creatorOf f₀`
(`PastFrom`): its stack past the gv routines' create sites; a pending call of `f₀` only at the
bottom, before any routine is gv; a pending call of the creating function, other than `f₀`, from
`f₀`'s frame at its one call of it, before any routine is gv. -/
def GivenOk (m : Module) (f₀ : FnId) (gv : List (Nat × FnId)) : TCtlG (GMem pick) → Prop
  | .mach (.call ct st) => if framesFns st = [] then gv = [] ∧ codeFn? ct.code = some f₀
      else PastFrom m f₀ (m.creatorOf f₀) gv st 0 ∧ codeFn? ct.code ≠ some f₀ ∧
        (codeFn? ct.code = some (m.creatorOf f₀) → gv = [] ∧ BelowFc m f₀ (m.creatorOf f₀) st)
  | .mach (.exec (.fn fr) st) => PastFrom m f₀ (m.creatorOf f₀) gv (.fn fr :: st) 0
  | .mach (.exec (.env _) st) => PastFrom m f₀ (m.creatorOf f₀) gv st 0
  | .mach (.ret _ st) => PastFrom m f₀ (m.creatorOf f₀) gv st 1
  | .answer _ _ st => PastFrom m f₀ (m.creatorOf f₀) gv st 1
  | _ => True

theorem pastFrom_nil : ∀ {L : List CallFrame} {d : Nat}, framesFns L = [] → PastFrom m f₀ fc gv L d
  | [], _, _ => trivial
  | .env _ :: rest, _, h => pastFrom_nil (L := rest) h
  | .fn _ :: _, _, h => by simp [framesFns] at h

theorem pastFrom_one : ∀ {L : List CallFrame}, PastFrom m f₀ fc gv L 0 → PastFrom m f₀ fc gv L 1
  | [], h => h
  | .env _ :: rest, h => pastFrom_one (L := rest) h
  | .fn fr :: rest, h => by
    simp only [PastFrom] at h ⊢
    refine ⟨fun hf x hx hs => h.1 hf x hx (siteFrom_le hs), ?_⟩
    by_cases hr : framesFns rest = []
    · simp only [hr, ↓reduceIte, Nat.add_zero] at h ⊢
      exact ⟨h.2.1, fun hg hc => h.2.2 hg (callFrom_le hc)⟩
    · simp only [hr, ↓reduceIte] at h ⊢
      exact h.2

/-- **Below `fc`'s frame, with `fc` not `f₀`, the stack is past** for any gv: `f₀`'s frame, past
its call of `fc`, is no frame of `fc`. -/
theorem pastFrom_of_belowFc (hne : f₀ ≠ fc) :
    ∀ {L : List CallFrame}, BelowFc m f₀ fc L → PastFrom m f₀ fc gv L 1
  | [], h => h.elim
  | .env _ :: rest, h => pastFrom_of_belowFc hne (L := rest) h
  | .fn fr :: rest, h => by
    obtain ⟨hr, hf, hc⟩ := h
    simp only [PastFrom, hr, ↓reduceIte]
    exact ⟨fun e => absurd (hf.symm.trans e) hne, hf, fun _ => hc⟩

theorem givenOk_start {st : List CallFrame} {fr : FnFrame} (hst : framesFns st = [])
    (hf : fr.fn = f₀) : GivenOk (pick := pick) m f₀ [] (.mach (.exec (.fn fr) st)) := by
  simp only [GivenOk, PastFrom, hst, ↓reduceIte]
  exact ⟨fun _ x hx => (by cases hx), hf, fun h => absurd rfl h⟩

theorem givenOk_enter {ct : CallTarget} {st : List CallFrame} {g : FnId} {fr : FnFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.call ct st))) (hg : ct.code = .fn g)
    (hfr : fr.fn = g) : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr) st)) := by
  simp only [GivenOk] at h ⊢
  by_cases hst : framesFns st = []
  · simp only [hst, ↓reduceIte] at h
    obtain ⟨rfl, hc⟩ := h
    simp only [hg, codeFn?, Option.some.injEq] at hc
    simp only [PastFrom, hst, ↓reduceIte]
    exact ⟨fun _ x hx => (by cases hx), hfr.trans hc, fun h => absurd rfl h⟩
  · simp only [hst, ↓reduceIte] at h
    obtain ⟨hp, hc0, hcf⟩ := h
    have hgf : g ≠ f₀ := fun e => hc0 (by rw [hg, e]; rfl)
    have hcf' : fr.fn = m.creatorOf f₀ → gv = [] ∧ BelowFc m f₀ (m.creatorOf f₀) st :=
      fun e => hcf (by rw [hg, ← hfr, e]; rfl)
    simp only [PastFrom, hst, ↓reduceIte]
    refine ⟨fun e x hx => (by rw [(hcf' e).1] at hx; cases hx), fun e => hgf (hfr.symm.trans e),
      fun e => (hcf' e).2, pastFrom_one hp⟩

theorem givenOk_decl {ct : CallTarget} {st : List CallFrame} {d : DeclId} {e : EnvFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.call ct st))) (hd : ct.code = .decl d) :
    GivenOk (pick := pick) m f₀ gv (.mach (.exec (.env e) st)) := by
  simp only [GivenOk] at h ⊢
  by_cases hst : framesFns st = []
  · simp only [hst, ↓reduceIte, hd, codeFn?] at h
    cases h.2
  · simp only [hst, ↓reduceIte] at h
    exact h.1

theorem givenOk_resume {r : Ret} {st : List CallFrame} {fr fr' : FnFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.ret r (.fn fr :: st)))) (hk : fr.k = .inst)
    (hfn : fr'.fn = fr.fn)
    (hres : (fr.k = .inst ∧ fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1) ∨
      (∃ n u, fr.k = .invoke n u ∧ fr'.blk = n.target ∧ fr'.pc = 0)) :
    GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr') st)) := by
  have hpos : fr'.blk = fr.blk ∧ fr'.pc = fr.pc + 1 := by
    rcases hres with ⟨-, h1, h2⟩ | ⟨n, u, h1, -, -⟩
    · exact ⟨h1, h2⟩
    · rw [hk] at h1; cases h1
  simp only [GivenOk, PastFrom] at h ⊢
  rw [hpos.1, hpos.2, hfn]
  exact h

theorem givenOk_next {st : List CallFrame} {fr fr' : FnFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr) st))) (hpc : PcNext m fr fr') :
    GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr') st)) := by
  simp only [GivenOk, PastFrom] at h ⊢
  rw [hpc.1]
  refine ⟨fun hf x hx hs => h.1 hf x hx (siteFrom_pcNext hf hpc (by simpa using hs)), ?_⟩
  by_cases hst : framesFns st = []
  · simp only [hst, ↓reduceIte, Nat.add_zero] at h ⊢
    exact ⟨h.2.1, fun hg hc => h.2.2 hg (callFrom_pcNext h.2.1 hpc hc)⟩
  · simp only [hst, ↓reduceIte] at h ⊢
    exact h.2

theorem givenOk_call {st : List CallFrame} {fr fr' : FnFrame} {ct : CallTarget}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr) st))) (h1 : fr'.fn = fr.fn)
    (h2 : fr'.blk = fr.blk) (h3 : fr'.pc = fr.pc) (hcf : codeFn? ct.code ≠ some f₀)
    (hfc : codeFn? ct.code = some (m.creatorOf f₀) → fr.fn = f₀ ∧
      CallFrom m f₀ (m.creatorOf f₀) fr.blk fr.pc ∧
      ¬ CallFrom m f₀ (m.creatorOf f₀) fr.blk (fr.pc + 1)) :
    GivenOk (pick := pick) m f₀ gv (.mach (.call ct (.fn fr' :: st))) := by
  have hne : framesFns (.fn fr' :: st) ≠ [] := by simp [framesFns]
  simp only [GivenOk, hne, ↓reduceIte]
  simp only [GivenOk] at h
  have hp : PastFrom m f₀ (m.creatorOf f₀) gv (.fn fr' :: st) 0 := by
    simp only [PastFrom] at h ⊢; rw [h1, h2, h3]; exact h
  refine ⟨hp, hcf, fun hc => ?_⟩
  obtain ⟨hf0, hat, hpast⟩ := hfc hc
  simp only [PastFrom] at h
  by_cases hst : framesFns st = []
  · simp only [hst, ↓reduceIte, Nat.add_zero] at h
    refine ⟨?_, ?_⟩
    · cases gv with
      | nil => rfl
      | cons x xs => exact absurd hat (h.2.2 (List.cons_ne_nil _ _))
    · simp only [BelowFc]; rw [h1, h2, h3]; exact ⟨hst, hf0, hpast⟩
  · simp only [hst, ↓reduceIte] at h
    exact absurd hf0 h.2.1

theorem givenOk_ret {st : List CallFrame} {fr : FnFrame} {r : Ret}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.fn fr) st))) :
    GivenOk (pick := pick) m f₀ gv (.mach (.ret r st)) := by
  simp only [GivenOk, PastFrom] at h ⊢
  by_cases hst : framesFns st = []
  · exact pastFrom_nil hst
  · simp only [hst, ↓reduceIte] at h
    exact h.2.2.2

theorem givenOk_ans {st : List CallFrame} {e e' : EnvFrame} {a : ThreadAnswer}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.env e) st))) :
    GivenOk (pick := pick) m f₀ gv (.answer a e' st) :=
  pastFrom_one (m := m) (f₀ := f₀) (gv := gv) (L := st) h

/-- **At a create call of the creating function's frame, its gv routines' sites are behind it.** -/
theorem givenOk_create {st : List CallFrame} {e : EnvFrame} {fr : FnFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.env e) (.fn fr :: st))))
    (hf : fr.fn = m.creatorOf f₀) : ∀ x ∈ gv, ¬ SiteFrom m (m.creatorOf f₀) x.2 fr.blk fr.pc := by
  simp only [GivenOk, PastFrom] at h
  exact h.1 hf

/-- **After a create call of the creating function's frame**, the answer keeps the clause for
`gv'`, the gv routines and the one just given, once the frame is past their sites: `f₀`'s frame
is the creating function's, which no function calls, or lies below it, past its call of it. -/
theorem givenOk_spawn {gv' : List (Nat × FnId)} (hnc : m.notCalled f₀ = true)
    {st : List CallFrame} {e e' : EnvFrame} {a : ThreadAnswer} {fr : FnFrame}
    (h : GivenOk (pick := pick) m f₀ gv (.mach (.exec (.env e) (.fn fr :: st))))
    (hf : fr.fn = m.creatorOf f₀)
    (hpast : ∀ x ∈ gv', ¬ SiteFrom m (m.creatorOf f₀) x.2 fr.blk (fr.pc + 1)) :
    GivenOk (pick := pick) m f₀ gv' (.answer a e' (.fn fr :: st)) := by
  simp only [GivenOk, PastFrom] at h ⊢
  refine ⟨fun _ => hpast, ?_⟩
  by_cases hst : framesFns st = []
  · simp only [hst, ↓reduceIte, Nat.add_zero] at h ⊢
    refine ⟨h.2.1, fun _ hc => ?_⟩
    rw [← hf, h.2.1] at hc
    exact not_callFrom_self hnc hc
  · simp only [hst, ↓reduceIte] at h ⊢
    have hb := h.2.2.1 hf
    exact ⟨h.2.1, fun _ => hb,
      pastFrom_of_belowFc (fun e => h.2.1 (hf.trans e.symm)) hb⟩

end Past

/-! ## The invariant -/

section Inv
variable {pick : Pick}

/-- The frames below a thread's function frames: the start frame at the root, none elsewhere. -/
def botStack (t : Tid) : List CallFrame := if t = Tid.root then rootStack else []

/-- **A stack of function frames above the bottom.** -/
def FnStack (t : Tid) (st : List CallFrame) : Prop :=
  ∃ fs : List FnFrame, st = fs.map CallFrame.fn ++ botStack t

/-- **A create call's start pointer names `h`** in the address table `A`, if it is a pointer. -/
def StartArgOk (A : Addrs) (args : List Val) (h : FnId) : Prop :=
  ∀ q, args[2]? = some (.ptr (.val q)) → A.codeAt q = some (.fn h)

/-- **A pending call of declaration `d`** made by the frame below, whose start pointer (for a
`pthread_create` with a constant start routine `h`) names `h`. -/
def DeclCallOk (m : Module) (A : Addrs) (d : DeclId) (args : List Val) (st : List CallFrame) : Prop :=
  ∃ fr st' c, st = .fn fr :: st' ∧ CallAt m fr c ∧ c.callee = .external d ∧
    ∀ h, m.createdFn? c = some h → StartArgOk A args h

/-- The root's exit handlers are none. -/
def AtOk (t : Tid) (s : StG (GMem pick)) : Prop := t = Tid.root → s.atexit.handlers = []

/-- **The shapes of the controls of thread `t` in state `s`.** -/
def ShapeC (m : Module) (f₀ : FnId) (t : Tid) (s : StG (GMem pick)) : TCtlG (GMem pick) → Prop
  | .init su => (t = Tid.root ∧ AtOk t s ∧ ∃ args, su = entrySetup m f₀ args) ∨
      (t ≠ Tid.root ∧ AddrsOk s.addrs ∧ ∃ ct : CallTarget, su = pure ct ∧ ChildCall m ct)
  | .mach (.call ct st) => FnStack t st ∧ AddrsOk s.addrs ∧ AtOk t s ∧
      ((∃ g, ct.code = .fn g) ∨ ∃ d, ct.code = .decl d ∧ DeclCallOk m s.addrs d ct.args st)
  | .mach (.exec (.fn _) st) => FnStack t st ∧ AddrsOk s.addrs ∧ AtOk t s
  | .mach (.exec (.env e) st) =>
      (FnStack t st ∧ AddrsOk s.addrs ∧ AtOk t s ∧ e.exit = none ∧ e.started = false ∧
        DeclCallOk m s.addrs e.decl e.args st ∧ ∃ dc, m.decls[e.decl]? = some dc) ∨
      (t = Tid.root ∧ AtOk t s ∧ st = [] ∧ (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)))
  | .mach (.ret r st) => (∃ v, r = .ret v) ∧ ((FnStack t st ∧ AddrsOk s.addrs ∧ AtOk t s) ∨ st = [])
  | .answer _ _ st => FnStack t st ∧ AddrsOk s.addrs ∧ AtOk t s
  | _ => False

/-- **A well-formed control with a well-formed stack (`CtlWfS`), or one of the two controls the
fragment reaches that `CtlWf` leaves out**: the start frame's exit processing (an exit pending, on
the empty stack), or a call of a function the module does not define (its step fails,
`init_fn_none_y`) from a site whose memory effects do not split `argmem`. -/
def CtlWfE (m : Module) (c : TCtlG (GMem pick)) : Prop :=
  CtlWfS m c ∨ (∃ e, c = .mach (.exec (.env e) []) ∧ e.exit ≠ none) ∨
    ∃ ct st f, c = .mach (.call ct st) ∧ ct.code = .fn f ∧ m.funcs[f]? = none ∧
      ct.site.mem.splitsArgmem = false

/-- **The invariant on a control**, for thread `t` read to `q`, in state `s`:
its shape; a well-formed control with a well-formed stack (`CtlWfE`: `CtlWfS`, a return resumes
the frames below the top, but for the start frame's exit and a call of no function); before the first window, the set-up (a spawned thread's yields its start routine's call) or the start call on the bottom stack; after
it, past the set-up and every function the control is inside in the closure of the first; with `once`, at the
root, the given routines' create sites behind the bottom frame (`GivenOk`). -/
def WinCtl (m : Module) (f₀ : FnId) (once : Bool) (t : Tid) (q : WinQ) (s : StG (GMem pick))
    (c : TCtlG (GMem pick)) : Prop :=
  ShapeC m f₀ t s c ∧ CtlWfE m c ∧
  (q.root = none → (∃ su, c = .init su ∧
      (t ≠ Tid.root → ∃ ct g, su = pure ct ∧ ct.code = .fn g ∧ q.start = some g)) ∨
    ∃ ct g, c = .mach (.call ct (botStack t)) ∧ ct.code = .fn g ∧ q.start = some g) ∧
  (∀ r, q.root = some r → (∀ su, c ≠ .init su) ∧
    ∀ fs, ctlFns c = some fs → ∀ g ∈ fs, g ∈ m.fnClosure r) ∧
  (once = true → q.root = some f₀ → GivenOk m f₀ q.given c)

/-- `StatusAll` refusing every wait but a join. -/
def StatusAll {μ : Type} (P : TCtlG (GMem pick) → Prop) : Status μ (TCtlG (GMem pick)) Ret → Prop
  | .run c => P c
  | .done _ => True
  | .blocked (.join _ k) => ∀ r, P (k r)
  | .blocked (.cond _ _) => False
  | .blocked (.detach _ _) => False
  | .blocked (.bar _) => False

/-- No rooted activation and no rooted window (`noRoot_keep`'s). -/
def NoRoot (s : StG (GMem pick)) : Prop := (∀ a ∈ s.acts, a.id = 0) ∧ ∀ w ∈ s.mem.mem.wins, w = 0

/-- **The reading's facts**: its shape, its start (`f₀` at the root, a start routine elsewhere). -/
def WinQOk (m : Module) (f₀ : FnId) (t : Tid) (q : WinQ) : Prop :=
  q.Shape f₀ ∧ (t = Tid.root → q.start = some f₀) ∧ (t ≠ Tid.root → ∃ s ∈ m.startRoutines, q.start = some s)

/-- **The children given so far are the thread's earlier ones** (`Tid.enc` is the binding's
`thr`): its next child's graph thread is not among them. -/
def GivenFresh (th : ThrG pick) (q : WinQ) : Prop :=
  ∀ x ∈ q.given, ∃ n < th.kids, x.1 = Tid.enc (th.id.child n)

/-- **The invariant of `winAuto`.** -/
def WinInv (pick : Pick) (m : Module) (f₀ : FnId) (once : Bool) (t : Tid) (th : ThrG pick)
    (q : WinQ) : Prop :=
  WinQOk m f₀ t q ∧ NoRoot th.st ∧ StatusAll (WinCtl m f₀ once t q th.st) th.status ∧
    GivenFresh th q

/-- **No move roots an activation or a window** (`noRoot_keep`, `ThreadWalk/Mark.lean`; the form of
`ThreadWalk/Mix.lean` asks `ThrWf`, here widened to `CtlWfE`'s two extra controls, the start frame's
exit, which keeps the state's activations and windows, and a call of no function, which has no
move): a move of a thread with no rooted activation or window, and no argument of a pending call
into module code at its `errno` object (`CallApart`), leaves none, in the thread or in a thread it
creates. -/
def NoRootKeep (pick : Pick) (m : Module) : Prop :=
  ∀ {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : ThrG pick} {l : List (Ev Event BAcc)} {t : Tid} {th' : ThrG pick},
    StatusAll (CtlWfE m) th.status → NoRoot th.st → CallApart th → k.get i = some th →
    MoveOk (Pg pick m) po k i l k' → k'.get t = some th' → (t = i ∨ k.get t = none) →
    NoRoot th'.st

theorem StatusAll.mono {μ : Type} {P Q : TCtlG (GMem pick) → Prop} (h : ∀ c, P c → Q c) :
    ∀ {s : Status μ (TCtlG (GMem pick)) Ret}, StatusAll P s → StatusAll Q s
  | .run c, hs => h c hs
  | .done _, _ => trivial
  | .blocked (.join _ _), hs => fun r => h _ (hs r)
  | .blocked (.cond _ _), hs => hs.elim
  | .blocked (.detach _ _), hs => hs.elim
  | .blocked (.bar _), hs => hs.elim

end Inv

/-! ## The entry blocks, the set-up's address table -/

theorem entry_of {m : Module} (h : m.entryBlocks = true) :
    ∀ (f : FnId) (fn : Func), m.funcs[f]? = some fn → 0 < fn.blocks.size :=
  Module.entryBlocks_spec h

section InitAddrs
variable {pick : Pick}

/-- **The set-up's address table resolves each function's address to it** (`ht_initModule`
through `constEval_addrs`, without its false hypothesis `hev`). -/
theorem ht_initModule' [Who] (m : Module) :
    HT (fun _ => True) (initModule (H := GMem pick) m) (fun _ s => AddrsOk s.addrs) := by
  have hc : ∀ c : Const, HT (fun s : StG (GMem pick) => AddrsOk s.addrs)
      (Const.eval (H := GMem pick) c) (fun _ s => AddrsOk s.addrs) :=
    fun c o s l a s₁ hp hr => by
      show AddrsOk s₁.addrs; rw [constEval_addrs c s.addrs o s l a s₁ rfl hr]; exact hp
  have hx : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      HT (fun s : StG (GMem pick) => AddrsOk s.addrs) x (fun _ s => AddrsOk s.addrs) :=
    fun hf o s l a s₁ hp hr => by
      show AddrsOk s₁.addrs; rw [ht_fix hf s.addrs o s l a s₁ rfl hr]; exact hp
  unfold initModule
  split
  · exact HT.throw'
  · refine HT.bind HT.any fun globals => ?_
    refine HT.bind (HT.pre (ht_allocCode _ _) fun _ _ => trivial) fun funcs => ?_
    refine (Classical.em (FuncsOk funcs)).elim (fun hF => ?_)
      (fun hF => HT.pre HT.of_false fun _ h => hF h)
    refine HT.pre (P' := fun _ => True) ?_ fun _ _ => trivial
    refine HT.bind HT.any fun decls => ?_
    refine HT.bind HT.any fun blocks => ?_
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s : StG (GMem pick) => AddrsOk s.addrs) ?_ fun s ⟨s0, _, hs⟩ => by
      subst hs; exact addrsOk_of hF
    refine HT.bind (ht_forIn_list (fun _ (s : StG (GMem pick)) => AddrsOk s.addrs) (fun a b => ?_) _ _)
      fun _ => HT.pure' fun _ h => h
    obtain ⟨g, p⟩ := a
    dsimp only
    split
    · exact HT.bind (hc _) fun _ => HT.bind (hx (LHeapFrame.access _ _)) fun _ =>
        HT.pure' fun _ h => h
    · exact HT.bind (hx (fixes_chooseEnvs _)) fun _ => HT.bind (hx (LHeapFrame.access _ _))
        fun _ => HT.pure' fun _ h => h

/-- **After the set-up, the address table resolves each function's address to it**
(`ctl_init_addrs` without its false hypothesis `hev`). -/
theorem ctl_init_addrs' {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {f : FnId} {args : List Val}
    (hsp : m.spawns = true) (hi : i = .root) :
    StepCtl pick m i (.init (entrySetup m f args)) st₀ fun _ s₁ => AddrsOk s₁.addrs := by
  refine stepCtl_of hsp ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.any fun _ => ?_
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq _ hi]; unfold entrySetup
  refine HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  exact HT.bind (@ht_initModule' pick Who.main m) fun _ => HT.pure' fun _ h => h

end InitAddrs

/-! ## The signature facts assumed -/

/-- **What the proof assumes of the views**: no parameter is `byval` (a module condition,
`beginCallArgs_of_noByval`; `SumFrag` gives it, `winSigs_of`). The lemmas of
`Bind/ThreadWalk/Views*.lean` give every per-kind signature (`sig_load_any`, `sig_store_any`,
`sig_rmw_any`, `sig_enter` at any call target whose site does not split `argmem`,
`sig_enter_decl`, `sig_created_any`, `sig_failed_any`, `sig_joined_any`), and `sig_exitFrame` the
start frame's exit processing. -/
structure WinSigs {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
    (obs : Event → Option O) (pick : Pick) (m : Module) : Prop where
  /-- no parameter is `byval` (a module condition: `beginCallArgs_of_noByval`) -/
  no_byval : NoByval m

/-- **`WinSigs` in a module of the fragment** (its parameters are not `byval`, `SumFrag.params`). -/
theorem winSigs_of {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} {pick : Pick} {m : Module} (hfr : m.SumFrag = true) :
    WinSigs sm race obs pick m :=
  ⟨⟨fun _ fn hf a ha => (SumFrag.params hfr a
      (.inl ⟨fn, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf), ha⟩)).1,
    fun _ dc hd a ha => (SumFrag.params hfr a
      (.inr ⟨dc, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hd), ha⟩)).1⟩⟩

/-! ## A move, from its step's run -/

section Move
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)
variable {pick : Pick} {m : Module} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)}

/-- **The spawn views of a move are its end's**: a spawn of the thread's next child, exactly when
the end spawns. -/
def SpawnLink (th : ThrG pick) (nx : NxC pick) (vs : List LView) : Prop :=
  ∀ u, LView.spawn u ∈ vs ↔ (∃ c₀ s₀ kk kd, nx = .spawn c₀ s₀ kk kd) ∧ u = Tid.enc th.next

theorem moveOk_run {c : TCtlG (GMem pick)} (hk : k.get i = some th) (hat : th.status = .run c)
    (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ l₀ nx s₁, ((Pg pick m).step i c).run (po.thr i) ((Pg pick m).L.set k.mem th.st) =
        .ret l₀ (.ok nx, s₁) ∧ nx.fault (ε := Outcome) i = none ∧
      k' = k.after (Pg pick m) i th l₀ s₁ nx ∧
      ∃ x x' : GSh, movSig sm race obs l =
        movSig sm race obs (tagMem (Pg pick m) i x x') ++ nxSig sm race obs th.next nx := by
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  dsimp only at hmv
  rw [hat] at hmv
  simp only [Option.some.injEq] at hmv
  cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
  | div d => rw [hr] at hmv; cases hmv
  | ret l₀ x =>
    rw [hr] at hmv
    obtain ⟨r, s₁⟩ := x
    cases r with
    | error e => simp [Cfg.answerT, Cfg.answer] at hmv
    | ok nx =>
      simp only [Cfg.answerT, Cfg.answer] at hmv
      split at hmv
      · simp at hmv
      · rename_i hf
        simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        refine ⟨l₀, nx, s₁, hr, hf, hmv.2.2.symm, k.mem, (Pg pick m).L.get s₁, ?_⟩
        rw [← hmv.1, movSig_append, movSig_append, movSig_tagEv, movSig_nx, List.nil_append]

/-- A label viewed as a spawn is a spawn. -/
theorem of_spawn {O : Type} {lb : BLab O} {u : Nat} (h : LView.of lb = .spawn u) :
    ∃ k, lb = .spawn u k := by
  cases lb <;> simp only [LView.of] at h <;> (repeat' split at h) <;> simp_all

/-- **A step's memory events carry no spawn.** -/
theorem spawn_nmem_tagMem {x x' : GSh} (u : Nat) :
    LView.spawn u ∉ movSig sm race obs (tagMem (Pg pick m) i x x') := by
  have hl : movLabs sm race obs (tagMem (Pg pick m) i x x') =
      ((gNewOps x x').flatMap BOp.accs).map (llvmBinding sm race obs).alab := by
    rw [movLabs, List.filterMap_map]
    have e1 : tagMem (Pg pick m) i x x' = tagAccs i ((gNewOps x x').flatMap BOp.accs) := rfl
    rw [e1]
    exact filterMap_lab_tagAccs (sm := sm) (race := race) (obs := obs) i _
  intro h
  simp only [movSig, hl, List.map_map, List.mem_filter, List.mem_map, Function.comp_apply] at h
  obtain ⟨⟨a, -, ha⟩, -⟩ := h
  rw [of_alab] at ha
  obtain ⟨k, hk⟩ := of_spawn ha
  rcases a with ⟨x, v, md⟩ | ⟨x, v, md⟩ | ⟨x, v, v', md⟩ | md <;> cases hk

theorem spawnLink_of {nx : NxC pick}
    (h : ∃ x x' : GSh, movSig sm race obs l =
      movSig sm race obs (tagMem (Pg pick m) i x x') ++ nxSig sm race obs th.next nx) :
    SpawnLink th nx (movSig sm race obs l) := by
  obtain ⟨x, x', h⟩ := h
  intro u
  rw [h, List.mem_append]
  constructor
  · rintro (hu | hu)
    · exact absurd hu (spawn_nmem_tagMem sm race obs u)
    · cases nx
      case spawn c₀ s₀ kk kd =>
        simp only [nxSig, List.mem_singleton, LView.spawn.injEq] at hu
        exact ⟨⟨c₀, s₀, kk, kd, rfl⟩, hu⟩
      all_goals simp [nxSig] at hu
  · rintro ⟨⟨c₀, s₀, kk, kd, rfl⟩, rfl⟩
    exact .inr (by simp only [nxSig, List.mem_singleton])

/-- `ctl_wake`, with the thread's id and children kept. -/
theorem ctl_wake' {u : Tid} {kr : Ret → TCtlG (GMem pick)} (hk : k.get i = some th)
    (hat : th.status = .blocked (.join u kr)) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ r th', k'.get i = some th' ∧ th'.status = .run (kr r) ∧ th'.st = th.st ∧
      th'.kids = th.kids ∧ th'.id = th.id := by
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  simp only [hat] at hmv
  dsimp only [Cfg.resume] at hmv
  split at hmv
  next uu hu =>
    split at hmv
    next r hr =>
      split at hmv
      · simp at hmv
      · split at hmv
        · simp at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, true_and] at hmv
          obtain ⟨-, rfl⟩ := hmv
          refine ⟨r, { th with status := .run (kr r) }, ?_, rfl, rfl, rfl, rfl⟩
          have hid : th.id = i := Cfg.get_id hk
          have hu' : uu.id = u := Cfg.get_id hu
          unfold Cfg.wake
          rw [Cfg.get_upd _ (show ({ th with status := .run (kr r) } : ThrG pick).id = i from hid)]
          simp only [↓reduceIte]
          by_cases hiu : i = u
          · subst hiu
            rw [Cfg.get_upd_self hu (show ({ uu with joined := true } : ThrG pick).id = i from hu')]
            rfl
          · rw [Cfg.get_upd_ne _ (show ({ uu with joined := true } : ThrG pick).id = u from hu') hiu, hk]
            rfl
    next => split at hmv <;> simp at hmv
  next => simp at hmv

theorem after_get_self (hk : k.get i = some th) (l₀ : List Event) (s₁ : StG (GMem pick)) (nx : NxC pick) :
    (k.after (Pg pick m) i th l₀ s₁ nx).get i = some { th with kids := nx.kids th.kids, st := s₁, hist := th.hist ++ l₀, status := nx.status th.next } := by
  rw [Cfg.get_after _ _ hk]; simp

theorem after_get_new (hk : k.get i = some th) {l₀ : List Event} {s₁ : StG (GMem pick)} {nx : NxC pick}
    {t : Tid} {u : ThrG pick} (ht : k.get t = none) (hu : (k.after (Pg pick m) i th l₀ s₁ nx).get t = some u) :
    ∃ c₀ s₀ kk kd, nx = .spawn c₀ s₀ kk kd ∧ t = th.next ∧ u.st = s₀ ∧ u.status = .run c₀ := by
  rw [Cfg.get_after _ _ hk] at hu
  have hti : t ≠ i := fun h => by rw [h, hk] at ht; cases ht
  simp only [hti, ↓reduceIte, ht, Option.none_or] at hu
  obtain ⟨h1, h2⟩ := Next.find?_child hu
  cases nx with
  | spawn c₀ s₀ kk kd =>
    simp only [Next.child, List.mem_singleton] at h2
    subst h2
    exact ⟨c₀, s₀, kk, kd, rfl, h1, rfl, rfl⟩
  | _ => simp [Next.child] at h2

end Move

/-! ## From a kind's ends and signatures to `Follows` -/

section Generic
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)
variable {pick : Pick} {m : Module} {f₀ : FnId} {once : Bool} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)} {q : WinQ}

/-- **The start routine a reading gave thread `t`** (`winBirths`'s `give`: `Tid.enc` is the
binding's `thr`). -/
def giveOf (q : WinQ) (t : Tid) : Option FnId :=
  (q.given.reverse.find? (·.1 = Tid.enc t)).map Prod.snd

/-- **A child's start**: a reading start and the invariant at its control and state, the start the
routine its parent's reading `q'` gave it. -/
def ChildOk (m : Module) (f₀ : FnId) (once : Bool) (q' : WinQ) (t : Tid) (s₀ : StG (GMem pick))
    (c₀ : TCtlG (GMem pick)) : Prop :=
  ∃ q₀ h, (winAutoV m f₀ once).init t q₀ ∧ WinQOk m f₀ t q₀ ∧ WinCtl m f₀ once t q₀ s₀ c₀ ∧
    giveOf q' t = some h ∧ q₀.start = some h

/-- **An end read**: from `q`, the signature `vs` is read to a state at which the thread's status
after the end `nx`, in state `s₁`, keeps the invariant, and a spawned child starts at it. -/
def EndOk (m : Module) (f₀ : FnId) (once : Bool) (i : Tid) (th : ThrG pick) (q : WinQ)
    (nx : NxC pick) (s₁ : StG (GMem pick)) (vs : List LView) : Prop :=
  ∃ q', (winAutoV m f₀ once).Reads q vs q' ∧
    StatusAll (WinCtl m f₀ once i q' s₁) (nx.status th.next) ∧
    ∀ c₀ s₀ kk kd, nx = .spawn c₀ s₀ kk kd → ChildOk m f₀ once q' th.next s₀ c₀

/-- **A kind of control done**: its ends `Q`, its signatures `P`, every pair read whose spawn views
are the end's (`SpawnLink`). -/
def KindOk (m : Module) (f₀ : FnId) (once : Bool) (i : Tid) (th : ThrG pick) (q : WinQ)
    (c : TCtlG (GMem pick)) : Prop :=
  ∃ (P : List LView → Prop) (Q : NxC pick → StG (GMem pick) → Prop),
    MoveSigP sm race obs pick m i th P ∧ StepCtl pick m i c th.st Q ∧
    (∀ nx s₁ vs, Q nx s₁ → P vs → SpawnLink th nx vs → EndOk m f₀ once i th q nx s₁ vs) ∧
    (∀ vs, P vs → Steppable m f₀ once q vs)

theorem StepCtl.and' {c : TCtlG (GMem pick)} {st : StG (GMem pick)}
    {Q R : NxC pick → StG (GMem pick) → Prop} (h1 : StepCtl pick m i c st Q)
    (h2 : StepCtl pick m i c st R) : StepCtl pick m i c st fun nx s => Q nx s ∧ R nx s :=
  fun o x l nx s₁ hr => ⟨h1 o x l nx s₁ hr, h2 o x l nx s₁ hr⟩

theorem kindOk_quiet {c : TCtlG (GMem pick)} {P : List LView → Prop}
    {Q : NxC pick → StG (GMem pick) → Prop} (hP : MoveSigP sm race obs pick m i th P)
    (hPq : ∀ vs, P vs → QuietV vs) (hQ : StepCtl pick m i c th.st Q)
    (hend : ∀ nx s₁, Q nx s₁ → StatusAll (WinCtl m f₀ once i q s₁) (nx.status th.next) ∧
      ∀ c₀ s₀ kk kd, nx = .spawn c₀ s₀ kk kd → ChildOk m f₀ once q th.next s₀ c₀) :
    KindOk sm race obs m f₀ once i th q c :=
  ⟨P, Q, hP, hQ, fun nx s₁ vs hq hp _ => ⟨q, winAutoV_reads_quiet (hPq vs hp), hend nx s₁ hq⟩,
    fun vs hp => steppable_quiet (hPq vs hp)⟩

theorem quiet_nil {vs : List LView} (h : vs ∈ [([] : List LView)]) : QuietV vs := by
  rw [List.mem_singleton] at h; subst h; intro v hv; cases hv

theorem winQOk_reads {w : List (BLab O)} {q' : WinQ} (h : (winAuto (O := O) m f₀ once).Reads q w q')
    (hq : WinQOk m f₀ i q) : WinQOk m f₀ i q' := by
  have hs := winAuto_reads_start h
  exact ⟨winAuto_reads_shape h hq.1, fun h' => hs ▸ hq.2.1 h', fun h' => hs ▸ hq.2.2 h'⟩

theorem step_given {q q' : WinQ} {v : LView} (hs : winStepV m f₀ once q v q') :
    ∀ x ∈ q'.given, x ∈ q.given ∨ LView.spawn x.1 = v := by
  intro x hx
  cases v <;> simp only [winStepV] at hs
  case winIn w f =>
    split at hs
    · rw [hs.2] at hx; exact .inl hx
    · rw [hs.2] at hx; exact .inl hx
  case spawn u =>
    obtain ⟨-, s, -, -, rfl⟩ := hs
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .inr rfl
    · exact .inl hx'
  all_goals (rw [hs] at hx; exact .inl hx)

/-- **A reading gives only at the spawns it reads.** -/
theorem reads_given {q q' : WinQ} {vs : List LView} (h : (winAutoV m f₀ once).Reads q vs q') :
    ∀ x ∈ q'.given, x ∈ q.given ∨ LView.spawn x.1 ∈ vs := by
  induction h with
  | nil => exact fun x hx => .inl hx
  | cons hs _ ih =>
    intro x hx
    rcases ih x hx with h' | h'
    · rcases step_given hs x h' with h'' | h''
      · exact .inl h''
      · exact .inr (h'' ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h')

/-- **The given children stay the earlier ones**: a move's spawn view is its own child's. -/
theorem fresh_keep {th th' : ThrG pick} {q' : WinQ} {nx : NxC pick} {vs : List LView}
    (hgf : GivenFresh th q) (hr : (winAutoV m f₀ once).Reads q vs q') (hl : SpawnLink th nx vs)
    (hid : th'.id = th.id) (hkid : th'.kids = nx.kids th.kids) : GivenFresh th' q' := by
  intro x hx
  rcases reads_given hr x hx with h | h
  · obtain ⟨n, hn, hx1⟩ := hgf x h
    refine ⟨n, ?_, by rw [hid]; exact hx1⟩
    rw [hkid]
    cases nx <;> simp only [Next.kids] <;> omega
  · obtain ⟨⟨c₀, s₀, kk, kd, rfl⟩, hu⟩ := (hl _).mp h
    refine ⟨th.kids, by rw [hkid]; simp only [Next.kids]; omega, by rw [hid, hu]; rfl⟩

theorem fresh_ne {th : ThrG pick} (h : GivenFresh th q) : ∀ x ∈ q.given, x.1 ≠ Tid.enc th.next := by
  intro x hx e
  obtain ⟨n, hn, hx1⟩ := h x hx
  have := Tid.enc_inj (hx1.symm.trans e)
  simp only [Thr.next, Tid.child, List.cons.injEq] at this
  omega

theorem giveOf_cons {t : Tid} {h : FnId} (hf : ∀ x ∈ q.given, x.1 ≠ Tid.enc t) :
    giveOf { q with given := (Tid.enc t, h) :: q.given } t = some h := by
  unfold giveOf
  simp only [List.reverse_cons, List.find?_append]
  rw [List.find?_eq_none.mpr (fun x hx => by simpa using hf x (List.mem_reverse.mp hx))]
  simp

/-- **A running thread's move, from its kind.** -/
theorem follows_of_kind (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hNR : NoRootKeep pick m) {c : TCtlG (GMem pick)}
    (hk : k.get i = some th) (hat : th.status = .run c) (hq : WinQOk m f₀ i q)
    (hnr : NoRoot th.st) (hea : CallApart th) (hgf : GivenFresh th q)
    (hwe : StatusAll (CtlWfE m) th.status) (hK : KindOk sm race obs m f₀ once i th q c)
    (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ q', ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
        q (l.map Prod.snd) q' ∧
      (∀ th', k'.get i = some th' → WinInv pick m f₀ once i th'.own q') ∧
      ∀ t u, k.get t = none → k'.get t = some u →
        ∃ q₀ h, ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).init t q₀ ∧
          WinInv pick m f₀ once t u.own q₀ ∧ giveOf q' t = some h ∧ q₀.start = some h := by
  obtain ⟨P, Q, hP, hQ, hgood, -⟩ := hK
  have hPl := hP.1 po k k' l hk hmv
  have hmv' := hmv
  obtain ⟨l₀, nx, s₁, hrun, hf, rfl, hsig⟩ := moveOk_run sm race obs hk hat hmv
  have hQn := hQ _ _ _ _ _ hrun
  have hlink := spawnLink_of sm race obs hsig
  obtain ⟨q', hr, hst, hch⟩ := hgood nx s₁ _ hQn hPl hlink
  have hr' : ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
      q (l.map Prod.snd) q' :=
    (liftA_winAuto_reads_movSig sm race obs).mpr hr
  have hq' : WinQOk m f₀ i q' := winQOk_reads (ThreadAuto.reads_comap.mp hr') hq
  refine ⟨q', hr', ?_, ?_⟩
  · intro th' h'
    have hs := after_get_self (m := m) hk l₀ s₁ nx
    rw [hs] at h'
    cases h'
    have hnr' := hNR hwe hnr hea hk hmv' hs (.inl rfl)
    exact ⟨hq', hnr', hst, fresh_keep hgf hr hlink rfl rfl⟩
  · intro t u ht hu
    obtain ⟨c₀, s₀, kk, kd, rfl, rfl, hus, hust⟩ := after_get_new hk ht hu
    obtain ⟨q₀, h, hi, hq₀, hw₀, hgv, hs₀⟩ := hch c₀ s₀ kk kd rfl
    have hnr₀ := hNR hwe hnr hea hk hmv' hu (.inr ht)
    refine ⟨q₀, h, hi, ⟨hq₀, hnr₀, ?_, fun x hx => by rw [hi.2.1] at hx; cases hx⟩, hgv, hs₀⟩
    show StatusAll _ u.status
    rw [hust]
    show WinCtl m f₀ once th.next q₀ u.st c₀
    rw [hus]; exact hw₀

theorem judge_sublist {k : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {f : Fault Outcome}
    {l' l'' : List (Ev Event BAcc)} (hJ : JU pick m po k i f l' l'') :
    List.Sublist (movSig sm race obs l'') (movSig sm race obs l') := by
  unfold JU Judge.ubAlways at hJ
  rcases hJ with rfl | rfl | ⟨-, rfl⟩
  · exact List.Sublist.refl _
  · exact movSig_filter_sublist sm race obs _ _
  · exact movSig_filter_sublist sm race obs _ _

/-- **A faulting move's judged events are read**, from a signature summary. -/
theorem fault_of_sig {P : List LView → Prop} (hP : MoveSigP sm race obs pick m i th P)
    (hF : ∀ vs, P vs → Steppable m f₀ once q vs) (hk : k.get i = some th) {f : Fault Outcome}
    {l' l'' : List (Ev Event BAcc)} (hmv : MoveFault (Pg pick m) po k i l' f k')
    (hJ : JU pick m po k i f l' l'') :
    ∃ q', ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
        q (l''.map Prod.snd) q' := by
  obtain ⟨vs, hv, hpre⟩ := hP.2 po k k' l' f hk hmv
  obtain ⟨q', hr⟩ := hF vs hv _ ((judge_sublist sm race obs hJ).trans hpre.sublist)
  exact ⟨q', (liftA_winAuto_reads_movSig sm race obs).mpr hr⟩

/-- **A blocked join's wake-up creates no thread.** -/
theorem wake_new {u : Tid} {kr : Ret → TCtlG (GMem pick)} (hk : k.get i = some th)
    (hat : th.status = .blocked (.join u kr)) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∀ t, k.get t = none → k'.get t = none := by
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  simp only [hat] at hmv
  dsimp only [Cfg.resume] at hmv
  split at hmv
  next uu hu =>
    split at hmv
    next r hr =>
      split at hmv
      · simp at hmv
      · split at hmv
        · simp at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, true_and] at hmv
          obtain ⟨-, rfl⟩ := hmv
          have hid : th.id = i := Cfg.get_id hk
          have hu' : uu.id = u := Cfg.get_id hu
          intro t ht
          have hti : t ≠ i := fun h => by rw [h, hk] at ht; cases ht
          have htu : t ≠ u := fun h => by rw [h, hu] at ht; cases ht
          unfold Cfg.wake
          rw [Cfg.get_upd_ne _ (show ({ th with status := .run (kr r) } : ThrG pick).id = i from hid) hti,
            Cfg.get_upd_ne _ (show ({ uu with joined := true } : ThrG pick).id = u from hu') htu, ht]
    next => split at hmv <;> simp at hmv
  next => simp at hmv

end Generic

/-! ## Facts of the module, the stacks, the reading -/

section Facts
variable {m : Module} {f₀ : FnId} {once : Bool}

theorem varargs_of_frag (hfr : m.SumFrag = true) (f : FnId) :
    ∀ fn, m.funcs[f]? = some fn → fn.ty.varargs = false :=
  fun _ hfn => SumFrag.varargs hfr hfn

theorem callAt_mem {fr : FnFrame} {c : Call} (h : CallAt m fr c) :
    fr.fn < m.funcs.size ∧ c ∈ m.fnCalls fr.fn := by
  rcases h with ⟨fn, bk, hfn, hbk, hi⟩ | ⟨n, u, fn, bk, hfn, hbk, -, ht⟩
  · refine ⟨(Array.getElem?_eq_some_iff.mp hfn).1, ?_⟩
    simp only [Module.fnCalls, hfn, List.mem_flatMap]
    refine ⟨bk, ?_, ?_⟩
    · obtain ⟨hb, hbe⟩ := Array.getElem?_eq_some_iff.mp hbk
      rw [← hbe]; exact Array.getElem_mem_toList hb
    · simp only [Block.calls, List.mem_append, List.mem_filterMap]
      exact .inl ⟨.call c, List.mem_of_getElem? hi, rfl⟩
  · refine ⟨(Array.getElem?_eq_some_iff.mp hfn).1, ?_⟩
    simp only [Module.fnCalls, hfn, List.mem_flatMap]
    refine ⟨bk, ?_, ?_⟩
    · obtain ⟨hb, hbe⟩ := Array.getElem?_eq_some_iff.mp hbk
      rw [← hbe]; exact Array.getElem_mem_toList hb
    · simp [Block.calls, ht]

theorem callAt_congr {fr fr' : FnFrame} {c : Call} (h : CallAt m fr c) (h1 : fr'.fn = fr.fn)
    (h2 : fr'.blk = fr.blk) (h3 : fr'.pc = fr.pc) : CallAt m fr' c := by
  unfold CallAt InstAt TermAt at *
  rw [h1, h2, h3]; exact h

theorem mem_startRoutines {g h : FnId} {c : Call} (hg : g < m.funcs.size) (hc : c ∈ m.fnCalls g)
    (hh : m.createdFn? c = some h) : h ∈ m.startRoutines := by
  simp only [Module.startRoutines, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨g, hg, c, hc, hh⟩

theorem RootApart.callsOk (h : m.RootApart f₀ = true) : m.callsOk = true :=
  (Module.RootApart.parts h).1

theorem RootApart.createsOnly (h : m.RootApart f₀ = true) :
    m.createsOnlyIn (m.creatorOf f₀) = true :=
  (Module.RootApart.parts h).2.2.2.2.1

theorem RootApart.notCalled' (h : m.RootApart f₀ = true) : m.notCalled f₀ = true :=
  (Module.RootApart.parts h).2.2.2.2.2.1

/-- **The root's creating function is in `f₀`'s closure** (`RootApart`). -/
theorem RootApart.creator_mem (h : m.RootApart f₀ = true) : m.creatorOf f₀ ∈ m.fnClosure f₀ :=
  (Module.RootApart.parts h).2.2.2.2.2.2

/-- **No call names `f₀`** (`Module.notCalled`). -/
theorem notCalled_ne (h : m.notCalled f₀ = true) {g x : FnId} {c : Call} (hg : g < m.funcs.size)
    (hc : c ∈ m.fnCalls g) (hx : c.callee = .defined x) : x ≠ f₀ := by
  intro e
  subst e
  simp only [Module.notCalled, List.all_eq_true, List.mem_range] at h
  have hmem : x ∈ m.directCallees g := by
    simp only [Module.directCallees, List.mem_filterMap]
    exact ⟨c, hc, by simp [Call.defined?, hx]⟩
  have := h g hg
  simp [hmem] at this

/-- **`OneThreadFns` gives `RootApart`**: `f₀` is no start routine, so the pairwise condition
`rootsApart` separates `f₀`'s closure from each start routine's. -/
theorem oneThread_rootApart (h : m.OneThreadFns f₀ = true) : m.RootApart f₀ = true := by
  obtain ⟨h1, h2, h3, h4, -, h6, -, h8, h9, -⟩ := Module.OneThreadFns.parts h
  simp only [Module.RootApart, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨h1, by simpa using h2⟩, h3⟩, fun s hs => ?_⟩, h6⟩, h8⟩, h9⟩
  simp only [Module.rootsApart, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h4
  rcases h4 f₀ List.mem_cons_self s (List.mem_cons_of_mem _ hs) with e | e
  · exact absurd (e ▸ hs) h2
  · exact e

theorem oneThread_nodup (h : m.OneThreadFns f₀ = true) : m.startRoutines.Nodup :=
  (Module.OneThreadFns.parts h).2.2.2.2.1

theorem oneThread_acyclic (h : m.OneThreadFns f₀ = true) :
    m.createsAcyclic (m.creatorOf f₀) = true :=
  (Module.OneThreadFns.parts h).2.2.2.2.2.2.1

/-- **`f₀` reaches the root's creating function once** (`OneThreadFns`). -/
theorem oneThread_once (h : m.OneThreadFns f₀ = true) : m.OnceVia f₀ (m.creatorOf f₀) = true :=
  (Module.OneThreadFns.parts h).2.2.2.2.2.2.2.2.2

theorem callOk_of {g : FnId} {c : Call} (hc : m.callsOk = true) (hg : g < m.funcs.size)
    (hcm : c ∈ m.fnCalls g) : m.callOk c = true := by
  simp only [Module.callsOk, List.all_eq_true, List.mem_range] at hc
  exact hc g hg c hcm

theorem created_of_create {c : Call} {d : DeclId} (hok : m.callOk c = true)
    (hcd : c.callee = .external d) (hcr : m.isCreate c = true) : ∃ h, m.createdFn? c = some h := by
  unfold Module.callOk at hok
  rw [hcd] at hok
  dsimp only at hok
  split at hok
  · simp only [hcr, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
    exact Option.isSome_iff_exists.mp hok.2
  · cases hok

theorem only_f₀ (h : m.createsOnlyIn f₀ = true) {g : FnId} {c : Call} (hg : g < m.funcs.size)
    (hc : c ∈ m.fnCalls g) (hcr : m.isCreate c = true) : g = f₀ := by
  simp only [Module.createsOnlyIn, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h g hg with h' | h'
  · exact h'
  · have := h' c hc; rw [hcr] at this; cases this

theorem closure_step {r g x : FnId} {c : Call} (hcl : m.closureClosed r = true)
    (hg : g ∈ m.fnClosure r) (hc : c ∈ m.fnCalls g) (hx : c.callee = .defined x) :
    x ∈ m.fnClosure r := by
  simp only [Module.closureClosed, List.all_eq_true] at hcl
  have := hcl g hg x (by
    simp only [Module.directCallees, List.mem_filterMap]
    exact ⟨c, hc, by simp [Call.defined?, hx]⟩)
  simpa using this

theorem root_mem {i : Tid} {q : WinQ} {r : FnId} (hq : WinQOk m f₀ i q) (hr : q.root = some r) :
    (i = Tid.root → r = f₀) ∧ (i ≠ Tid.root → r ∈ m.startRoutines) := by
  have hs : q.start = some r := by
    rcases hq.1.1 with h | h
    · rw [hr] at h; cases h
    · rw [← h, hr]
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have := hq.2.1 hi; rw [hs] at this; cases this; rfl
  · obtain ⟨s, hs', he⟩ := hq.2.2 hi; rw [hs] at he; cases he; exact hs'

theorem root_closed (hD : m.RootApart f₀ = true) {i : Tid} {q : WinQ} {r : FnId}
    (hq : WinQOk m f₀ i q) (hr : q.root = some r) : m.closureClosed r = true := by
  refine Module.RootApart.closed hD ?_
  by_cases hi : i = Tid.root
  · rw [(root_mem hq hr).1 hi]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((root_mem hq hr).2 hi)

theorem framesFns_fn (fr : FnFrame) (st : List CallFrame) :
    framesFns (.fn fr :: st) = fr.fn :: framesFns st := rfl

theorem framesFns_env (e : EnvFrame) (st : List CallFrame) :
    framesFns (.env e :: st) = framesFns st := rfl

theorem framesFns_botStack (t : Tid) : framesFns (botStack t) = [] := by
  unfold botStack; split <;> rfl

theorem FnStack.cons {t : Tid} {st : List CallFrame} (h : FnStack t st) (fr : FnFrame) :
    FnStack t (.fn fr :: st) := by
  obtain ⟨fs, rfl⟩ := h; exact ⟨fr :: fs, rfl⟩

theorem FnStack.tail {t : Tid} {fr : FnFrame} {st : List CallFrame} (h : FnStack t (.fn fr :: st)) :
    FnStack t st := by
  obtain ⟨fs, hfs⟩ := h
  cases fs with
  | nil => unfold botStack rootStack at hfs; split at hfs <;> simp at hfs
  | cons f fs =>
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at hfs; exact ⟨fs, hfs.2⟩

theorem FnStack.env {t : Tid} {e : EnvFrame} {st : List CallFrame} (h : FnStack t (.env e :: st)) :
    t = Tid.root ∧ e = EnvFrame.start ∧ st = [] := by
  obtain ⟨fs, hfs⟩ := h
  cases fs with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hfs
    unfold botStack rootStack at hfs
    split at hfs
    next hr => simp at hfs; exact ⟨hr, hfs.1, hfs.2⟩
    next => simp at hfs
  | cons f fs => simp at hfs

theorem quiet_accViews {q : Ptr} {n : Nat} {wr upd : Bool} {md : AccMode} {g : Nat} :
    QuietV (accViews q n wr upd md g) := by
  intro v hv
  simp only [accViews, List.mem_map] at hv
  obtain ⟨j, -, rfl⟩ := hv
  rfl

theorem winStepV_in_none {q : WinQ} {w g : Nat} (hr : q.root = none) (hs : q.start = some g) :
    winStepV m f₀ once q (.winIn w g) { q with root := some g } := by
  simp [winStepV, hr, hs]

theorem winStepV_in_some {q : WinQ} {w g r : Nat} (hr : q.root = some r) (hg : g ∈ m.fnClosure r) :
    winStepV m f₀ once q (.winIn w g) q := by
  simp [winStepV, hr, hg]

end Facts

section KindFacts
variable {pick : Pick} {m : Module} {f₀ : FnId} {once : Bool} {i : Tid} {q : WinQ}

theorem winCtl_some {r : FnId} {s : StG (GMem pick)} {c : TCtlG (GMem pick)} (hr : q.root = some r)
    (hsh : ShapeC m f₀ i s c) (hwf : CtlWfE m c) (hni : ∀ su, c ≠ .init su)
    (hgo : once = true → r = f₀ → GivenOk m f₀ q.given c)
    (hfs : ∀ fs, ctlFns c = some fs → ∀ g ∈ fs, g ∈ m.fnClosure r) : WinCtl m f₀ once i q s c :=
  ⟨hsh, hwf, (fun h => by rw [hr] at h; cases h), (fun r' hr' => by rw [hr] at hr'; cases hr'; exact ⟨hni, hfs⟩),
    fun ho hr' => by rw [hr] at hr'; cases hr'; exact hgo ho rfl⟩

theorem root_some {s : StG (GMem pick)} {c : TCtlG (GMem pick)} (hw : WinCtl m f₀ once i q s c)
    (hni : ∀ su, c ≠ .init su)
    (hnc : ∀ ct g, c = .mach (.call ct (botStack i)) → ct.code = .fn g → False) :
    ∃ r, q.root = some r := by
  cases hroot : q.root with
  | some r => exact ⟨r, rfl⟩
  | none =>
    rcases hw.2.2.1 hroot with ⟨su, h, -⟩ | ⟨ct, g, h, hg, -⟩
    · exact absurd h (hni su)
    · exact (hnc ct g h hg).elim

theorem atOk_keep {O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : Event → Option O} (hS : WinSigs sm race obs pick m) {c : TCtlG (GMem pick)}
    {st₀ : StG (GMem pick)} (hsp : m.spawns = true) (hfr : m.SumFrag = true) (hk : CtlKind m c)
    (h : AtOk i st₀) (hni : ∀ su, c ≠ .init su := by intro _ h; cases h) :
    StepCtl pick m i c st₀ fun _ s₁ => AtOk i s₁ :=
  fun o x l nx s₁ hr hi =>
    ctl_atexit_keep hsp hfr hk (fun su h => absurd h (hni su)) (h hi) o x l nx s₁ hr

theorem stepCtl_and {c : TCtlG (GMem pick)} {st : StG (GMem pick)}
    {Q R : NxC pick → StG (GMem pick) → Prop} (h1 : StepCtl pick m i c st Q)
    (h2 : StepCtl pick m i c st R) : StepCtl pick m i c st fun nx s => Q nx s ∧ R nx s :=
  fun o x l nx s₁ hr => ⟨h1 o x l nx s₁ hr, h2 o x l nx s₁ hr⟩

theorem CtlWfE.wfs {c : TCtlG (GMem pick)} (h : CtlWfE m c)
    (h1 : ∀ e, c = .mach (.exec (.env e) []) → e.exit = none)
    (h2 : ∀ ct st f, c = .mach (.call ct st) → ct.code = .fn f → m.funcs[f]? = none → False) :
    CtlWfS m c := by
  rcases h with h | ⟨e, rfl, he⟩ | ⟨ct, st, f, rfl, hc, hf, -⟩
  · exact h
  · exact absurd (h1 e rfl) he
  · exact (h2 ct st f rfl hc hf).elim

theorem CtlWfE.site {ct : CallTarget} {st : List CallFrame}
    (h : CtlWfE m (.mach (.call ct st) : TCtlG (GMem pick))) :
    ct.site.mem.splitsArgmem = false := by
  rcases h with ⟨⟨-, h⟩, -⟩ | ⟨e, h, -⟩ | ⟨ct', st', f, h, -, -, hs⟩
  · exact h
  · cases h
  · cases h; exact hs

/-- A call target of a function, from a site that does not split `argmem`, is `CtlWfE`. -/
theorem ctlWfE_call_fn {ct : CallTarget} {st : List CallFrame} {f : FnId} (hc : ct.code = .fn f)
    (hs : ct.site.mem.splitsArgmem = false) (hst : ∀ g ∈ st, FrameWf m g) :
    CtlWfE m (.mach (.call ct st) : TCtlG (GMem pick)) := by
  cases hf : m.funcs[f]? with
  | none => exact .inr (.inr ⟨ct, st, f, rfl, hc, hf, hs⟩)
  | some fn => exact .inl ⟨⟨.inl ⟨f, fn, hc, hf⟩, hs⟩, hst⟩

/-- **A function's entry is well-formed**: at the entry block of a function of the module (a call
of no function has no step). -/
theorem ctl_call_wf {st₀ : StG (GMem pick)} (hsp : m.spawns = true) (hen : m.entryBlocks = true)
    {ct : CallTarget} {st : List CallFrame} {g : FnId} (hg : ct.code = .fn g)
    (hwe : CtlWfE m (.mach (.call ct st) : TCtlG (GMem pick))) :
    StepCtlN pick m i (.mach (.call ct st)) st₀ fun nx => ∀ fr,
      nx = .cont (.mach (.exec (.fn fr) st)) → fr.fn = g → fr.blk = 0 → fr.pc = 0 →
        CtlWfS m (.mach (.exec (.fn fr) st) : TCtlG (GMem pick)) := by
  cases hfn : m.funcs[g]? with
  | none =>
    refine stepCtlN_mach hsp rfl (P := fun _ => False) (fun _ => ?_) fun nx h => ?_
    · rw [mstep_call]; exact Yields.map (init_fn_none_y hg hfn) fun _ h => h
    · rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h.elim
  | some fn =>
    have hw := hwe.wfs (fun _ h => by cases h) fun ct' st' f h hc hf => by
      cases h; rw [hg] at hc; cases hc; rw [hfn] at hf; cases hf
    have hpos := entry_of hen g fn hfn
    intro o x l nx s₁ hr fr _ h1 h2 h3
    exact ⟨⟨fn, fn.blocks[0], by rw [h1]; exact hfn, by rw [h2]; exact Array.getElem?_eq_getElem hpos,
      by rw [h3]; exact Nat.zero_le _⟩, hw.2⟩

end KindFacts

/-! ## A spawned thread's set-up -/

section ChildSetUp
variable {pick : Pick} {m : Module} {f₀ : FnId} {once : Bool}

/-- **`pure` is injective in the semantic monad**: its run returns the value. -/
theorem mg_pure_inj {α : Type} {a b : α} (s : StG (GMem pick))
    (h : (pure a : MG (GMem pick) α) = pure b) : a = b := by
  have e := congrArg (fun x : MG (GMem pick) α => x.run ⟨fun _ => 0, fun _ => 0⟩ s) h
  simpa using e

/-- **A spawned thread's start control names its start call** (`childCtl` is injective). -/
theorem childCtl_inj {s : StG (GMem pick)} {ct ct' : CallTarget}
    (h : childCtl s ct = childCtl s ct') : ct = ct' := by
  unfold childCtl at h
  split at h
  · exact mg_pure_inj s (TCtlG.init.inj h)
  · simpa using h

/-- **A spawned thread's set-up keeps the address table's functions** (it sets only the thread's
`errno` object; `ctl_init_child`'s consequence, restated here because `CtlChild` imports this
module through `ThrKeep`). -/
theorem ctl_initChild_addrs {i : Tid} {st₀ : StG (GMem pick)} {ct : CallTarget}
    (hsp : m.spawns = true) (hi : i ≠ .root) (hA : AddrsOk st₀.addrs) :
    StepCtl pick m i (.init (pure ct)) st₀ fun _ s₁ => AddrsOk s₁.addrs := by
  refine stepCtl_of_inv hsp (fun s => AddrsOk s.addrs) (fun _ => hA) ?_
  letI : Who := Who.ofTid i
  have hx : ∀ {α : Type} {x : MG (GMem pick) α}, Fixes StG.nonHeap x →
      HT (fun s : StG (GMem pick) => AddrsOk s.addrs) x (fun _ s => AddrsOk s.addrs) :=
    fun hf o s l a s₁ hp hr => by
      show AddrsOk s₁.addrs; rw [ht_fix hf s.addrs o s l a s₁ rfl hr]; exact hp
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s : StG (GMem pick) => AddrsOk s.addrs) ?_ fun s ⟨s0, h, hs⟩ => by
    subst hs; exact h
  dsimp only
  rw [map_eq_pure_bind]
  refine HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  rw [initStep_eq_child _ hi]
  refine HT.bind (hx ?_) fun _ =>
    HT.bind (Q := fun _ s => AddrsOk s.addrs) (HT.pure' fun _ h => h) fun _ =>
    HT.bind (Q := fun _ s => AddrsOk s.addrs) ?_ fun _ => HT.pure' fun _ h => h
  · unfold errnoNew; exact Fixes.bind fixes_chooseInt fun _ => LHeapFrame.access _ _
  · unfold errnoInit
    refine HT.bind (hx (fixes_choose _)) fun _ => HT.bind (hx (LHeapFrame.access _ _)) fun _ => ?_
    exact fun _ s _ _ _ hp hr => by cases hr; exact hp

/-- **Reads compose.** -/
theorem reads_append {q q' q'' : WinQ} {as bs : List LView}
    (h1 : (winAutoV m f₀ once).Reads q as q') (h2 : (winAutoV m f₀ once).Reads q' bs q'') :
    (winAutoV m f₀ once).Reads q (as ++ bs) q'' := by
  induction h1 with
  | nil => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

/-- **A quiet signature, then one view `winAuto` steps over**, is read in every sublist. -/
theorem steppable_quiet_append {q q' : WinQ} {A : List LView} {v : LView} (hA : QuietV A)
    (h : winStepV m f₀ once q v q') : Steppable m f₀ once q (A ++ [v]) := by
  intro ws hs
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.sublist_append_iff.mp hs
  have hq := winAutoV_reads_quiet (m := m) (f₀ := f₀) (once := once) (q := q) (quietV_sublist hA h1)
  rcases r₂ with _ | ⟨w, _ | ⟨w', ws⟩⟩
  · exact ⟨q, by rw [List.append_nil]; exact hq⟩
  · have hw := h2.subset (List.mem_singleton_self w)
    rw [List.mem_singleton] at hw
    subst hw
    exact ⟨q', reads_append hq (.cons h (.nil _))⟩
  · have hl := h2.length_le
    simp at hl

end ChildSetUp

/-! ## The kinds of controls -/

section Kinds
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)
variable {pick : Pick} {m : Module} {f₀ : FnId} {once : Bool} {i : Tid} {th : ThrG pick} {q : WinQ}

theorem kind_init (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    (hen : m.entryBlocks = true) {su : MG (GMem pick) CallTarget} (hat : th.status = .run (.init su)) (hq : WinQOk m f₀ i q)
    (hw : WinCtl m f₀ once i q th.st (.init su)) : KindOk sm race obs m f₀ once i th q (.init su) := by
  obtain ⟨hsh, -, hn, hs, -⟩ := hw
  have hrn : q.root = none := by
    cases h : q.root with
    | none => rfl
    | some r => exact absurd rfl ((hs r h).1 _)
  rcases hsh with ⟨hroot, hat0, args, rfl⟩ | ⟨hne, hA, ct, rfl, hcc⟩
  · refine kindOk_quiet sm race obs (sig_init sm race obs hsp hroot hat rfl) ?_
      (stepCtl_and (stepCtl_and (ctl_init (i := i) (st₀ := th.st) hsp)
        (ctl_init_addrs' hsp hroot))
        (ctl_atexit_keep (c := .init (entrySetup m f₀ args)) hsp hfr trivial
          (fun su h => ⟨f₀, args, by cases h; rfl⟩) (hat0 hroot))) ?_
    · intro vs hv v hv'
      obtain ⟨c, g, rfl⟩ := hv v hv'
      rfl
    · rintro nx s₁ ⟨⟨hnx, hA⟩, hax⟩
      rw [ite_eq_left hroot] at hnx
      subst hnx
      refine ⟨?_, fun _ _ _ _ h => by cases h⟩
      exact ⟨⟨⟨[], by simp [botStack, hroot]⟩, hA, (fun _ => hax), .inl ⟨f₀, rfl⟩⟩,
        ctlWfE_call_fn rfl rfl (root_wf hsp),
        (fun _ => .inr ⟨{ code := .fn f₀, args }, f₀, by simp [botStack, hroot], rfl, hq.2.1 hroot⟩),
        (fun r h => by rw [hrn] at h; cases h), (fun _ h => by rw [hrn] at h; cases h)⟩
  · obtain ⟨ct₁, g, hsu₁, hg, hstart⟩ :
        ∃ ct₁ g, (pure ct : MG (GMem pick) CallTarget) = pure ct₁ ∧ ct₁.code = .fn g ∧
          q.start = some g := by
      rcases hn hrn with ⟨su', h, hct⟩ | ⟨ct', g', h, -, -⟩
      · cases h; exact hct hne
      · cases h
    obtain rfl := mg_pure_inj th.st hsu₁
    obtain ⟨g₀, fn, arg, -, rfl⟩ := hcc
    refine kindOk_quiet sm race obs (sig_init_pure sm race obs hsp hat) ?_
      (stepCtl_and (ctl_init_pure (i := i) (st₀ := th.st) hsp) (ctl_initChild_addrs hsp hne hA)) ?_
    · intro vs hv v hv'
      obtain ⟨c, g, rfl⟩ := hv v hv'
      rfl
    · rintro nx s₁ ⟨hnx, hA1⟩
      rw [ite_eq_right hne] at hnx
      subst hnx
      refine ⟨?_, fun _ _ _ _ h => by cases h⟩
      exact ⟨⟨⟨[], by simp [botStack, hne]⟩, hA1, (fun h => absurd h hne), .inl ⟨g₀, rfl⟩⟩,
        ctlWfE_call_fn rfl rfl (fun _ h => by cases h),
        (fun _ => .inr ⟨_, g, by simp [botStack, hne], hg, hstart⟩),
        (fun r h => by rw [hrn] at h; cases h), (fun _ h => by rw [hrn] at h; cases h)⟩

theorem kind_call_fn (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true) (hen : m.entryBlocks = true)
    (hq : WinQOk m f₀ i q) {ct : CallTarget} {st : List CallFrame}
    {g : FnId} (hat : th.status = .run (.mach (.call ct st))) (hg : ct.code = .fn g)
    (hw : WinCtl m f₀ once i q th.st (.mach (.call ct st)))
    (hea : th.st.errnoArg ct.args = false) :
    KindOk sm race obs m f₀ once i th q (.mach (.call ct st)) := by
  obtain ⟨⟨hfs, hA, hat0, -⟩, hwe, hn, hs, hgo⟩ := hw
  have hQ := stepCtl_and (stepCtl_and (stepCtl_and
    (ctl_enter_fn (i := i) (st₀ := th.st) (st := st) hsp hg)
    (ctl_enter_fn_state hsp hg (varargs_of_frag hfr g)))
    (atOk_keep hS hsp hfr (c := .mach (.call ct st)) trivial hat0)) (ctl_call_wf hsp hen hg hwe)
  have key : ∀ w, ∃ q', winStepV m f₀ once q (.winIn w g) q' ∧ ∀ s₁ fr,
      fr.fn = g → ShapeC m f₀ i s₁ (.mach (.exec (.fn fr) st) : TCtlG (GMem pick)) →
      CtlWfE m (.mach (.exec (.fn fr) st) : TCtlG (GMem pick)) →
      WinCtl m f₀ once i q' s₁ (.mach (.exec (.fn fr) st)) := by
    intro w
    cases hroot : q.root with
    | none =>
      rcases hn hroot with ⟨su, h, -⟩ | ⟨ct', g', h, hg', hst⟩
      · cases h
      · simp only [TCtlG.mach.injEq, MState.call.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hg] at hg'; cases hg'
        have hg0 : q.given = [] := by
          cases hgv : q.given with
          | nil => rfl
          | cons x xs =>
            have := hq.1.2 (by rw [hgv]; exact List.cons_ne_nil _ _)
            rw [hroot] at this; cases this
        refine ⟨_, winStepV_in_none hroot hst, fun s₁ fr hfr1 hsh hwf' => ?_⟩
        refine winCtl_some (once := once) (r := g) rfl hsh hwf' (fun _ h => by cases h)
          (fun _ hr0 => by
            show GivenOk m f₀ q.given _
            rw [hg0]
            exact givenOk_start (framesFns_botStack i) (hfr1.trans hr0))
          fun fs hfs' x hx => ?_
        simp only [ctlFns, framesFns_fn, framesFns_botStack, Option.some.injEq] at hfs'
        subst hfs'
        rw [List.mem_singleton] at hx; subst hx; rw [hfr1]; exact Module.mem_fnClosure_self m g
    | some r =>
      have hall := (hs r hroot).2 _ rfl
      rw [hg] at hall
      refine ⟨q, winStepV_in_some hroot (hall g (by simp [codeFn?])), fun s₁ fr hfr1 hsh hwf' => ?_⟩
      refine winCtl_some (once := once) hroot hsh hwf' (fun _ h => by cases h)
        (fun ho hr0 => givenOk_enter (hgo ho (hroot.trans (congrArg some hr0))) hg hfr1)
        fun fs hfs' x hx => ?_
      simp only [ctlFns, framesFns_fn, Option.some.injEq] at hfs'
      subst hfs'
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hfr1]; exact hall g (by simp [codeFn?])
      · exact hall x (by simp [codeFn?, hx])
  refine ⟨_, _, sig_enter sm race obs hsp hrt (varargs_of_frag hfr g) hat hg hwe.site hea, hQ, ?_, ?_⟩
  · rintro nx s₁ vs ⟨⟨⟨⟨fr, rfl, hfr1, hfr2, hfr3⟩, hA1, -, -, -⟩, hax⟩, hwf⟩ hv -
    rw [List.mem_singleton] at hv; subst hv
    obtain ⟨q', hstep, hq'⟩ := key (th.st.mem.mem.nwin + 1)
    refine ⟨q', .cons hstep (.nil _), hq' s₁ fr hfr1 ⟨hfs, hA1 ▸ hA, hax⟩
      (.inl (hwf fr rfl hfr1 hfr2 hfr3)),
      fun _ _ _ _ h => by cases h⟩
  · intro vs hv
    rw [List.mem_singleton] at hv; subst hv
    obtain ⟨q', hstep, -⟩ := key (th.st.mem.mem.nwin + 1)
    exact steppable_single hstep

theorem kind_call_decl (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true) (hen : m.entryBlocks = true)
    {ct : CallTarget} {st : List CallFrame} {d : DeclId} (hat : th.status = .run (.mach (.call ct st))) (hd : ct.code = .decl d)
    (hdc : DeclCallOk m th.st.addrs d ct.args st)
    (hw : WinCtl m f₀ once i q th.st (.mach (.call ct st))) :
    KindOk sm race obs m f₀ once i th q (.mach (.call ct st)) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by
    simp only [TCtlG.mach.injEq, MState.call.injEq] at h
    obtain ⟨rfl, -⟩ := h; rw [hd] at hg; cases hg
  obtain ⟨⟨hfs, hA, hat0, -⟩, hwe, -, hs, hgo⟩ := hw
  have hwfs := hwe.wfs (fun _ h => by cases h) fun ct' st' f h hc _ => by
    cases h; rw [hd] at hc; cases hc
  obtain ⟨dc, hdc0⟩ : ∃ dc, m.decls[d]? = some dc := by
    rcases hwfs.1.1 with ⟨f, fn, hc, -⟩ | ⟨d', dc, hc, hdc'⟩
    · rw [hd] at hc; cases hc
    · rw [hd] at hc; cases hc; exact ⟨dc, hdc'⟩
  have hall := (hs r hroot).2 _ rfl
  refine kindOk_quiet sm race obs (sig_enter_decl sm race obs hsp hat hd)
    (fun _ h => quiet_nil h)
    (stepCtl_and (stepCtl_and
      (ctl_enter_decl (i := i) (st₀ := th.st) (st := st) hsp hd) (ctl_keep_decl hsp hd))
      (atOk_keep hS hsp hfr (c := .mach (.call ct st)) trivial hat0)) ?_
  rintro nx s₁ ⟨⟨⟨e, rfl, he1, he2, he3, he4⟩, hk1, -, -, -⟩, hax⟩
  have hdce : m.decls[e.decl]? = some dc := by rw [he1]; exact hdc0
  refine ⟨?_, fun _ _ _ _ h => by cases h⟩
  refine winCtl_some (once := once) hroot (.inl ⟨hfs, hk1 ▸ hA, hax, he4, he3, ?_, ⟨dc, hdce⟩⟩)
    (.inl ⟨⟨⟨dc, hdce⟩, he3, he4⟩, hwfs.2⟩)
    (fun _ h => by cases h) (fun ho hr0 => givenOk_decl (hgo ho (hroot.trans (congrArg some hr0))) hd)
    fun fs hfs' x hx => ?_
  · rw [he1, he2, hk1]; exact hdc
  · simp only [ctlFns, framesFns_env, Option.some.injEq] at hfs'
    subst hfs'
    exact hall x (by simp [hd, codeFn?, hx])

theorem kind_ret (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    (hen : m.entryBlocks = true) {r₀ : Ret} {st : List CallFrame} (hat : th.status = .run (.mach (.ret r₀ st)))
    (hw : WinCtl m f₀ once i q th.st (.mach (.ret r₀ st))) :
    KindOk sm race obs m f₀ once i th q (.mach (.ret r₀ st)) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by cases h
  obtain ⟨⟨⟨v, rfl⟩, hsh⟩, hwe, -, hs, hgo⟩ := hw
  have hwfs := hwe.wfs (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  have hall := (hs r hroot).2 _ rfl
  have hsig := sig_resume sm race obs (i := i) hsp hat (fun e h => by cases h)
  match st, hsh, hall, hwfs, hgo with
  | [], _, _, _, _ =>
    exact kindOk_quiet sm race obs hsig (fun _ h => quiet_nil h) (ctl_end hsp)
      fun nx s₁ ⟨_, h⟩ => by subst h; exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
  | .fn fr :: st', hsh, hall, hwfs, hgo =>
    obtain ⟨hfs, hA, hat0⟩ := hsh.resolve_right (fun h => List.cons_ne_nil _ _ h)
    obtain ⟨hk, fn, bk, hfn, hbk, hlt⟩ := hwfs.2 _ List.mem_cons_self
    refine kindOk_quiet sm race obs hsig (fun _ h => quiet_nil h)
      (stepCtl_and (stepCtl_and (stepCtl_and (ctl_resume (i := i) (st₀ := th.st) hsp)
        (ctl_keep_resume hsp))
        (atOk_keep hS hsp hfr (c := .mach (.ret (.ret v) (.fn fr :: st'))) trivial hat0))
        (ctl_resume_any hsp)) ?_
    rintro nx s₁ ⟨⟨⟨⟨fr', rfl, hf1, hres⟩, hk1⟩, hax⟩, hany⟩
    have hwf : CtlWfS m (.mach (.exec (.fn fr') st') : TCtlG (GMem pick)) := by
      rcases hany with ⟨fr'', h, -, h2, -⟩ | ⟨e, -, h⟩
      · cases h
        rcases h2 with ⟨-, h3, h4⟩ | ⟨n, u, hk', -⟩
        · exact ⟨⟨fn, bk, by rw [hf1]; exact hfn, by rw [h3]; exact hbk, by rw [h4]; exact hlt⟩,
            fun g hg => hwfs.2 g (List.mem_cons_of_mem _ hg)⟩
        · rw [hk] at hk'; cases hk'
      · cases h
    refine ⟨?_, fun _ _ _ _ h => by cases h⟩
    refine winCtl_some (once := once) hroot ⟨hfs.tail, hk1.1 ▸ hA, hax⟩ (.inl hwf) (fun _ h => by cases h)
      (fun ho hr0 => givenOk_resume (hgo ho (hroot.trans (congrArg some hr0)))
        (hwfs.2 _ List.mem_cons_self).1 hf1 hres)
      fun fs hfs' x hx => ?_
    simp only [ctlFns, framesFns_fn, Option.some.injEq] at hfs'
    subst hfs'
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hf1]; exact hall _ (by rw [framesFns_fn]; exact List.mem_cons_self)
    · exact hall _ (by rw [framesFns_fn]; exact List.mem_cons_of_mem _ hx)
  | .env e :: st', hsh, hall, hwfs, _ =>
    obtain ⟨hfs, hA, hat0⟩ := hsh.resolve_right (fun h => List.cons_ne_nil _ _ h)
    obtain ⟨hri, he, rfl⟩ := hfs.env
    refine kindOk_quiet sm race obs hsig (fun _ h => quiet_nil h)
      (stepCtl_and (ctl_resume_env (i := i) (st₀ := th.st) hsp)
        (atOk_keep hS hsp hfr (c := .mach (.ret (.ret v) [.env e])) trivial hat0)) ?_
    rintro nx s₁ ⟨hnx, hax⟩
    rcases hnx with ⟨e', rfl, -, hex⟩ | ⟨-, ⟨p, hp⟩, -⟩
    · have hex' : e'.exit = some .main ∨ ∃ w, e'.exit = some (.ret w) := by
        subst he
        rcases hex with h | ⟨-, w, hw, h⟩
        · exact .inl h
        · exact .inr ⟨w, h⟩
      have hne : e'.exit ≠ none := by
        rcases hex' with h | ⟨w, h⟩ <;> rw [h] <;> exact Option.some_ne_none _
      refine ⟨?_, fun _ _ _ _ h => by cases h⟩
      refine winCtl_some (once := once) hroot (.inr ⟨hri, hax, rfl, hex'⟩) (.inr (.inl ⟨e', rfl, hne⟩))
        (fun _ h => by cases h) (fun _ _ => trivial)
        fun fs hfs' x hx => ?_
      simp only [ctlFns, framesFns_env, Option.some.injEq] at hfs'
      subst hfs'; cases hx
    · cases hp

theorem sig_answer_any (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) {a : ThreadAnswer}
    {e : EnvFrame} {st : List CallFrame} (hat : th.status = .run (.answer a e st)) :
    MoveSigP sm race obs pick m i th QuietV := by
  have hq : ∀ g (vs : List LView), (vs = [] ∨ ∃ q, vs = accViews q 8 true false .na g) →
      QuietV vs := by
    rintro g vs (rfl | ⟨q, rfl⟩)
    · intro v hv; cases hv
    · exact quiet_accViews
  cases a with
  | created n => exact MoveSigP.mono sm race obs (sig_created_any sm race obs hsp hat) (hq _)
  | failed => exact MoveSigP.mono sm race obs (sig_failed_any sm race obs hsp hat) (hq _)
  | joined r => exact MoveSigP.mono sm race obs (sig_joined_any sm race obs hsp hat) (hq _)

/-- **The start frame's exit processing** (an exit pending): nothing (`exitStep` runs no access
before a handler's call). -/
theorem sig_exitFrame (hsp : m.spawns = true) {e : EnvFrame} {st : List CallFrame}
    (hat : th.status = .run (.mach (.exec (.env e) st))) (hex : e.exit ≠ none) :
    MoveSig sm race obs pick m i th [[]] := by
  obtain ⟨how, hhow⟩ := Option.ne_none_iff_exists'.mp hex
  refine Ctl.moveSig_nil sm race obs hsp hat (by simp [threadCallAt?, hhow]) fun x => ?_
  letI : Who := Who.ofTid i
  rw [mstep_exec]
  refine OpsAt.map ?_
  show QuietAt (envStep (H := GMem pick) {} m e) _
  unfold envStep
  simp only [hhow]
  unfold exitStep
  ctl_walk

theorem kind_answer (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    {a : ThreadAnswer} {e : EnvFrame} {st : List CallFrame} (hat : th.status = .run (.answer a e st))
    (hw : WinCtl m f₀ once i q th.st (.answer a e st)) :
    KindOk sm race obs m f₀ once i th q (.answer a e st) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by cases h
  obtain ⟨⟨hfs, hA, hat0⟩, hwe, -, hs, hgo⟩ := hw
  have hwfs := hwe.wfs (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  have hall := (hs r hroot).2 _ rfl
  refine kindOk_quiet sm race obs (sig_answer_any sm race obs hS hsp hat) (fun _ h => h)
    (stepCtl_and (stepCtl_and (ctl_answer (i := i) (st₀ := th.st) (st := st) hsp)
      ctl_answer_addrs)
      (atOk_keep hS hsp hfr (c := .answer a e st) trivial hat0)) ?_
  rintro nx s₁ ⟨⟨⟨v, rfl⟩, hk1⟩, hax⟩
  refine ⟨?_, fun _ _ _ _ h => by cases h⟩
  exact winCtl_some (once := once) hroot ⟨⟨v, rfl⟩, .inl ⟨hfs, hk1 ▸ hA, hax⟩⟩ (.inl ⟨⟨v, rfl⟩, hwfs.2⟩)
    (fun _ h => by cases h) (fun ho hr0 => hgo ho (hroot.trans (congrArg some hr0)))
    fun fs hfs' x hx => by
      simp only [ctlFns, Option.some.injEq] at hfs'; subst hfs'; exact hall x hx

theorem kind_exit_frame (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) {e : EnvFrame}
    {st : List CallFrame} (hat : th.status = .run (.mach (.exec (.env e) st))) (hri : i = Tid.root)
    (hat0 : AtOk i th.st) (hst : st = []) (hex : e.exit = some .main ∨ ∃ v, e.exit = some (.ret v))
    (hw : WinCtl m f₀ once i q th.st (.mach (.exec (.env e) st))) :
    KindOk sm race obs m f₀ once i th q (.mach (.exec (.env e) st)) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by cases h
  subst hst
  have hsig : MoveSigP sm race obs pick m i th QuietV :=
    MoveSigP.mono sm race obs (sig_exitFrame sm race obs hsp hat (by
      rcases hex with h | ⟨v, h⟩ <;> rw [h] <;> exact Option.some_ne_none _)) fun _ h => quiet_nil h
  rcases hex with hm | ⟨v, hv⟩
  · exact kindOk_quiet sm race obs hsig (fun _ h => h)
      (ctl_exitMain' (i := i) (st₀ := th.st) (st := []) hsp hm) fun _ _ h => h.elim
  · refine kindOk_quiet sm race obs hsig (fun _ h => h) (ctl_exitRet (i := i) (st := []) hsp hv (hat0 hri)) ?_
    rintro nx s₁ rfl
    refine ⟨?_, fun _ _ _ _ h => by cases h⟩
    exact winCtl_some (once := once) hroot ⟨⟨v, rfl⟩, .inr rfl⟩ (.inl ⟨⟨v, rfl⟩, fun _ h => by cases h⟩)
      (fun _ h => by cases h) (fun _ _ => trivial)
      fun fs hfs' x hx => by
        simp only [ctlFns, Option.some.injEq] at hfs'; subst hfs'; simp [framesFns] at hx

theorem sig_exec_fn (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true)
    (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true) (hnr : NoRoot th.st) {fr : FnFrame} {st : List CallFrame}
    (hat : th.status = .run (.mach (.exec (.fn fr) st)))
    (hkind : CtlKind m (.mach (.exec (.fn fr) st) : TCtlG (GMem pick))) :
    MoveSigP sm race obs pick m i th QuietV := by
  have hatf : AtFrame th fr st := hat
  have hnil : ∀ vs, vs ∈ [([] : List LView)] → QuietV vs := fun _ h => quiet_nil h
  rcases hkind with ⟨ins, hins, hif⟩ | ⟨tm, htm, htf⟩
  · cases ins
    case load t p al vol md ao sp =>
      simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
      obtain ⟨rfl, hn⟩ := hif
      refine MoveSigP.mono sm race obs (sig_load_any sm race obs hsp hatf hins hn) fun vs hv => ?_
      rcases hv with rfl | ⟨q, rfl⟩
      · intro v hv; cases hv
      all_goals exact quiet_accViews
    case store t v p al vol ao sp =>
      simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
      obtain ⟨rfl, hn⟩ := hif
      refine MoveSigP.mono sm race obs (sig_store_any sm race obs hsp hatf hins hn) fun vs hv => ?_
      rcases hv with rfl | ⟨q, rfl⟩
      · intro v hv; cases hv
      all_goals exact quiet_accViews
    case atomicrmw op t p v al vol a sp =>
      simp only [Inst.inFrag, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hif
      obtain ⟨rfl, hn⟩ := hif
      refine MoveSigP.mono sm race obs (sig_rmw_any sm race obs hsp hatf hins hn) fun vs hv => ?_
      rcases hv with rfl | ⟨q, rfl | rfl⟩
      · intro v hv; cases hv
      all_goals exact quiet_accViews
    case alloca t cw n al sd => exact MoveSigP.mono sm race obs (sig_alloca sm race obs hsp hatf hins) hnil
    case bin op fl w a b ln => exact MoveSigP.mono sm race obs (sig_bin sm race obs hsp hatf hins) hnil
    case icmp pr ss t a b => exact MoveSigP.mono sm race obs (sig_icmp sm race obs hsp hatf hins) hnil
    case call c =>
      simp only [Inst.inFrag] at hif
      unfold Call.inFrag at hif
      simp only [Bool.and_eq_true, List.all_eq_true] at hif
      obtain ⟨⟨hcl, hc⟩, -⟩ := hif
      have hc' : ∀ a ∈ c.args, a.attrs.byval = none ∧ a.attrs.writable = false := by
        intro a ha
        have := hc a ha
        simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none,
          Bool.not_eq_true'] at this
        exact this
      refine MoveSigP.mono sm race obs (sig_call sm race obs hsp hatf hins hc' (fun j hj => ?_)
        (SumFrag.params hfr)) hnil
      rw [hj] at hcl
      cases hcl
    all_goals simp [Inst.inFrag] at hif
  · cases tm
    case br j => exact MoveSigP.mono sm race obs (sig_br sm race obs hsp hatf htm) hnil
    case condBr c j₁ j₂ => exact MoveSigP.mono sm race obs (sig_condBr sm race obs hsp hatf htm) hnil
    case ret o =>
      have hw : th.st.mem.mem.wins.headD 0 = 0 := by
        cases h : th.st.mem.mem.wins with
        | nil => rfl
        | cons w ws => exact hnr.2 w (by rw [h]; exact List.mem_cons_self)
      exact MoveSigP.mono sm race obs (sig_ret sm race obs hsp hatf htm hrt hw) fun vs hv => by
        rw [List.mem_singleton] at hv; subst hv
        split
        · intro v hv; cases hv
        · intro v hv; rw [List.mem_singleton] at hv; subst hv; rfl
    all_goals simp [Term.inFrag] at htf

/-- **A frame step keeps the address table**: `ctl_keep_bin`, `ctl_keep_icmp`, `ctl_keep_br`,
`ctl_ret_state`, and `ctl_inst_addrs` for the other instructions. -/
theorem addrs_exec (hS : WinSigs sm race obs pick m) (hsp : m.spawns = true) {fr : FnFrame}
    {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hkind : CtlKind m (.mach (.exec (.fn fr) st) : TCtlG (GMem pick))) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  rcases hkind with ⟨ins, hia, hin⟩ | ⟨tm, ht, htm⟩
  · by_cases hb : ∃ op fl w a b ln, ins = .bin op fl w a b ln
    · obtain ⟨op, fl, w, a, b, ln, rfl⟩ := hb
      exact StepCtl.mono (ctl_keep_bin hsp hia) fun _ _ h => h.1
    by_cases hc : ∃ pr ss t a b, ins = .icmp pr ss t a b
    · obtain ⟨pr, ss, t, a, b, rfl⟩ := hc
      exact StepCtl.mono (ctl_keep_icmp hsp hia) fun _ _ h => h.1
    exact ctl_inst_addrs hia hin (fun op fl w a b ln h => hb ⟨op, fl, w, a, b, ln, h⟩)
      (fun pr ss t a b h => hc ⟨pr, ss, t, a, b, h⟩)
  · cases htk : tm <;> rw [htk] at htm <;> simp only [Term.inFrag] at htm <;> rw [htk] at ht
    all_goals try (exact absurd htm (by decide))
    · exact StepCtl.mono (ctl_keep_br hsp ht (.inl ⟨_, rfl⟩)) fun _ _ h => h.1
    · exact StepCtl.mono (ctl_keep_br hsp ht (.inr ⟨_, _, _, rfl⟩)) fun _ _ h => h.1
    · exact fun o' x l nx s₁ hr => (ctl_ret_state hsp ht o' x l nx s₁ hr).1

theorem no_term {fr : FnFrame} {st : List CallFrame}
    (hk : CtlKind m (.mach (.exec (.fn fr) st) : TCtlG (GMem pick))) {tm : Term}
    (h : TermAt m fr tm) (hinf : tm.inFrag = false) : False := by
  obtain ⟨fn, bk, hfn, hbk, hpc, rfl⟩ := h
  rcases hk with ⟨ins, ⟨fn', bk', hfn', hbk', hi⟩, -⟩ | ⟨tm', ⟨fn', bk', hfn', hbk', -, rfl⟩, hf⟩
  · rw [hfn] at hfn'; cases hfn'; rw [hbk] at hbk'; cases hbk'; rw [hpc] at hi; cases hi
  · rw [hfn] at hfn'; cases hfn'; rw [hbk] at hbk'; cases hbk'; rw [hinf] at hf; cases hf

theorem kind_exec_fn (hS : WinSigs sm race obs pick m) (hD : m.RootApart f₀ = true)
    (hW : once = true → m.OneThreadFns f₀ = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hen : m.entryBlocks = true) (hnr : NoRoot th.st) (hq : WinQOk m f₀ i q) {fr : FnFrame} {st : List CallFrame}
    (hat : th.status = .run (.mach (.exec (.fn fr) st)))
    (hw : WinCtl m f₀ once i q th.st (.mach (.exec (.fn fr) st))) :
    KindOk sm race obs m f₀ once i th q (.mach (.exec (.fn fr) st)) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by cases h
  obtain ⟨⟨hfs, hA, hat0⟩, hwe, -, hs, hgo⟩ := hw
  have hwfs := hwe.wfs (fun _ h => by cases h) (fun _ _ _ h => by cases h)
  have hall := (hs r hroot).2 _ rfl
  have hfn : fr.fn ∈ m.fnClosure r := hall _ (by rw [framesFns_fn]; exact List.mem_cons_self)
  have hst : ∀ x ∈ framesFns st, x ∈ m.fnClosure r := fun x hx =>
    hall x (by rw [framesFns_fn]; exact List.mem_cons_of_mem _ hx)
  have hkind := ctlKind_of_wf hfr hwfs.1
  have hcl := root_closed hD hq hroot
  have hgo' : once = true → r = f₀ → GivenOk m f₀ q.given (.mach (.exec (.fn fr) st) : TCtlG (GMem pick)) :=
    fun ho hr0 => hgo ho (hroot.trans (congrArg some hr0))
  refine kindOk_quiet sm race obs (sig_exec_fn sm race obs hS hsp hrt hfr hnr hat hkind) (fun _ h => h)
    (stepCtl_and (stepCtl_and (stepCtl_and (stepCtl_and
      (ctl_exec' (i := i) (st₀ := th.st) (st := st) hsp)
      (addrs_exec sm race obs hS hsp hkind)) (atOk_keep hS hsp hfr hkind hat0))
      (ctlWfS_keep hsp hfr hrt hen (entryOk_of (fun _ h => by cases h)) hwfs))
      (ctl_exec_create_of hsp hfr (beginCallArgs_of_noByval hS.no_byval))) ?_
  rintro nx s₁ ⟨⟨⟨⟨hnx, hA1⟩, hax⟩, hwf'⟩, hcr⟩
  have hA' : AddrsOk s₁.addrs := hA1 ▸ hA
  rcases hnx with ⟨fr', rfl, hpc⟩ | ⟨ct, fr', c, rfl, h1, h2, h3, hcall, hdef, hext, hint⟩ |
    ⟨r', rfl, hret⟩
  · refine ⟨?_, fun _ _ _ _ h => by cases h⟩
    refine winCtl_some (once := once) hroot ⟨hfs, hA', hax⟩ (.inl (hwf'.1.resolve_right (by simp [CtlExit]))) (fun _ h => by cases h)
      (fun ho hr0 => givenOk_next (hgo' ho hr0) hpc)
      fun fs hfs' x hx => ?_
    simp only [ctlFns, framesFns_fn, Option.some.injEq] at hfs'; subst hfs'
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hpc.1]; exact hfn
    · exact hst x hx
  · refine ⟨?_, fun _ _ _ _ h => by cases h⟩
    obtain ⟨hlt, hmem⟩ := callAt_mem hcall
    have hok := callOk_of (RootApart.callsOk hD) hlt hmem
    have hcall' : CallAt m fr' c := callAt_congr hcall h1 h2 h3
    have hfs2 : ∀ fs, ctlFns (.mach (.call ct (.fn fr' :: st)) : TCtlG (GMem pick)) = some fs →
        (∀ x, codeFn? ct.code = some x → x ∈ m.fnClosure r) → ∀ x ∈ fs, x ∈ m.fnClosure r := by
      intro fs hfs' hcode x hx
      simp only [ctlFns, framesFns_fn, Option.some.injEq] at hfs'; subst hfs'
      rcases List.mem_append.mp hx with hx | hx
      · exact hcode x (by simpa using hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [h1]; exact hfn
        · exact hst x hx
    cases hcc : c.callee with
    | defined g =>
      have hcode := hdef g hcc
      refine winCtl_some (once := once) hroot ⟨hfs.cons fr', hA', hax, .inl ⟨g, hcode⟩⟩ (.inl (hwf'.1.resolve_right (by simp [CtlExit])))
        (fun _ h => by cases h)
        (fun ho hr0 => givenOk_call (hgo' ho hr0) h1 h2 h3 (by
          rw [hcode]; exact fun e => notCalled_ne (RootApart.notCalled' hD) hlt hmem hcc (Option.some.inj e))
          (fun hc => call_once (RootApart.notCalled' hD) (oneThread_once (hW ho)) (callAt_frag hfr hcall).1
            (by simp only [hcode, codeFn?, Option.some.injEq] at hc; rw [hcc, hc])))
        fun fs hfs' => hfs2 fs hfs' fun x hx => ?_
      simp only [hcode, codeFn?, Option.some.injEq] at hx; subst hx
      exact closure_step hcl hfn hmem hcc
    | external d =>
      have hcode := hext d hcc
      refine winCtl_some (once := once) hroot
        ⟨hfs.cons fr', hA', hax, .inr ⟨d, hcode, fr', st, c, rfl, hcall', hcc, fun h hh => ?_⟩⟩ (.inl (hwf'.1.resolve_right (by simp [CtlExit])))
        (fun _ h => by cases h)
        (fun ho hr0 => givenOk_call (hgo' ho hr0) h1 h2 h3 (by rw [hcode]; simp [codeFn?]) (by rw [hcode]; simp [codeFn?])) fun fs hfs' => hfs2 fs hfs' fun x hx => by
          simp [hcode, codeFn?] at hx
      intro q' hq'
      rcases hcr ct fr' st rfl c h hcall hh with hp | hp | ⟨q₁, hf1, hq1⟩
      · rw [hq'] at hp; cases hp
      · rw [hq'] at hp; cases hp
      · obtain rfl : q' = q₁ := by rw [hq'] at hq1; simpa using hq1
        rw [hA1]; exact hA h q' hf1
    | intrinsic x => exact (hint x hcc).elim
    | indirect p => simp [Module.callOk, hcc] at hok
  · refine ⟨?_, fun _ _ _ _ h => by cases h⟩
    rcases hret with ⟨o, -, v, rfl⟩ | ⟨e, he⟩
    · refine winCtl_some (once := once) hroot ⟨⟨v, rfl⟩, .inl ⟨hfs, hA', hax⟩⟩ (.inl (hwf'.1.resolve_right (by simp [CtlExit])))
        (fun _ h => by cases h) (fun ho hr0 => givenOk_ret (hgo' ho hr0))
        fun fs hfs' x hx => ?_
      simp only [ctlFns, Option.some.injEq] at hfs'; subst hfs'; exact hst x hx
    · exact (no_term hkind he rfl).elim

theorem kind_exec_env (hS : WinSigs sm race obs pick m) (hD : m.RootApart f₀ = true)
    (hW : once = true → m.OneThreadFns f₀ = true)
    (hsp : m.spawns = true) (hfr : m.SumFrag = true) (hnr : NoRoot th.st) (hq : WinQOk m f₀ i q)
    (hgf : GivenFresh th q)
    {e : EnvFrame} {st : List CallFrame} (hat : th.status = .run (.mach (.exec (.env e) st)))
    (hfs : FnStack i st) (hA : AddrsOk th.st.addrs) (hat0 : AtOk i th.st) (hex : e.exit = none)
    (hsd : e.started = false) (hdc : DeclCallOk m th.st.addrs e.decl e.args st)
    (hdc0 : ∃ dc, m.decls[e.decl]? = some dc)
    (hw : WinCtl m f₀ once i q th.st (.mach (.exec (.env e) st))) :
    KindOk sm race obs m f₀ once i th q (.mach (.exec (.env e) st)) := by
  obtain ⟨r, hroot⟩ := root_some hw (fun _ h => by cases h) fun ct' g h hg => by cases h
  have hall := (hw.2.2.2.1 r hroot).2 _ rfl
  have hwfs := hw.2.1.wfs (fun e' h => by cases h; exact hex) (fun _ _ _ h => by cases h)
  have hgo := hw.2.2.2.2
  obtain ⟨dc, hdcd⟩ := hdc0
  have hwf : CtlWf m (.mach (.exec (.env e) st) : TCtlG (GMem pick)) := ⟨⟨dc, hdcd⟩, hsd, hex⟩
  have hkind := ctlKind_of_wf hfr hwf
  have hif : dc.inFrag = true := by
    obtain ⟨dc', h1, h2⟩ := hkind; rw [hdcd] at h1; cases h1; exact h2
  have htc : threadCallAt? m (.exec (.env e) st) = dc.threadFn?.map fun f => (f, dc, e, st) := by
    simp [threadCallAt?, hex, hsd, hdcd]
  have hendAns : ∀ q' : WinQ, q'.root = some r → ∀ (s₁ : StG (GMem pick)) (e' : EnvFrame) a,
      s₁.addrs = th.st.addrs → AtOk i s₁ →
      (once = true → r = f₀ → GivenOk m f₀ q'.given (.answer a e' st : TCtlG (GMem pick))) →
      WinCtl m f₀ once i q' s₁ (.answer a e' st) := by
    intro q' hr' s₁ e' a hk1 hax hg'
    exact winCtl_some hr' ⟨hfs, hk1 ▸ hA, hax⟩ (.inl ⟨trivial, hwfs.2⟩) (fun _ h => by cases h) hg'
      fun fs hfs' x hx => by
      simp only [ctlFns, Option.some.injEq] at hfs'; subst hfs'
      exact hall x (by rw [framesFns_env]; exact hx)
  cases htf : dc.threadFn? with
  | none =>
    have hb : dc.builtin? = some .printf := by simpa [Decl.inFrag, htf] using hif
    exact kindOk_quiet sm race obs (sig_printf sm race obs hsp hat hdcd hb hex) (fun _ h => quiet_nil h)
      (ctl_printf (i := i) (st₀ := th.st) hsp hdcd hb hsd hex) fun _ _ h => h.elim
  | some f =>
    rw [htf] at htc
    simp only [Option.map_some] at htc
    cases f
    case exit =>
      refine kindOk_quiet sm race obs (MoveSigP.mono sm race obs (sig_exit sm race obs hsp hat htc hnr.2) ?_)
        (fun _ h => h) (ctl_exit (i := i) (st₀ := th.st) hsp htc) ?_
      · intro vs hv v hv'
        rw [List.mem_singleton] at hv; subst hv
        simp only [List.mem_map] at hv'; obtain ⟨w, -, rfl⟩ := hv'; rfl
      · rintro nx s₁ ⟨r', rfl⟩; exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    case join =>
      refine kindOk_quiet sm race obs (sig_join sm race obs hsp hat htc) (fun _ h => quiet_nil h)
        (stepCtl_and (stepCtl_and (ctl_join (i := i) (st₀ := th.st) hsp htc) (ctl_join_addrs htc))
          (atOk_keep hS hsp hfr hkind hat0)) ?_
      rintro nx s₁ ⟨⟨⟨u, args, rfl⟩, hk1⟩, hax⟩
      exact ⟨fun r' => hendAns q hroot s₁ _ _ hk1 hax
        (fun ho hr0 => givenOk_ans (hgo ho (hroot.trans (congrArg some hr0)))),
        fun _ _ _ _ h => by cases h⟩
    case create =>
      have hdcK := hdc
      obtain ⟨fr, st', c, rfl, hcall, hcc, hargs⟩ := hdc
      obtain ⟨hlt, hmem⟩ := callAt_mem hcall
      have hcr : m.isCreate c = true := by simp [Module.isCreate, hcc, hdcd, htf]
      have hok := callOk_of (RootApart.callsOk hD) hlt hmem
      obtain ⟨h, hh⟩ := created_of_create hok hcc hcr
      have hf0 : fr.fn = m.creatorOf f₀ := only_f₀ (RootApart.createsOnly hD) hlt hmem hcr
      have hr0 : r = f₀ := by
        have hfr0 : m.creatorOf f₀ ∈ m.fnClosure r :=
          hf0 ▸ hall fr.fn (by rw [framesFns_env, framesFns_fn]; exact List.mem_cons_self)
        by_cases hi : i = Tid.root
        · exact (root_mem hq hroot).1 hi
        · exact (Module.RootApart.apart hD ((root_mem hq hroot).2 hi)
            (.inr (RootApart.creator_mem hD)) (.inr hfr0)).elim
      have hhs : h ∈ m.startRoutines := mem_startRoutines hlt hmem hh
      have hinst := (callAt_frag hfr hcall).1
      have hbot : once = true → ∀ x ∈ q.given, ¬ SiteFrom m (m.creatorOf f₀) x.2 fr.blk fr.pc :=
        fun ho => givenOk_create (hgo ho (hroot.trans (congrArg some hr0))) hf0
      have hnot : once = true → h ∉ q.given.map Prod.snd := by
        intro ho hm
        obtain ⟨x, hx, hxh⟩ := List.mem_map.mp hm
        exact hbot ho x hx (hxh ▸ siteFrom_here hf0 hinst hh)
      have hstep : ∀ u, winStepV m f₀ once q (.spawn u) { q with given := (u, h) :: q.given } := by
        intro u
        simp only [winStepV]
        exact ⟨hroot.trans (congrArg some hr0), h, hhs, hnot, rfl⟩
      have hQ := stepCtl_and (stepCtl_and (stepCtl_and (stepCtl_and
        (ctl_create (i := i) (st₀ := th.st) hsp htc) (ctl_create_args hsp htc))
        (ctl_spawn_state hsp htc)) (atOk_keep hS hsp hfr hkind hat0)) (ctl_create_fn hsp htc)
      have hP : ∀ vs, (vs ∈ [[], [.spawn ((llvmBinding sm race obs).thr th.next)]] ∨
          ∃ p k, singleThreadedAt? m th.st.addrs = some p ∧ 1 ≤ k ∧
            (vs = accViews p 1 false false .na (grpAt i th k) ∨
              vs = accViews p 1 false false .na (grpAt i th k) ++
                [.spawn ((llvmBinding sm race obs).thr th.next)] ∨
              ∃ k', k < k' ∧ vs = accViews p 1 false false .na (grpAt i th k) ++
                accViews p 1 true false .na (grpAt i th k'))) →
          QuietV vs ∨ ∃ A, QuietV A ∧ vs = A ++ [.spawn ((llvmBinding sm race obs).thr th.next)] := by
        rintro vs (hv | ⟨p, k, -, -, hv | hv | ⟨k', -, hv⟩⟩)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact .inl (by intro v hv; cases hv)
          · exact .inr ⟨[], (by intro v hv; cases hv), rfl⟩
        · subst hv; exact .inl quiet_accViews
        · subst hv; exact .inr ⟨_, quiet_accViews, rfl⟩
        · subst hv
          exact .inl fun v hv => (List.mem_append.mp hv).elim (quiet_accViews v) (quiet_accViews v)
      refine ⟨_, _, sig_create sm race obs hsp hat htc, hQ, ?_, ?_⟩
      · rintro nx s₁ vs ⟨⟨⟨⟨hcre, hk2, hchild⟩, hsps⟩, hax⟩, hcfn⟩ hv hlink
        have hpar : ∀ q' : WinQ, q'.root = some r →
            (once = true → r = f₀ →
              ∀ x ∈ q'.given, ¬ SiteFrom m (m.creatorOf f₀) x.2 fr.blk (fr.pc + 1)) →
            nx ≠ .cont (.mach (.exec (.env e) (.fn fr :: st'))) →
            StatusAll (WinCtl m f₀ once i q' s₁) (nx.status th.next) := by
          intro q' hr' hpast hnc
          have hg' : ∀ (a : ThreadAnswer) (e' : EnvFrame), once = true → r = f₀ →
              GivenOk m f₀ q'.given (.answer a e' (.fn fr :: st') : TCtlG (GMem pick)) :=
            fun a e' ho hr0' => givenOk_spawn (RootApart.notCalled' hD)
              (hgo ho (hroot.trans (congrArg some hr0))) hf0 (hpast ho hr0')
          rcases hcre with hnx | ⟨args, hnx⟩
          · exact absurd hnx hnc
          rcases hnx with rfl | ⟨code, arg, s₀, q₁, -, -, -, rfl⟩
          · exact hendAns q' hr' s₁ _ _ hk2 hax (hg' _ _)
          · exact hendAns q' hr' s₁ _ _ hk2 hax (hg' _ _)
        have hchildOk : ∀ q' : WinQ, giveOf q' th.next = some h → ∀ c₀ s₀ kk kd,
            nx = .spawn c₀ s₀ kk kd → ChildOk m f₀ once q' th.next s₀ c₀ := by
          intro q' hgv c₀ s₀ kk kd hnx
          obtain ⟨-, hs0⟩ := hsps c₀ s₀ kk kd hnx
          obtain ⟨code, arg, q₁, a, h2, hcode, -, -, rfl⟩ := hchild c₀ s₀ kk kd hnx
          have hcode' : code = .fn h := by
            rw [hargs h hh q₁ h2] at hcode; exact (Option.some.inj hcode).symm
          subst hcode'
          have hfn : ∃ fn, m.funcs[h]? = some fn := by
            rcases hcfn with h1 | ⟨args', h1 | ⟨code', arg', s₀', ⟨f, fn, rfl, hfn⟩, h1⟩⟩
            · rw [hnx] at h1; cases h1
            · rw [hnx] at h1; cases h1
            · rw [hnx] at h1
              have e1 := congrArg CallTarget.code (childCtl_inj (Next.spawn.inj h1).1)
              simp only [Code.fn.injEq] at e1
              exact ⟨fn, e1 ▸ hfn⟩
          have hne : th.next ≠ Tid.root := Tid.child_ne_root _ _
          have hA0 : AddrsOk s₀.addrs := by rw [hs0, hk2]; exact hA
          refine ⟨{ start := some h }, h, ⟨rfl, rfl, fun h' => absurd h' hne, fun _ => ⟨h, hhs, rfl⟩⟩,
            ⟨⟨.inl rfl, fun hg => absurd rfl hg⟩, fun h' => absurd h' hne, fun _ => ⟨h, hhs, rfl⟩⟩, ?_,
            hgv, rfl⟩
          unfold childCtl
          split
          · obtain ⟨fn, hfn⟩ := hfn
            have hcc : ChildCall m { code := .fn h, args := [arg], argTys := [.ptr] } :=
              ⟨h, fn, arg, hfn, rfl⟩
            exact ⟨.inr ⟨hne, hA0, _, rfl, hcc⟩, .inl ⟨.inr ⟨_, rfl, hcc⟩, fun _ h => by cases h⟩,
              (fun _ => .inl ⟨_, rfl, fun _ => ⟨_, h, rfl, rfl, rfl⟩⟩), (fun r h => by cases h),
              (fun _ h => by cases h)⟩
          · exact ⟨⟨⟨[], by simp [botStack, hne]⟩, hA0, fun h' => absurd h' hne, .inl ⟨h, rfl⟩⟩,
              ctlWfE_call_fn rfl rfl (fun _ h => by cases h),
              (fun _ => .inr ⟨{ code := .fn h, args := [arg], argTys := [.ptr] }, h,
                by simp [botStack, hne], rfl, rfl⟩),
              (fun r h => by cases h), (fun _ h => by cases h)⟩
        rcases hP vs hv with hqv | ⟨A, hqA, rfl⟩
        · have hns : ∀ c₀ s₀ kk kd, nx ≠ .spawn c₀ s₀ kk kd := fun c₀ s₀ kk kd hnx =>
            absurd (hqv _ ((hlink _).mpr ⟨⟨c₀, s₀, kk, kd, hnx⟩, rfl⟩)) (by simp [LView.winRel])
          refine ⟨q, winAutoV_reads_quiet hqv, ?_, fun c₀ s₀ kk kd hnx => (hns c₀ s₀ kk kd hnx).elim⟩
          by_cases hc : nx = .cont (.mach (.exec (.env e) (.fn fr :: st')))
          · subst hc
            have hdc1 : DeclCallOk m s₁.addrs e.decl e.args (.fn fr :: st') := by rw [hk2]; exact hdcK
            exact ⟨.inl ⟨hfs, hk2 ▸ hA, hax, hex, hsd, hdc1, dc, hdcd⟩, hw.2⟩
          · exact hpar q hroot (fun ho _ x hx hs => hbot ho x hx (siteFrom_le hs)) hc
        · obtain ⟨⟨c₀, s₀, kk, kd, hnx⟩, -⟩ :=
            (hlink _).mp (List.mem_append_right _ (List.mem_singleton_self _))
          refine ⟨_, reads_append (winAutoV_reads_quiet hqA) (.cons (hstep _) (.nil _)),
            hpar _ hroot ?_ (fun h' => by rw [hnx] at h'; cases h'),
            hchildOk _ (giveOf_cons (fresh_ne hgf))⟩
          intro ho _ x hx hs
          rcases List.mem_cons.mp hx with rfl | hx
          · exact not_siteFrom_past hfr (oneThread_nodup (hW ho)) (oneThread_acyclic (hW ho)) hf0
              hinst hh hs
          · exact hbot ho x hx (siteFrom_le hs)
      · intro vs hv
        rcases hP vs hv with hqv | ⟨A, hqA, rfl⟩
        · exact steppable_quiet hqv
        · exact steppable_quiet_append hqA (hstep _)
    all_goals simp [Decl.inFrag, htf] at hif

theorem kindOk_G (hS : WinSigs sm race obs pick m) (hD : m.RootApart f₀ = true)
    (hW : once = true → m.OneThreadFns f₀ = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hfr : m.SumFrag = true)
    (hen : m.entryBlocks = true) {c : TCtlG (GMem pick)} (hinv : WinInv pick m f₀ once i th q)
    (hea : CallApart th) (hat : th.status = .run c) :
    KindOk sm race obs m f₀ once i th q c := by
  obtain ⟨hq, hnr, hst, hgf⟩ := hinv
  rw [hat] at hst
  have hw : WinCtl m f₀ once i q th.st c := hst
  cases c with
  | init su => exact kind_init sm race obs hS hsp hfr hen hat hq hw
  | mach ms =>
    cases ms with
    | call ct st =>
      rcases hw.1.2.2.2 with ⟨g, hg⟩ | ⟨d, hd, hdc⟩
      · exact kind_call_fn sm race obs hS hsp hrt hfr hen hq hat hg hw (hea ct st g hat hg)
      · exact kind_call_decl sm race obs hS hsp hrt hfr hen hat hd hdc hw
    | exec cf st =>
      cases cf with
      | fn fr => exact kind_exec_fn sm race obs hS hD hW hsp hrt hfr hen hnr hq hat hw
      | env e =>
        rcases hw.1 with ⟨hfs, hA, hat0, hex, hsd, hdc, hdc0⟩ | ⟨hri, hat0, hst', hex⟩
        · exact kind_exec_env sm race obs hS hD hW hsp hfr hnr hq hgf hat hfs hA hat0 hex hsd hdc
            hdc0 hw
        · exact kind_exit_frame sm race obs hS hsp hat hri hat0 hst' hex hw
    | ret r st => exact kind_ret sm race obs hS hsp hfr hen hat hw
  | answer a e st => exact kind_answer sm race obs hS hsp hfr hat hw
  | sync s e st => exact hw.1.elim
  | wait p k => exact hw.1.elim

end Kinds


/-! ## Route D: `Follows` -/

section Follows
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)
variable {pick : Pick} {m : Module} {f₀ : FnId} {once : Bool} {po : POrc}

/-- **A move of a thread, for either `once`**: its events read, the invariant kept, each thread it
creates started at the routine the reading after the move gave it. -/
theorem moveG (hS : WinSigs sm race obs pick m) (hNR : NoRootKeep pick m) (hD : m.RootApart f₀ = true)
    (hW : once = true → m.OneThreadFns f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
    {q : WinQ} {l : List (Ev Event BAcc)} (hk : k.get i = some th)
    (hinv : WinInv pick m f₀ once i th q) (hea : CallApart th)
    (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ q', ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
        q (l.map Prod.snd) q' ∧
      (∀ th', k'.get i = some th' → WinInv pick m f₀ once i th'.own q') ∧
      ∀ t u, k.get t = none → k'.get t = some u →
        ∃ q₀ h, ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).init t q₀ ∧
          WinInv pick m f₀ once t u.own q₀ ∧ giveOf q' t = some h ∧ q₀.start = some h := by
  have hinv' := hinv
  obtain ⟨hq, hnr, hst, hgf⟩ := hinv
  cases hs : th.status with
  | run c =>
    exact follows_of_kind sm race obs hsp hrt hNR hk hs hq hnr hea hgf
      (StatusAll.mono (fun _ h => h.2.1) hst)
      (kindOk_G sm race obs hS hD hW hsp hrt hfr hen hinv' hea hs) hmv
  | done r =>
    exfalso; unfold MoveOk FVM.Concurrency.move at hmv; rw [hk] at hmv; simp [hs] at hmv
  | blocked w =>
    rw [hs] at hst
    cases w with
    | join u kr =>
      have hsig := (sig_wake sm race obs (i := i) hsp hs).1 po k k' l hk hmv
      simp only [List.mem_singleton] at hsig
      have hquiet : QuietV (movSig sm race obs l) := by
        rw [hsig]; intro v hv; rw [List.mem_singleton] at hv; subst hv; rfl
      refine ⟨q, (liftA_winAuto_reads_movSig sm race obs).mpr (winAutoV_reads_quiet hquiet), ?_, ?_⟩
      · intro th' h'
        obtain ⟨r, th'', h'', hst'', hss, hkid, hid⟩ := ctl_wake' hk hs hmv
        rw [h''] at h'; cases h'
        refine ⟨hq, ?_, ?_, ?_⟩
        · show NoRoot th'.st; rw [hss]; exact hnr
        · show StatusAll (WinCtl m f₀ once i q th'.st) th'.status
          rw [hst'']; show WinCtl m f₀ once i q th'.st (kr r); rw [hss]; exact hst r
        · intro x hx
          obtain ⟨n, hn, hx1⟩ := hgf x hx
          exact ⟨n, hkid ▸ hn, hid ▸ hx1⟩
      · intro t u ht hu
        rw [wake_new hk hs hmv t ht] at hu; cases hu
    | cond p c => exact hst.elim
    | detach t c => exact hst.elim
    | bar b => exact hst.elim

theorem faultG (hS : WinSigs sm race obs pick m) (hD : m.RootApart f₀ = true)
    (hW : once = true → m.OneThreadFns f₀ = true) (hfr : m.SumFrag = true)
    (hsp : m.spawns = true) (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true)
    {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
    {q : WinQ} {f : Fault Outcome} {l' l'' : List (Ev Event BAcc)} (hk : k.get i = some th)
    (hinv : WinInv pick m f₀ once i th q) (hea : CallApart th)
    (hmv : MoveFault (Pg pick m) po k i l' f k') (hJ : JU pick m po k i f l' l'') :
    ∃ q', ((winAuto (O := O) m f₀ once).comap (llvmBinding sm race obs).plab).Reads
        q (l''.map Prod.snd) q' := by
  have hinv' := hinv
  obtain ⟨hq, hnr, hst, -⟩ := hinv
  cases hs : th.status with
  | run c =>
    obtain ⟨P, Q, hP, -, -, hF⟩ := kindOk_G sm race obs hS hD hW hsp hrt hfr hen hinv' hea hs
    exact fault_of_sig sm race obs hP hF hk hmv hJ
  | done r =>
    exfalso; unfold MoveFault FVM.Concurrency.move at hmv; rw [hk] at hmv; simp [hs] at hmv
  | blocked w =>
    rw [hs] at hst
    cases w with
    | join u kr =>
      exact fault_of_sig sm race obs (sig_wake sm race obs hsp hs) (fun vs hv => steppable_quiet (by
        rw [List.mem_singleton] at hv; subst hv; intro v hv; rw [List.mem_singleton] at hv; subst hv; rfl))
        hk hmv hJ
    | cond p c => exact hst.elim
    | detach t c => exact hst.elim
    | bar b => exact hst.elim

/-- **A per-thread invariant beside `WinInv`**, kept by every move for the mover and the threads it
creates, that gives `CallApart` (no argument of a call into module code at the thread's `errno`
object): `MixJE` in `ThreadWalk/Mix.lean`, from the register-pointer invariant (`RegPtrsK`). -/
structure ApartInv (pick : Pick) (m : Module) (X : Tid → ThrG pick → Prop) : Prop where
  /-- every move keeps it, for the mover and the threads it creates -/
  keep : ∀ {po : POrc} {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid}
    {th : ThrG pick} {l : List (Ev Event BAcc)},
    k.get i = some th → X i th.own → MoveOk (Pg pick m) po k i l k' →
    (∀ th', k'.get i = some th' → X i th'.own) ∧
      ∀ t u, k.get t = none → k'.get t = some u → X t u.own
  /-- it gives `CallApart` -/
  apart : ∀ i th, X i th → CallApart th

/-- **The armed-children route** (`winAuto_follows_apart` with the invariant `WinInv` and an
`ApartInv` `X`): under `RootApart`, in a module of the fragment that spawns, roots no parameter and
gives each definition an entry block, the moves follow `winAuto` without `once`, given `WinSigs`
(`winSigs_of`) and `NoRootKeep`. -/
theorem winAuto_follows_apart (hS : WinSigs sm race obs pick m) (hNR : NoRootKeep pick m)
    {X : Tid → ThrG pick → Prop} (hX : ApartInv pick m X)
    (h : m.RootApart f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true)
    (po : POrc) :
    ((winAuto (O := O) m f₀ false).comap (llvmBinding sm race obs).plab).Follows
      (JU pick m po) (Pg pick m) po
      (fun t th q => WinInv pick m f₀ false t th q ∧ X t th) (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hk hinv hmv
    obtain ⟨q', hr, hi, -⟩ := moveG sm race obs hS hNR h (fun hc => by cases hc) hfr hsp hrt hen hk
      hinv.1 (hX.apart i th.own hinv.2) hmv
    exact ⟨q', hr, fun th' h' => ⟨hi th' h', (hX.keep hk hinv.2 hmv).1 th' h'⟩⟩
  spawn := by
    intro k k' i t th u q l hk hinv hmv ht hu
    obtain ⟨q', -, -, hch⟩ := moveG sm race obs hS hNR h (fun hc => by cases hc) hfr hsp hrt hen hk
      hinv.1 (hX.apart i th.own hinv.2) hmv
    obtain ⟨q₀, -, hi, hinv₀, -⟩ := hch t u ht hu
    exact ⟨q₀, hi, hinv₀, (hX.keep hk hinv.2 hmv).2 t u ht hu⟩
  fault := by
    intro k k' i th q f l' l'' hk hinv hmv hJ
    obtain ⟨q', hr⟩ := faultG sm race obs hS h (fun hc => by cases hc) hfr hsp hrt hen hk hinv.1
      (hX.apart i th.own hinv.2) hmv hJ
    exact ⟨q', hr, trivial⟩

/-- **The one-thread-per-function route** (`winAuto_followsB` with the invariant `WinInv` and an
`ApartInv` `X`): under `OneThreadFns`, in a module of the fragment that spawns, roots no parameter
and gives each definition an entry block, the moves follow `winAuto` with `once` and births: each
thread a move creates starts at the routine its parent's reading gave it (`winBirths`), given
`WinSigs` and `NoRootKeep`. -/
theorem winAuto_followsB (hS : WinSigs sm race obs pick m) (hNR : NoRootKeep pick m)
    {X : Tid → ThrG pick → Prop} (hX : ApartInv pick m X)
    (h : m.OneThreadFns f₀ = true)
    (hfr : m.SumFrag = true) (hsp : m.spawns = true) (hrt : m.rootsNoParam = true)
    (hen : m.entryBlocks = true)
    (po : POrc) :
    (winBirths sm race obs m f₀).Follows
      (JU pick m po) (Pg pick m) po (fun t th q => WinInv pick m f₀ true t th q ∧ X t th)
      (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hk hinv hmv
    obtain ⟨q', hr, hi, hch⟩ := moveG sm race obs hS hNR (oneThread_rootApart h) (fun _ => h) hfr
      hsp hrt hen hk hinv.1 (hX.apart i th.own hinv.2) hmv
    refine ⟨q', hr, fun th' h' => ⟨hi th' h', (hX.keep hk hinv.2 hmv).1 th' h'⟩,
      fun t u ht hu => ?_⟩
    obtain ⟨q₀, g, hi₀, hinv₀, hg, hs₀⟩ := hch t u ht hu
    exact ⟨q₀, g, hi₀, ⟨hinv₀, (hX.keep hk hinv.2 hmv).2 t u ht hu⟩, hg, hs₀⟩
  fault := by
    intro k k' i th q f l' l'' hk hinv hmv hJ
    obtain ⟨q', hr⟩ := faultG sm race obs hS (oneThread_rootApart h) (fun _ => h) hfr hsp hrt hen
      hk hinv.1 (hX.apart i th.own hinv.2) hmv hJ
    exact ⟨q', hr, trivial⟩

theorem k0_get {args : List Val} {t : Tid} {th : ThrG pick}
    (h : (K0 pick m f₀ args).get t = some th) :
    t = Tid.root ∧ th.status = .run (.init (entrySetup m f₀ args)) ∧
      th.st = { mem := GMem.empty pick m.spawns } := by
  simp only [K0, gThreadsInit, Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i ht
    cases h
    exact ⟨(beq_iff_eq.mp ht).symm, rfl, rfl⟩
  · cases h

/-- **Every thread of the start begins at `winAuto`'s start with `WinInv`**, for either `once`. -/
theorem winAuto_init_any (once : Bool) (args : List Val) :
    ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (winAuto (O := O) m f₀ once).init t q₀ ∧ WinInv pick m f₀ once t th.own q₀ := by
  intro t th h
  obtain ⟨rfl, hs, hst⟩ := k0_get h
  refine ⟨{ start := some f₀ }, ⟨rfl, rfl, fun _ => rfl, fun h' => absurd rfl h'⟩,
    ⟨⟨.inl rfl, fun hg => absurd rfl hg⟩, fun _ => rfl, fun h' => absurd rfl h'⟩, ?_, ?_,
    fun x hx => by cases hx⟩
  · show NoRoot th.st
    rw [hst]
    refine ⟨(fun a ha => by simp at ha), (fun w hw => ?_)⟩
    simp [GMem.empty] at hw
  · show StatusAll (WinCtl m f₀ once Tid.root _ th.st) th.status
    rw [hs]
    refine ⟨.inl ⟨rfl, fun _ => by rw [hst], args, rfl⟩, .inl ⟨.inl ⟨f₀, args, rfl⟩, fun _ h => by cases h⟩,
      fun _ => .inl ⟨_, rfl, fun h' => absurd rfl h'⟩, (fun r h => by cases h), (fun _ h => by cases h)⟩


/-- **The start, one-thread-per-function route**, with `X` at the start. -/
theorem winAuto_init (_h : m.OneThreadFns f₀ = true) (args : List Val)
    {X : Tid → ThrG pick → Prop} (hX : ∀ t th, (K0 pick m f₀ args).get t = some th → X t th.own) :
    ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (winAuto (O := O) m f₀ true).init t q₀ ∧
        (WinInv pick m f₀ true t th.own q₀ ∧ X t th.own) := fun t th h =>
  let ⟨q₀, hi, hw⟩ := winAuto_init_any (O := O) true args t th h
  ⟨q₀, hi, hw, hX t th h⟩

/-- **The start, armed-children route** (`armedApart_of_arm`), with `X` at the start. -/
theorem winAuto_init_apart (_h : m.RootApart f₀ = true) (args : List Val)
    {X : Tid → ThrG pick → Prop} (hX : ∀ t th, (K0 pick m f₀ args).get t = some th → X t th.own) :
    ∀ t th, (K0 pick m f₀ args).get t = some th →
      ∃ q₀, (winAuto (O := O) m f₀ false).init t q₀ ∧
        (WinInv pick m f₀ false t th.own q₀ ∧ X t th.own) := fun t th h =>
  let ⟨q₀, hi, hw⟩ := winAuto_init_any (O := O) false args t th h
  ⟨q₀, hi, hw, hX t th h⟩

end Follows

end LLVM2Lean.IR.ThreadWalk

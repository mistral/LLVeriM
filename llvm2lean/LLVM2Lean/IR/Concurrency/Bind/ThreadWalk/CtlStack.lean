import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlChild

/-!
# The frames below a thread's control (`StackOk`), and where exit processing happens

A thread's stack below its control holds function frames, and, for the root only, the start frame
(`rootStack`) at its bottom: the set-up enters the entry call above it, a call pushes a function
frame, a return pops one, and a created thread starts on an empty stack (`ctl_stk`, per kind). So
only the root reaches its start frame's exit processing, with nothing below it
(`exit_root_shape`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

/-- **The frames below thread `i`'s control**: function frames, then for the root possibly one
environment frame at the bottom. -/
def StackOk (i : Tid) (st : List CallFrame) : Prop :=
  (∀ f ∈ st, ∃ fr, f = .fn fr) ∨
    (i = Tid.root ∧ ∃ fs e, st = fs ++ [.env e] ∧ ∀ f ∈ fs, ∃ fr, f = .fn fr)

/-- **An environment frame with its exit pending is reached only by popping it** off the stack
below (the start frame's exit processing). -/
def ExitPop {pick : Pick} (st : List CallFrame) (c' : TCtlG (GMem pick)) : Prop :=
  ∀ e' st', c' = .mach (.exec (.env e') st') → e'.exit ≠ none → ∃ e, st = .env e :: st'

/-- **A step's change to the stack below**: kept, a function frame pushed, the top popped, or, at
the set-up (`ini`), the start frame; and exit processing only by a pop. -/
def StkNext {pick : Pick} (ini : Prop) (st : List CallFrame) (c' : TCtlG (GMem pick)) : Prop :=
  (ctlStack c' = st ∨ (∃ fr, ctlStack c' = .fn fr :: st) ∨ ctlStack c' = st.tail ∨
    (ini ∧ ctlStack c' = rootStack)) ∧ ExitPop st c'

/-- `StkNext` of every control an end resumes at; a created thread starts on an empty stack and
not in exit processing. -/
def NxStk {pick : Pick} (ini : Prop) (st : List CallFrame) : NxC pick → Prop
  | .cont c => StkNext ini st c
  | .done _ => True
  | .spawn c₀ _ k _ => (ctlStack c₀ = [] ∧ ExitPop [] c₀) ∧ ∀ n, StkNext ini st (k n)
  | .block (.join _ k) => ∀ r, StkNext ini st (k r)
  | .block _ => True

theorem stackOk_next {pick : Pick} {i : Tid} {ini : Prop} {st : List CallFrame}
    {c' : TCtlG (GMem pick)} (h : StackOk i st) (hn : StkNext ini st c') (hr : ini → i = Tid.root) :
    StackOk i (ctlStack c') := by
  rcases hn.1 with h1 | ⟨fr, h1⟩ | h1 | ⟨h0, h1⟩
  · rw [h1]; exact h
  · rw [h1]
    rcases h with h | ⟨hi, fs, e, rfl, hfs⟩
    · exact .inl fun f hf => (List.mem_cons.mp hf).elim (fun h => ⟨fr, h⟩) (h f)
    · refine .inr ⟨hi, .fn fr :: fs, e, rfl, fun f hf => ?_⟩
      exact (List.mem_cons.mp hf).elim (fun h => ⟨fr, h⟩) (hfs f)
  · rw [h1]
    rcases h with h | ⟨hi, fs, e, rfl, hfs⟩
    · exact .inl fun f hf => h f (List.mem_of_mem_tail hf)
    · cases fs with
      | nil => exact .inl fun f hf => by simp at hf
      | cons g fs => exact .inr ⟨hi, fs, e, rfl, fun f hf => hfs f (List.mem_cons_of_mem _ hf)⟩
  · rw [h1]
    exact .inr ⟨hr h0, [], EnvFrame.start, rfl, fun f hf => by cases hf⟩

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **A well-formed step changes the stack below by at most one frame** (`StkNext`); only the
root's set-up puts the start frame below (another thread's starts on an empty stack). -/
theorem ctl_stk {c : TCtlG (GMem pick)} (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    (hini : EntryOk m c) (hc : CtlWfS m c) :
    StepCtlN pick m i c st₀ (NxStk (i = Tid.root ∧ ∃ su, c = .init su) (ctlStack c)) := by
  obtain ⟨hw, hs⟩ := hc
  cases c with
  | init su =>
    rcases hini with ⟨f, args, fn, rfl, hfn⟩ | ⟨ct, rfl, -⟩
    · intro o x l nx s₁ hr
      rw [ctl_init hsp o x l nx s₁ hr]
      by_cases hi : i = .root
      case neg =>
        rw [ite_eq_right hi]
        exact ⟨.inl rfl, fun _ _ h => by cases h⟩
      rw [ite_eq_left hi]
      exact ⟨.inr (.inr (.inr ⟨⟨hi, _, rfl⟩, rfl⟩)), fun _ _ h => by cases h⟩
    · intro o x l nx s₁ hr
      rw [ctl_init_pure hsp o x l nx s₁ hr]
      by_cases hi : i = .root
      case neg =>
        rw [ite_eq_right hi]
        exact ⟨.inl rfl, fun _ _ h => by cases h⟩
      rw [ite_eq_left hi]
      exact ⟨.inr (.inr (.inr ⟨⟨hi, _, rfl⟩, rfl⟩)), fun _ _ h => by cases h⟩
  | answer a e st =>
    intro o x l nx s₁ hr
    obtain ⟨v, rfl⟩ := ctl_answer hsp o x l nx s₁ hr
    exact ⟨.inl rfl, fun _ _ h => by cases h⟩
  | sync _ _ _ => exact hw.elim
  | wait _ _ => exact hw.elim
  | mach ms =>
    cases hn : threadCallAt? m ms with
    | some x =>
      obtain ⟨f, dc, e, st⟩ := x
      obtain ⟨rfl, hdc, hthr⟩ := threadCallAt?_some hn
      have hin := decl_inFrag hfr hdc
      cases f
      all_goals first
        | (intro o x l nx s₁ hr
           rcases ctl_create_fn hsp hn o x l nx s₁ hr with h | ⟨args, h | ⟨code, arg, s₀', -, h⟩⟩
           · subst h; exact ⟨.inl rfl, fun _ _ h hx => by cases h; exact absurd hw.2.2 hx⟩
           · subst h; exact ⟨.inl rfl, fun _ _ h => by cases h⟩
           · subst h
             refine ⟨⟨?_, fun _ _ h => ?_⟩, fun n => ⟨.inl rfl, fun _ _ h => by cases h⟩⟩
             · unfold childCtl; split <;> rfl
             · unfold childCtl at h; split at h <;> cases h)
        | (intro o x l nx s₁ hr
           obtain ⟨u, args, rfl⟩ := ctl_join hsp hn o x l nx s₁ hr
           exact fun r => ⟨.inl rfl, fun _ _ h => by cases h⟩)
        | (intro o x l nx s₁ hr
           obtain ⟨r, rfl⟩ := ctl_exit hsp hn o x l nx s₁ hr
           trivial)
        | (simp [Decl.inFrag, hthr] at hin)
    | none =>
      cases ms with
      | call ct st =>
        obtain ⟨⟨f, fn, hcf, hfn⟩ | ⟨d, dc, hcd, hdc⟩, -⟩ := hw
        · intro o x l nx s₁ hr
          obtain ⟨fr, rfl, -⟩ := ctl_enter_fn hsp hcf o x l nx s₁ hr
          exact ⟨.inl rfl, fun _ _ h => by cases h⟩
        · intro o x l nx s₁ hr
          obtain ⟨e, rfl, -, -, -, h4⟩ := ctl_enter_decl hsp hcd o x l nx s₁ hr
          refine ⟨.inl rfl, fun e' st' h hne => ?_⟩
          cases h
          exact absurd h4 hne
      | ret r st =>
        obtain ⟨v, rfl⟩ := hw
        cases st with
        | nil =>
          intro o x l nx s₁ hr
          obtain ⟨-, rfl⟩ := ctl_end hsp o x l nx s₁ hr
          trivial
        | cons f st =>
          cases f with
          | fn fr =>
            intro o x l nx s₁ hr
            rcases ctl_resume_any hsp o x l nx s₁ hr with ⟨fr', rfl, -⟩ | ⟨e, -, rfl⟩
            · exact ⟨.inr (.inr (.inl rfl)), fun _ _ h => by cases h⟩
            · exact ⟨.inr (.inr (.inl rfl)), fun _ _ h => by cases h⟩
          | env e =>
            intro o x l nx s₁ hr
            rcases ctl_resume_env hsp o x l nx s₁ hr with ⟨e', rfl, -⟩ | ⟨-, -, rfl⟩
            · refine ⟨.inr (.inr (.inl rfl)), fun e'' st' h _ => ?_⟩
              cases h
              exact ⟨e, rfl⟩
            · exact ⟨.inr (.inr (.inl rfl)), fun _ _ h => by cases h⟩
      | exec cf st =>
        cases cf with
        | fn fr =>
          intro o x l nx s₁ hr
          rcases ctl_exec hsp o x l nx s₁ hr with ⟨fr', rfl, -⟩ | ⟨ct, fr', c, rfl, -⟩ | ⟨r, rfl, -⟩
          · exact ⟨.inl rfl, fun _ _ h => by cases h⟩
          · exact ⟨.inr (.inl ⟨fr', rfl⟩), fun _ _ h => by cases h⟩
          · exact ⟨.inl rfl, fun _ _ h => by cases h⟩
        | env e =>
          obtain ⟨⟨dc, hdc⟩, hs0, hx⟩ := hw
          have hin := decl_inFrag hfr hdc
          have ht : dc.threadFn? = none := by
            simp only [threadCallAt?, hx, hs0, hdc, Option.isNone_none, Bool.not_false,
              Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
            exact hn
          have hb : dc.builtin? = some .printf := by
            unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
          intro o x l nx s₁ hr
          exact (ctl_printf hsp hdc hb hs0 hx o x l nx s₁ hr).elim

/-- **Exit processing keeps the stack below** (`ctl_exitRet`; the processing of the entry
function's own exit never steps). -/
theorem ctl_stk_exit {c : TCtlG (GMem pick)} (hsp : m.spawns = true) (hc : CtlExit m c)
    (hat : st₀.atexit.handlers = []) : StepCtlN pick m i c st₀ (NxStk False (ctlStack c)) := by
  cases c with
  | mach ms =>
    cases ms with
    | exec cf st =>
      cases cf with
      | env e =>
        obtain ⟨hx | ⟨v, hx⟩, -⟩ := hc
        · intro o x l nx s₁ hr
          exact (ctl_exitMain_none hsp hx o x l nx s₁ hr).elim
        · intro o x l nx s₁ hr
          rw [ctl_exitRet hsp hx hat o x l nx s₁ hr]
          exact ⟨.inl rfl, fun _ _ h => by cases h⟩
      | fn _ => exact hc.elim
    | call _ _ => exact hc.elim
    | ret _ _ => exact hc.elim
  | init _ => exact hc.elim
  | answer _ _ _ => exact hc.elim
  | sync _ _ _ => exact hc.elim
  | wait _ _ => exact hc.elim

end Kinds

section Move
variable {pick : Pick} {m : Module} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)}

/-- **The frames below every control thread `i` may resume at are `StackOk`.** -/
def ThrStackOk (i : Tid) (th : ThrG pick) : Prop :=
  match th.status with
  | .run c => StackOk i (ctlStack c)
  | .blocked (.join _ kr) => ∀ r, StackOk i (ctlStack (kr r))
  | _ => True

/-- The step facts of a well-formed or exit-processing control. -/
theorem stk_of {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)} (hsp : m.spawns = true)
    (hfr : m.SumFrag = true)
    (hwf : (CtlWfS m c ∧ EntryOk m c) ∨ CtlExit m c) (hat : st₀.atexit.handlers = []) :
    ∃ ini : Prop, (ini → i = Tid.root ∧ ∃ su, c = .init su) ∧
      StepCtlN pick m i c st₀ (NxStk ini (ctlStack c)) := by
  rcases hwf with ⟨hc, hini⟩ | hx
  · exact ⟨_, id, ctl_stk hsp hfr hini hc⟩
  · exact ⟨False, False.elim, ctl_stk_exit hsp hx hat⟩

/-- **A move keeps `ThrStackOk`**, for the mover and a thread it creates, from a well-formed or
exit-processing thread with no exit handler (only the root's set-up puts the start frame below,
`ctl_stk`). -/
theorem thrStackOk_keep (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hwf : ThrWfS m th ∨ ThrExit m th) (hat : th.st.atexit.handlers = [])
    (hso : ThrStackOk i th)
    (hk : k.get i = some th) (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) : ThrStackOk t th' := by
  unfold ThrStackOk at hso ⊢
  cases hst : th.status with
  | run c =>
    rw [hst] at hso
    dsimp only at hso
    have hw : (CtlWfS m c ∧ EntryOk m c) ∨ CtlExit m c := by
      rcases hwf with h | h
      · unfold ThrWfS at h; rw [hst] at h; exact .inl h
      · unfold ThrExit at h; rw [hst] at h; exact .inr h
    obtain ⟨ini, hini, hS⟩ := stk_of (st₀ := th.st) (i := i) hsp hfr hw hat
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    have hN := hS (po.thr i) k.mem l₀ nx s₁ hr
    have hr' : ini → i = Tid.root := fun h => (hini h).1
    rcases hnew with rfl | hn
    · rw [after_get_self hk] at ht
      cases ht
      dsimp only
      cases nx with
      | cont c' => exact stackOk_next hso hN hr'
      | done r => trivial
      | spawn c₀ s₀ kk kd => exact stackOk_next hso (hN.2 _) hr'
      | block w =>
        cases w with
        | join u kr => exact fun r => stackOk_next hso (hN r) hr'
        | _ => trivial
    · obtain ⟨c₀, s₀, kk, kd, rfl, -, -, hus⟩ := after_get_new hk hn ht
      rw [hus]
      exact .inl fun f hf => by rw [hN.1.1] at hf; cases hf
  | blocked w =>
    rw [hst] at hso
    cases w with
    | join u kr =>
      rcases hnew with rfl | hn
      · obtain ⟨r, th'', h1, h2, -⟩ := ctl_wake hk hst hm
        rw [h1] at ht; cases ht
        rw [h2]; exact hso r
      · rw [wake_no_new hk hst hm hn] at ht; cases ht
    | _ =>
      rcases hwf with h | h
      · unfold ThrWfS at h; rw [hst] at h; exact h.elim
      · unfold ThrExit at h; rw [hst] at h; exact h.elim
  | done r =>
    unfold MoveOk move at hm
    rw [hk] at hm
    simp [hst] at hm

/-- **Only the root reaches its start frame's exit processing, with nothing below it.** -/
theorem exit_root_shape (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hwf : ThrWfS m th) (hso : ThrStackOk i th) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th')
    (hnew : t = i ∨ k.get t = none) (hx : ThrExit m th') :
    t = Tid.root ∧ ∀ e st, th'.status = .run (.mach (.exec (.env e) st)) → st = [] := by
  unfold ThrWfS at hwf
  unfold ThrStackOk at hso
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf hso
    dsimp only at hwf hso
    obtain ⟨hc, hini⟩ := hwf
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    have hN := ctl_stk (i := i) (st₀ := th.st) hsp hfr hini hc
      (po.thr i) k.mem l₀ nx s₁ hr
    -- the control, in exit processing, is reached by popping an environment frame
    have key : ∀ c' : TCtlG (GMem pick), StkNext (i = Tid.root ∧ ∃ su, c = .init su) (ctlStack c) c' →
        ∀ e st,
        c' = .mach (.exec (.env e) st) → e.exit ≠ none → i = Tid.root ∧ st = [] := by
      intro c' hn e st hc' hex
      obtain ⟨e₀, he₀⟩ := hn.2 e st hc' hex
      rw [he₀] at hso
      rcases hso with h | ⟨hi, fs, e₁, hfs, hfn⟩
      · obtain ⟨fr, hfr'⟩ := h _ List.mem_cons_self; cases hfr'
      · refine ⟨hi, ?_⟩
        cases fs with
        | nil => simp at hfs; exact hfs.2
        | cons g fs =>
          obtain ⟨fr, hg⟩ := hfn g List.mem_cons_self
          simp only [List.cons_append, List.cons.injEq] at hfs
          rw [← hfs.1] at hg; cases hg
    have hxe : ∀ e st, th'.status = .run (.mach (.exec (.env e) st)) → e.exit ≠ none := by
      intro e st h
      unfold ThrExit at hx; rw [h] at hx
      rcases hx.1 with h1 | ⟨v, h1⟩ <;> rw [h1] <;> simp
    rcases hnew with rfl | hn
    · rw [after_get_self hk] at ht
      cases ht
      dsimp only at hx hxe ⊢
      cases nx with
      | cont c' =>
        unfold ThrExit at hx
        simp only [Next.status] at hx hxe ⊢
        cases c' with
        | mach ms =>
          cases ms with
          | exec cf st =>
            cases cf with
            | env e =>
              obtain ⟨hi, hst'⟩ := key _ hN e st rfl (hxe e st rfl)
              exact ⟨hi, fun e' st' h => by cases h; exact hst'⟩
            | fn _ => exact hx.elim
          | call _ _ => exact hx.elim
          | ret _ _ => exact hx.elim
        | _ => exact hx.elim
      | done r => unfold ThrExit at hx; exact hx.elim
      | spawn c₀ s₀ kk kd =>
        unfold ThrExit at hx
        simp only [Next.status] at hx hxe ⊢
        generalize hkc : kk th.next = c' at hx hxe ⊢
        have hn' := hN.2 th.next
        rw [hkc] at hn'
        cases c' with
        | mach ms =>
          cases ms with
          | exec cf st =>
            cases cf with
            | env e =>
              obtain ⟨hi, hst'⟩ := key _ hn' e st rfl (hxe e st rfl)
              exact ⟨hi, fun e' st' h => by cases h; exact hst'⟩
            | fn _ => exact hx.elim
          | call _ _ => exact hx.elim
          | ret _ _ => exact hx.elim
        | _ => exact hx.elim
      | block w => unfold ThrExit at hx; exact hx.elim
    · obtain ⟨c₀, s₀, kk, kd, rfl, -, -, hus⟩ := after_get_new hk hn ht
      unfold ThrExit at hx
      rw [hus] at hx hxe
      cases c₀ with
      | mach ms =>
        cases ms with
        | exec cf st =>
          cases cf with
          | env e =>
            obtain ⟨e₀, h⟩ := hN.1.2 e st rfl (hxe e st rfl)
            cases h
          | fn _ => exact hx.elim
        | call _ _ => exact hx.elim
        | ret _ _ => exact hx.elim
      | _ => exact hx.elim
  | blocked w =>
    rw [hst] at hwf
    cases w with
    | join u kr =>
      rcases hnew with rfl | hn
      · obtain ⟨r, th'', h1, h2, -⟩ := ctl_wake hk hst hm
        rw [h1] at ht; cases ht
        unfold ThrExit at hx; rw [h2] at hx
        exact absurd (hwf r).1.1 (by
          intro hw
          revert hx hw
          cases kr r with
          | mach ms => cases ms with
            | exec cf _ => cases cf with
              | env e => intro hx hw; exact absurd hw.2.2 (by rcases hx.1 with h | ⟨v, h⟩ <;> simp [h])
              | fn _ => intro hx; exact hx.elim
            | call _ _ => intro hx; exact hx.elim
            | ret _ _ => intro hx; exact hx.elim
          | _ => intro hx; exact hx.elim)
      · rw [wake_no_new hk hst hm hn] at ht; cases ht
    | _ => exact hwf.elim
  | done r =>
    unfold MoveOk move at hm
    rw [hk] at hm
    simp [hst] at hm

end Move

end LLVM2Lean.IR.ThreadWalk

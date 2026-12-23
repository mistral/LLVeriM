import LLVM2Lean.IR.CallKept.Keeps

/-!
# A `tail` call's hide and reveal

`hideFrame fn ρ h` (`IR/Sem/Step.lean`) sets the `hidden` flag of the innermost memory frame's
blocks (`Mem.setFrameHidden`) and of the `byval` parameter blocks of `fn` in `ρ` (`hideByval`) to
`h`: both are `hideAll` of a list of blocks (`Model/Stack.lean`), the second of `byvalBlks fn ρ`
(`hideByval_mem`). Hence the two facts the call rule needs:

* **hiding** (a `tail` call, `fnStep`; around a memory intrinsic, `beginCall`): from a running
  frame's assertion, the frame's own blocks are not the snapshot's, so only `byvalBlks fn ρ` can
  lose visibility: the suspended frame's link (`suspKept_hideFrame`);
* **revealing** (`fnResume`; after the intrinsic): every flag set is `false`, so `CallKept` holds,
  and every existing block of `byvalBlks fn ρ` is visible after it, which turns the link back into
  the running frame's assertion (`fnKept_hideFrame_reveal`).

Around a memory intrinsic the two compose: whatever keeps `CallKept` in between, the running
frame's assertion is kept (`fnKept_hidden_bind`).

The reveal clears the flags whatever they were before the hide, and nothing records what a `byval`
parameter slot held at the call's start (`Module.call_kept` covers every call target with any
arguments): this is why `CallKept` keeps only visible blocks visible (module docstring of
`IR/CallKept/Defs.lean`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## `hideAll` on the global part -/

theorem frames_hideAll (bs : List BlockId) (h : Bool) (mm : Mem) :
    (globOf (hideAll bs h mm)).frames = (globOf mm).frames := (hideAll_rest bs h mm).2.1

theorem used_hideAll (bs : List BlockId) (h : Bool) (mm : Mem) :
    (globOf (hideAll bs h mm)).used = (globOf mm).used := (hideAll_rest bs h mm).2.2.1

theorem grel_hideAll (bs : List BlockId) (h : Bool) (mm : Mem) :
    MemInst.GRel (globOf mm) (globOf (hideAll bs h mm)) := by
  refine ⟨by simp [globOf, hideAll_size], fun b k hk => ?_, ?_, ?_⟩
  · refine ⟨if b ∈ bs then hideOne h k else k, ?_, ?_, ?_⟩
    · rw [blocks_hideAll_glob, hk]; rfl
    · by_cases hb : b ∈ bs <;> simp [hb, stat]
    · by_cases hb : b ∈ bs <;> simp [hb]
  · simp [globOf, (hideAll_rest bs h mm).2.2.2]
  · intro b _ hb
    simpa [Glob.owned, globOf, (hideAll_rest bs h mm).2.1] using hb

/-- A block outside `bs` keeps its visibility. -/
theorem visible_hideAll_of_not_mem {bs : List BlockId} {h : Bool} {mm : Mem} {b : BlockId}
    (hb : b ∉ bs) (hv : (globOf mm).Visible b) : (globOf (hideAll bs h mm)).Visible b := by
  obtain ⟨k, hk, hh⟩ := hv
  exact ⟨k, by rw [blocks_hideAll_glob, hk]; simp [hb], hh⟩

/-- **A reveal keeps `CallKept`**: it only clears flags. -/
theorem callKept_hideAll_false (bs : List BlockId) (mm : Mem) :
    CallKept (globOf mm) (globOf (hideAll bs false mm)) := by
  refine ⟨grel_hideAll bs false mm, frames_hideAll bs false mm, used_hideAll bs false mm,
    fun b ⟨k, hk, hh⟩ => ?_⟩
  refine ⟨if b ∈ bs then hideOne false k else k, by rw [blocks_hideAll_glob, hk]; rfl, ?_⟩
  by_cases hb : b ∈ bs <;> simp [hb, hh]

/-- **After a reveal, every existing block of the list is visible.** -/
theorem visible_hideAll_false {bs : List BlockId} {mm : Mem} {b : BlockId} (hb : b ∈ bs)
    (hlt : b < (globOf mm).blocks.size) : (globOf (hideAll bs false mm)).Visible b := by
  obtain ⟨k, hk⟩ : ∃ k, (globOf mm).blocks[b]? = some k :=
    ⟨_, Array.getElem?_eq_getElem hlt⟩
  exact ⟨hideOne false k, by rw [blocks_hideAll_glob, hk]; simp [hb], rfl⟩

/-! ## `setFrameHidden` and `hideByval` as `hideAll` -/

/-- The innermost memory frame's blocks. -/
def topBlks (mm : Mem) : List BlockId :=
  match mm.frames with
  | [] => []
  | fr :: _ => fr.blks

/-- The innermost memory frame's blocks, on the global part. -/
def _root_.LLVM2Lean.IR.MemInst.Glob.topBlks (g : Glob) : List BlockId :=
  match g.frames with
  | [] => []
  | f :: _ => f.blks

theorem topBlks_globOf (mm : Mem) : topBlks mm = (globOf mm).topBlks := rfl

theorem topBlks_eq_of_frames {g g' : Glob} (h : g'.frames = g.frames) : g'.topBlks = g.topBlks := by
  unfold Glob.topBlks; rw [h]

theorem setFrameHidden_eq_hideAll (mm : Mem) (h : Bool) :
    mm.setFrameHidden h = hideAll (topBlks mm) h mm := by
  rw [setFrameHidden_eq]
  unfold topBlks
  cases mm.frames <;> rfl

/-- One step of `hideByval`'s loop on the memory. -/
def hideStep (ρ : Env) (h : Bool) (mm : Mem) (x : ParamAttrs × Nat) : Mem :=
  if x.1.byval.isSome then
    match ρ[x.2]? with
    | some (.ptr (.val p)) => mm.setHidden p.blk h
    | _ => mm
  else mm

theorem foldl_hideStep (ρ : Env) (h : Bool) :
    ∀ (L : List (ParamAttrs × Nat)) (mm : Mem),
      L.foldl (hideStep ρ h) mm = hideAll (L.filterMap fun (a, i) =>
        if a.byval.isSome then
          match ρ[i]? with
          | some (.ptr (.val p)) => some p.blk
          | _ => none
        else none) h mm
  | [], _ => rfl
  | (a, i) :: L, mm => by
    rw [List.foldl_cons, foldl_hideStep ρ h L, List.filterMap_cons]
    unfold hideStep
    dsimp only
    by_cases ha : a.byval.isSome = true
    · simp only [ha, ↓reduceIte]
      split <;> rfl
    · simp only [ha]
      rfl

/-- A `forIn` over a list whose body moves the memory by a function of the memory: its run moves
the memory by the fold. -/
theorem KT.forIn_fold {γ : Type} (F : Mem → γ → Mem) {body : γ → PUnit → M (ForInStep PUnit)}
    (hb : ∀ x s₀, KT (· = s₀) (body x PUnit.unit)
      (fun r s => r = .yield PUnit.unit ∧ s.mem = F s₀.mem x)) :
    ∀ (L : List γ) (mm : Mem),
      KT (fun s => s.mem = mm) (forIn L PUnit.unit body) (fun _ s => s.mem = L.foldl F mm)
  | [], _ => KT.pure _ fun _ h => h
  | x :: L, mm => by
    rw [List.forIn_cons]
    refine KT.intro fun s₀ hs₀ => ?_
    refine KT.bind (R := fun r s => r = .yield PUnit.unit ∧ s.mem = F s₀.mem x) (hb x s₀)
      fun r => ?_
    cases r with
    | done _ => exact KT.false.conseq (fun _ ⟨h, _⟩ => by cases h) fun _ _ h => h
    | yield _ =>
      refine (KT.forIn_fold F hb L (F mm x)).conseq (fun s ⟨_, hs⟩ => ?_) fun _ _ h => h
      rw [hs, hs₀]

/-- **`hideByval` is `hideAll` of the `byval` parameter blocks.** -/
theorem hideByval_mem (fn : Func) (ρ : Env) (h : Bool) (s₀ : St) :
    KT (· = s₀) (hideByval fn ρ h) (fun _ s => s.mem = hideAll (byvalBlks fn ρ) h s₀.mem) := by
  unfold hideByval
  simp only [access_mem, memAccess_setHidden]
  refine KT.bind (R := fun _ s => s.mem = (fn.paramAttrs.zip
      (List.range fn.paramAttrs.length)).foldl (hideStep ρ h) s₀.mem) ?_
    fun _ => KT.pure _ fun s hs => by rw [hs, foldl_hideStep]; rfl
  refine (KT.forIn_fold (hideStep ρ h) (fun x s₁ => ?_) _ s₀.mem).conseq
    (fun _ hs => hs ▸ rfl) fun _ _ h => h
  by_cases ha : x.1.byval.isSome = true
  · simp only [ha, ↓reduceIte]
    split
    · rename_i p hp
      refine KT.bind (R := fun _ s => s.mem = s₁.mem.setHidden p.blk h)
        (KT.memWrite fun s hs mm hm => ?_) fun _ => KT.pure _ fun s hs => ⟨rfl, ?_⟩
      · cases hm; subst hs; rfl
      · rw [hs]; unfold hideStep; simp [ha, hp]
    · exact KT.pure _ fun s hs => ⟨rfl, by subst hs; unfold hideStep; simp_all; try (split <;> simp_all)⟩
  · simp only [ha]
    exact KT.pure _ fun s hs => ⟨rfl, by subst hs; simp [hideStep, ha]⟩

/-- **`markNoModRef` sets the mark of some blocks** (`Mem.setNoModRef`): at a hide the frame's
`alloca`s LLVM reads the call as not accessing, at a reveal every block of the frame. -/
theorem markNoModRef_mem (h : Bool) (s₀ : St) :
    KT (· = s₀) (markNoModRef h) (fun _ s => ∃ L, s.mem = s₀.mem.setNoModRef L h) := by
  unfold markNoModRef
  simp only [access_mem, memAccess_setNoModRef]
  refine (KT.get (P := (· = s₀))).bind fun s₁ => KT.memWrite fun s ⟨_, hs⟩ mm hm => ?_
  cases hm; subst hs; exact ⟨_, rfl⟩

/-- **`hideFrame` is `hideAll` of the innermost frame's blocks, then of the `byval` parameter
blocks**, then the mark of the hide LLVM exploits on some blocks (`markNoModRef_mem`). -/
theorem hideFrame_mem (fn : Func) (ρ : Env) (h : Bool) (s₀ : St) :
    KT (· = s₀) (hideFrame fn ρ h) (fun _ s => ∃ L,
      s.mem = (hideAll (byvalBlks fn ρ) h (hideAll (topBlks s₀.mem) h s₀.mem)).setNoModRef L h) := by
  unfold hideFrame
  simp only [access_mem, memAccess_setFrameHidden]
  refine KT.bind (R := fun _ s => s.mem = hideAll (topBlks s₀.mem) h s₀.mem)
    (KT.memWrite fun s hs mm hm => ?_) fun _ => KT.intro fun s₁ hs₁ =>
      KT.bind (R := fun _ s => s.mem = hideAll (byvalBlks fn ρ) h (hideAll (topBlks s₀.mem) h s₀.mem))
        ((hideByval_mem fn ρ h s₁).conseq (fun _ h => h) fun _ s hs => by rw [hs, hs₁])
        fun _ => KT.intro fun s₂ hs₂ => (markNoModRef_mem h s₂).conseq (fun _ h => h)
          fun _ s ⟨L, hL⟩ => ⟨L, by rw [hL, hs₂]⟩
  cases hm; subst hs; exact setFrameHidden_eq_hideAll _ _

/-! ## The call rule's two facts -/

/-- The snapshot's blocks are not the running frame's own: `OneUp`'s freshness. -/
theorem not_mem_topBlks {g : Glob} {mm : Mem} (h : OneUp g (globOf mm)) {b : BlockId}
    (hb : g.Visible b) : b ∉ topBlks mm := by
  obtain ⟨top, hf, -, hfresh⟩ := h
  have hf' : mm.frames = top :: g.frames := hf
  intro hm
  unfold topBlks at hm
  rw [hf'] at hm
  obtain ⟨k, hk, -⟩ := hb
  have := hfresh b hm
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hk
  omega

/-- **Hiding** (a `tail` call): a running frame's assertion becomes the link of the frame
suspended in the call, whose function is `fn` and scope `ρ`. -/
theorem suspKept_hideFrame {m : Module} {g : Glob} {fn : Func} {ρ : Env} {fr : FnFrame}
    (hf : m.funcs[fr.fn]? = some fn) (he : fr.env = ρ) (ht : fr.tail = true) :
    KT (fun s => FnKept g (globOf s.mem)) (hideFrame fn ρ true)
      (fun _ s => SuspKept m g fr (globOf s.mem)) := by
  refine KT.intro fun s₀ hk => (hideFrame_mem fn ρ true s₀).conseq (fun _ h => h)
    fun _ s ⟨L, hs⟩ => ?_
  obtain ⟨hup, hg, hv⟩ := hk
  have hkm := callKept_setNoModRef
    (hideAll (byvalBlks fn ρ) true (hideAll (topBlks s₀.mem) true s₀.mem)) L true
  have hgrel : MemInst.GRel g (globOf s.mem) := by
    rw [hs]; exact ((hg.trans (grel_hideAll _ _ _)).trans (grel_hideAll _ _ _)).trans hkm.grel
  refine ⟨?_, hgrel, fun b hb => ?_⟩
  · obtain ⟨top, hf', hu, hfresh⟩ := hup
    refine ⟨top, ?_, hu, hfresh⟩
    rw [hs, hkm.frames, frames_hideAll, frames_hideAll]; exact hf'
  · by_cases hm : b ∈ byvalBlks fn ρ
    · refine .inr ⟨ht, ?_⟩
      unfold tailHidden; rw [hf, he]; exact hm
    · refine .inl ?_
      rw [hs]
      exact hkm.visible b (visible_hideAll_of_not_mem hm
        (visible_hideAll_of_not_mem (not_mem_topBlks hup hb) (hv b hb)))

/-- **Revealing** (`fnResume`): the link of a frame suspended in a call, whose function is `fn`,
becomes its running frame's assertion again. -/
theorem fnKept_hideFrame_reveal {m : Module} {g : Glob} {fn : Func} {fr : FnFrame}
    (hf : m.funcs[fr.fn]? = some fn) :
    KT (fun s => SuspKept m g fr (globOf s.mem)) (hideFrame fn fr.env false)
      (fun _ s => FnKept g (globOf s.mem)) := by
  refine KT.intro fun s₀ hsk => (hideFrame_mem fn fr.env false s₀).conseq (fun _ h => h)
    fun _ s ⟨L, hs⟩ => ?_
  have hk₁ := callKept_hideAll_false (topBlks s₀.mem) s₀.mem
  have hk₂ := callKept_hideAll_false (byvalBlks fn fr.env) (hideAll (topBlks s₀.mem) false s₀.mem)
  have hk₃ := callKept_setNoModRef
    (hideAll (byvalBlks fn fr.env) false (hideAll (topBlks s₀.mem) false s₀.mem)) L false
  have hk' := hsk.callKept ((hk₁.trans hk₂).trans hk₃)
  rw [← hs] at hk'
  refine ⟨hk'.1, hk'.2.1, fun b hb => ?_⟩
  rcases hk'.2.2 b hb with hv | ⟨_, hm⟩
  · exact hv
  · have hm' : b ∈ byvalBlks fn fr.env := by unfold tailHidden at hm; rw [hf] at hm; exact hm
    have hlt : b < (globOf (hideAll (topBlks s₀.mem) false s₀.mem)).blocks.size := by
      obtain ⟨k, hk, -⟩ := hb
      obtain ⟨h₁, -⟩ := Array.getElem?_eq_some_iff.mp hk
      have h₂ := hsk.2.1.count
      have h₃ := hk₁.grel.count
      exact Nat.lt_of_lt_of_le h₁ (Nat.le_trans h₂ h₃)
    rw [hs]
    exact hk₃.visible b (visible_hideAll_false hm' hlt)

/-- **A memory intrinsic under a `tail` call** (`beginCall`), in front of the rest of the step:
hidden, run, revealed, a running frame's assertion is kept by anything that keeps `CallKept` in
between. -/
theorem fnKept_hidden_bind {g : Glob} {fn : Func} {ρ : Env} {α β : Type} {x : M α}
    {f : α → M β} {Q : β → St → Prop} (hx : Keeps x)
    (hf : ∀ a, KT (fun s => FnKept g (globOf s.mem)) (f a) Q) :
    KT (fun s => FnKept g (globOf s.mem))
      (hideFrame fn ρ true >>= fun _ => x >>= fun v =>
        hideFrame fn ρ false >>= fun _ => f v) Q := by
  -- A frame standing for the running one: function `0` of a one-function module `fn`.
  let m₀ : Module := { funcs := #[fn] }
  let fr₀ : FnFrame := { fn := 0, blk := 0, pc := 0, env := ρ, tail := true }
  have hf₀ : m₀.funcs[fr₀.fn]? = some fn := rfl
  refine (suspKept_hideFrame (m := m₀) hf₀ rfl rfl).bind fun _ => ?_
  refine hx.kt_bind (fun _ _ h hk => h.callKept hk) fun v => ?_
  exact (fnKept_hideFrame_reveal (fr := fr₀) hf₀).bind fun _ => hf v

/-- `fnKept_hidden_bind` with nothing after the reveal. -/
theorem fnKept_hidden_run {g : Glob} {fn : Func} {ρ : Env} {α : Type} {x : M α} (hx : Keeps x) :
    KT (fun s => FnKept g (globOf s.mem))
      (do hideFrame fn ρ true; let v ← x; hideFrame fn ρ false; pure v)
      (fun _ s => FnKept g (globOf s.mem)) :=
  fnKept_hidden_bind hx fun v => KT.pure v fun _ h => h

end LLVM2Lean.IR.CallKept

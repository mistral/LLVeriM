import LLVM2Lean.IR.Own.Policy
import LLVM2Lean.IR.Own.Ret
import LLVM2Lean.IR.Own.Store

/-!
# A writer's call under its activation, and the call rule that frames the caller's facts

A callee entered with roots runs under its own activation, whose checks are the policy's
(`IR/Own/Policy.lean`). A writer changes the bytes it owns, so the relation it leaves its caller
is not `St.KeptR` (blocks and bytes equal) but its global half; the bytes are the frame rule's:

* **inside the call** (`InCallG f s₀ s`): inside the call of `f` from `s₀` (`InCallR`: one frame,
  one activation and `f` above the caller's), the new frame owning no block, and the blocks'
  records of the global part (`globOf`: lifecycle reduced) as the caller's. Entering gives it
  (`InCallG.enter`), a write that keeps the global part keeps it (`InCallG.of_glob`: an owned
  store), and so does a change of the top activation alone (`InCallG.of_acts_tail`: a marked, a
  noted or a ledgered access); the `ret`'s frame pop turns it into
* **what the call leaves its caller** (`KeptG s₀ s`): its stack (`St.StackKept`) and the blocks'
  records of the global part (`ltripleL_popFrame_keptG`).
* **The call rule that frames the caller's facts** (`ltripleL_frame_keptG`): a callee whose
  contract leaves `KeptG` keeps every caller fact that `KeptG` keeps (`KeptGStable`), the policy
  state included: a fact on the policy state that reads the activations, and the root flag and
  the next activation id monotonically (`keptGStable_pol`), and the verdicts the caller's
  activations give its pointers (`keptGStable_passesPtr`, `keptGStable_callerPasses`,
  `keptGStable_argPassR`). The callee's activation is pushed and popped inside the call, and the
  shadows of the caller's activations are kept with them (`St.StackKept.acts`).

What `KeptG` does not frame: the pointers the environment holds (`St.envHeld`, which a callee's
`ptrtoint` or external call extends), so a fact that reads them is not `KeptGStable`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **Inside the call of `f` from `s₀`, the blocks' records kept**: inside the call (`InCallR`), the
new frame owning no block, the global part's blocks (records with their lifecycle reduced) as the
caller's. The bytes are the body's owned memory. -/
structure InCallG (f : FnId) (s₀ s : St) : Prop where
  inCall : InCallR f s₀ s
  frame : TopFrameEmpty s.mem
  blocks : (globOf s.mem).blocks = (globOf s₀.mem).blocks

/-- **What a writer's call leaves its caller**: the caller's stack (`St.StackKept`) and the global
part's blocks. Its bytes are the frame rule's. -/
structure KeptG (s₀ s : St) : Prop extends St.StackKept s₀ s where
  blocks : (globOf s.mem).blocks = (globOf s₀.mem).blocks

/-- **A fact every call that leaves `KeptG` keeps.** -/
def KeptGStable (Φ : St → Prop) : Prop := ∀ s₀ s, Φ s₀ → KeptG s₀ s → Φ s

end

section
variable {w : Who}

/-- The global part's blocks give the blocks' kinds. -/
theorem kind_of_globBlocks {m m' : Mem} (h : (globOf m').blocks = (globOf m).blocks) (b : BlockId) :
    (m'.meta? b).map (·.kind) = (m.meta? b).map (·.kind) := by
  have hb := congrArg (·[b]?) h
  simp only [globOf, Array.getElem?_map] at hb
  have : ((m'.blocks[b]?).map normLive).map (·.kind) = ((m.blocks[b]?).map normLive).map (·.kind) := by
    rw [hb]
  rw [Option.map_map, Option.map_map] at this
  exact this

/-- `KeptG` is reflexive and composes. -/
theorem KeptG.refl (s : St) : KeptG s s := ⟨.refl s, rfl⟩

theorem KeptG.trans {s₁ s₂ s₃ : St} (h₁ : KeptG s₁ s₂) (h₂ : KeptG s₂ s₃) : KeptG s₁ s₃ :=
  ⟨h₁.toStackKept.trans h₂.toStackKept, h₂.blocks.trans h₁.blocks⟩

/-- **Entering with roots** gives the state inside the call, the blocks as the caller's. -/
theorem InCallG.enter {cfg : SemCfg} {f : FnId} {fn : Func} {site : FnAttrs} {args : List Val}
    {s₀ s : St} (he : EnteredR cfg f fn site args s₀ s) (hb : s.mem.blocks = s₀.mem.blocks) :
    InCallG f s₀ s :=
  ⟨he.inCall, he.frame, by simp only [globOf, hb]⟩

/-- **A write that keeps the global part** (an owned store) keeps the state inside the call. -/
theorem InCallG.of_glob {f : FnId} {s₀ s : St} {m : Mem} (h : InCallG f s₀ s)
    (hg : glob m = glob (stL.get s)) : InCallG f s₀ (stL.set m s) := by
  have hf : m.frames = s.mem.frames := congrArg Glob.frames hg
  have hi := h.inCall
  exact ⟨⟨⟨by show m.frames.tail = _; rw [hf]; exact hi.frames, hi.acts, hi.active, hi.tagged,
      by show m.frames.head?.map _ = _; rw [hf]; exact hi.usedAt, hi.errno⟩, hi.top, hi.nextAct⟩,
    topFrameEmpty_of_glob hg h.frame,
    (congrArg Glob.blocks hg).trans h.blocks⟩

/-- **A change of the top activation alone keeps the state inside the call** (`InCallG`): the
memory, the active functions, the root flag and the next id as they were, the activations below
the top one (the caller's) too. A marked store (`IR/Own/Initializes.lean`), a noted write
(`InCallG.noteWriteAt`, `IR/Own/WriterPair.lean`) and an access under exact `noalias`
(`InCallG.accessAt`, `IR/Own/Noalias.lean`) are such changes. -/
theorem InCallG.of_acts_tail {f : FnId} {s₀ s : St} (h : InCallG f s₀ s) {t : St}
    (hm : t.mem = s.mem) (ha : t.active = s.active) (ht : t.tagged = s.tagged)
    (hn : t.nextAct = s.nextAct) (hacts : t.acts.tail = s.acts.tail)
    (he : t.addrs.errno = s.addrs.errno := by first | rfl | simp) : InCallG f s₀ t := by
  have hi := h.inCall
  exact ⟨⟨⟨by rw [hm]; exact hi.frames, hacts.trans hi.acts, by rw [ha]; exact hi.active,
      by rw [ht]; exact hi.tagged, by rw [hm]; exact hi.usedAt, he.trans hi.errno⟩,
      by rw [ha]; exact hi.top,
      by rw [hn]; exact hi.nextAct⟩,
    by rw [hm]; exact h.frame, by rw [hm]; exact h.blocks⟩

/-- A noted write changes only the activations. -/
theorem noteWriteAt_fields (s : St) (q : Ptr) (n : Nat) :
    (s.noteWriteAt q n).mem = s.mem ∧ (s.noteWriteAt q n).active = s.active ∧
      (s.noteWriteAt q n).tagged = s.tagged ∧ (s.noteWriteAt q n).nextAct = s.nextAct := by
  unfold StG.noteWriteAt
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem noteWriteVia_single (s : St) (q : Ptr) (n : Nat) :
    s.noteWriteVia #[.ptr (.val q)] 0 n = s.noteWriteAt q n := rfl

/-- **A noted write leaves the activations below the top one** (`St.noteWriteVia_rest`), `q` a
pointer into the noted parameter `p`'s block: only the top activation's record of written bytes
changes. -/
theorem _root_.LLVM2Lean.IR.ArgNoteR.noteWriteAt_tail {i : Nat} {p : Ptr} {s : St}
    (hn : ArgNoteR i p s) {q : Ptr} (hb : q.blk = p.blk) (n : Nat) :
    (s.noteWriteAt q n).acts.tail = s.acts.tail := by
  obtain ⟨-, a, rest, -, T, hs, -, -, -, -, -, hr⟩ := hn
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨w', hw'⟩ := St.noteWriteVia_rest hs (ρ := #[.ptr (.val q)]) (lvl := 0) rfl hr' n
  rw [noteWriteVia_single] at hw'
  rw [hw', hs]; rfl

/-- **The `ret`'s frame pop inside the call** gives the caller `KeptG`. -/
theorem triple_popFrame_keptG {f : FnId} (s₀ : St) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => InCallG f s₀ s)
      (fun _ _ s _ => KeptG s₀ s) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h hs => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty hs.frame
  apply (Spec.popFrame (fun _ _ s _ => KeptG s₀ s) (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  obtain ⟨hb, -⟩ := popFrame_of_empty hs.frame hm
  exact ⟨hs.inCall.exit hm, by
    show (globOf m').blocks = _
    rw [← hs.blocks]; simp only [globOf, hb]⟩

/-- **The `ret`'s frame pop of a writer's call, as a local triple** (`llvm_lvcgen`'s form): from a
state where a fact `Φ` gives the state inside the call from `s₀` (`InCallG`), the owned frame `F`
passes the pop and the caller gets `KeptG s₀`; never fails. -/
theorem ltripleL_popFrame_keptG {f : FnId} (s₀ : St) (Φ : St → Prop)
    (hΦ : ∀ s, Φ s → InCallG f s₀ s) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => Φ s ∧ F r)
      (fun _ _ s _ r => KeptG s₀ s ∧ F r) QE D :=
  ((lspec_popFrame F QE D).andTriple (D' := D) (triple_popFrame_keptG (f := f) s₀ D)).conseq
    (fun _ s _ _ ⟨hΦ', hF⟩ => ⟨⟨(hΦ s hΦ').frame, hF⟩, hΦ s hΦ'⟩)
    (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩) (fun _ _ _ _ h => h)

/-! ## The call rule that frames the caller's facts -/

/-- **The call rule that frames the caller's facts on the state**, the policy state included: a
callee whose contract, from the caller's state `s₀`, leaves `KeptG s₀` keeps every caller fact
`Φ` that `KeptG` keeps, beside the callee's own pre- and postcondition and owned memory. -/
theorem ltripleL_frame_keptG {α : Type} {x : M α} {A : St → Prop} {R : LProp}
    {Q : α → St → Prop} {R' : α → LProp}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hc : ∀ s₀, LTriple stL x (fun _ s _ r => (s = s₀ ∧ A s) ∧ R r)
      (fun v _ s _ r => (Q v s ∧ KeptG s₀ s) ∧ R' v r) QE D)
    {Φ : St → Prop} (hΦ : KeptGStable Φ) :
    LTriple stL x (fun _ s _ r => (A s ∧ Φ s) ∧ R r)
      (fun v _ s _ r => (Q v s ∧ Φ s) ∧ R' v r) QE D := by
  refine (LTriple.exists (A := St)
    (P := fun s₀ _ s _ r => Φ s₀ ∧ ((s = s₀ ∧ A s) ∧ R r)) fun s₀ => ?_).pre ?_
  · exact LTriple.pure_pre fun h0 =>
      (hc s₀).post fun _ _ s _ _ ⟨⟨hq, hk⟩, hr⟩ => ⟨⟨hq, hΦ s₀ s h0 hk⟩, hr⟩
  · rintro _ s _ _ ⟨⟨hA, hΦs⟩, hr⟩
    exact ⟨s, hΦs, ⟨rfl, hA⟩, hr⟩

theorem KeptGStable.and {Φ Ψ : St → Prop} (h₁ : KeptGStable Φ) (h₂ : KeptGStable Ψ) :
    KeptGStable fun s => Φ s ∧ Ψ s :=
  fun s₀ s ⟨a, b⟩ hk => ⟨h₁ s₀ s a hk, h₂ s₀ s b hk⟩

/-- **A fact on the policy state that reads the activations, and the root flag and the next
activation id monotonically** (not the pointers the environment holds) crosses the call. -/
theorem keptGStable_pol {I : PolSt → Prop}
    (hI : ∀ p p', p'.acts = p.acts → (p.tagged = true → p'.tagged = true) →
      p.nextAct ≤ p'.nextAct → I p → I p') :
    KeptGStable fun s => I (polA.get s) :=
  fun s₀ s h hk => hI (polA.get s₀) (polA.get s) hk.acts hk.tagged hk.nextAct h

/-- **The verdict of the caller's activations on a pointer** (`StG.passesPtr`: they let an access
through it pass, or exempt its block) crosses the call: it reads the activations and the block's
kind. -/
theorem keptGStable_passesPtr (q : Ptr) (w : Bool) :
    KeptGStable fun s => s.passesPtr q w = true :=
  fun _ _ h hk => (St.passesPtr_congr hk.acts (kind_of_globBlocks hk.blocks q.blk) w hk.errno).trans
      h

/-- **A caller whose activations let an access through `q` pass** stays one across the call. -/
theorem keptGStable_callerPasses (q : Ptr) (w : Bool) :
    KeptGStable fun s => s.CallerPasses q w :=
  fun _ _ h hk => h.stackKept hk.toStackKept (kind_of_globBlocks hk.blocks q.blk) hk.errno

/-- **The caller's own parameter passing its activation's check** (`ArgPassR`) crosses the call:
the callee's activation is gone at its return, the caller's is as it was. -/
theorem keptGStable_argPassR (i : Nat) (w : Bool) (p : Ptr) :
    KeptGStable (ArgPassR i w p) :=
  fun _ _ h hk => h.congr hk.acts (kind_of_globBlocks hk.blocks p.blk) hk.errno

end

end LLVM2Lean.IR.Own

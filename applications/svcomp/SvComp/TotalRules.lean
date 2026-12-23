import SvComp.BigStepTotal
import SvComp.Logic

/-!
# Total-correctness rules for termination proofs on the adapter

A termination task is the big-step obligation `BigStepTerminates` (`SvComp/BigStepTotal.lean`):
total correctness of `main`'s big-step call with no `termBad` outcome (`TermOK`). Proofs are over
owned memory, blocks walked by `llvm_bwalk`, a body assembled by the total rules of the local
triple (`LTriple.runBM_body`, `Core/Memory/Body.lean`; `Core/Memory/ProgTotal.lean`), recursion by
`SvComp.ltripleL_call_rec_total_wf` and its forms (`SvComp/Logic.lean`). This module adds what
Clang's `-O0` output needs on top.

* **A ghost-indexed measure in body mode** (`LTriple.runBM_body_ghost`, `_wf`): at `-O0` a loop
  counter lives in an `alloca`, not in an SSA value, so a measure on `Label × Env` does not see
  it. The cut map at every frame `R` is indexed by a ghost `n` (derived from FVM's
  `runBM_total_entry_ghost_wf`), and each jump lands in the cut map at an index of smaller measure.
* **`-O0` locals that always find an address** (`SlotsA`, `body_allocaSlot_a`): out-of-memory is a
  bad end for termination, so an `alloca`'s `oom` branch must be refuted; the slots' facts carry a
  bound on the alive blocks (`Mem.AliveWithin` on the global part, `AliveG`), and each `alloca` of
  an `i32` slot finds an address (`Mem.alloca_ok_of_aliveWithin`) and counts one more. The slot's
  stores, loads and the `ret`'s pop are `IR/Own/BodyAlloca.lean`'s under these facts.
* **`main`'s contract as the obligation** (`bigStepTerminates_of_ltripleL`, with
  `ltripleL_main_of_body` at `termConfig`).
* **Initialisation of a module without globals** (`init_noGlobals`): it ends in a state with the
  start state's active functions, activations and exit state, at every oracle, whose memory has
  no alive block of positive size (`Mem.AliveWithin 0 0`: only code blocks), which is where a
  proof's `AliveWithin` bookkeeping starts (`LLVM2Lean/IR/Memory/Room.lean`).
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-- Every call target is unmonitored under the termination configuration. -/
theorem unmonitored_term (m : Module) (c : CallTarget) : Unmonitored termConfig m c := by
  simp [Unmonitored, termConfig]

/-! ## Initialisation of a module without globals -/

/-- What initialisation of a module without globals leaves: the start state's active functions,
activations, exit state, `accessFree`, and no alive block of positive size. -/
structure InitNoGlobals (s : St) : Prop where
  active : s.active = []
  acts : s.acts = []
  atexit : s.atexit = St.init.atexit
  accessFree : s.accessFree = true
  alive : s.mem.AliveWithin 0 0
  frames : s.mem.frames = []
  nonempty : 0 < s.mem.blocks.size

/-- The memory part of `InitNoGlobals`: what code-block allocation keeps. -/
def CodeOnly (s : St) : Prop :=
  s.active = [] ∧ s.acts = [] ∧ s.atexit = St.init.atexit ∧ s.tagged = false ∧
    s.mem.frames = [] ∧ s.mem.AliveWithin 0 0 ∧ 0 < s.mem.blocks.size

theorem codeOnly_bump {s : St} (k : ChoiceKind) (h : CodeOnly s) : CodeOnly (HasTicks.bump s k) := h

theorem codeOnly_allocFunc {s : St} {c : Nat} {u l : Bool} {p : Ptr} {mm : Mem} (h : CodeOnly s)
    (ha : s.mem.allocFunc c u l = .ok (p, mm)) : CodeOnly (s.setMem mm) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h6' := h6.allocFunc ha
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok ha
  exact ⟨h1, h2, h3, h4, h5, h6', by simp⟩

/-- `allocCode` keeps `CodeOnly`: every block it allocates is a code block. -/
theorem tst_allocCode_codeOnly (n : Nat) (u : Nat → Bool) :
    TST CodeOnly (IR.allocCode n u) (fun _ => CodeOnly) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (TST.forIn_prefix (fun _ _ s => CodeOnly s) (fun pre x ps => ?_) _ [] #[]).bind
    fun ps => TST.pure ps fun s h => h
  refine TST.chooseInt.bind fun c => ?_
  refine (TST.liftMem (Q := fun _ s => CodeOnly s) fun s hs => ?_).bind fun p =>
    TST.pure _ fun s h => ⟨_, rfl, h⟩
  obtain ⟨s₀, h₀, rfl⟩ := hs
  obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c (u x) Bool.false
  rw [h]
  exact codeOnly_allocFunc (codeOnly_bump _ h₀) h

/-- **A module without globals initialises into `InitNoGlobals`**, at every oracle: it only
allocates code blocks (size `0`) and fills the address table. -/
theorem init_noGlobals {m : Module} (hg : m.globals = #[]) (hk : m.kernels = []) :
    TST (· = St.init) (IR.initModule m) (fun _ s => InitNoGlobals s) := by
  have h : TST CodeOnly (IR.initModule m) (fun _ => CodeOnly) := by
    unfold IR.initModule
    rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
    dsimp only
    rw [hg]
    simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
    rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
    refine (tst_allocCode_codeOnly _ _).bind fun funcs => ?_
    refine (tst_allocCode_codeOnly _ _).bind fun decls => ?_
    refine TST.bind (R := fun _ => CodeOnly) ?_ fun bl => ?_
    · refine TST.forIn_list (fun _ => CodeOnly) fun x _ b => ?_
      refine (TST.forIn_list (fun _ => CodeOnly) fun l _ b' => ?_).bind fun r =>
        TST.pure _ fun s h => h
      refine TST.chooseInt.bind fun c => ?_
      refine (TST.liftMem (Q := fun _ => CodeOnly) fun s hs => ?_).bind fun p =>
        TST.pure _ fun s h => h
      obtain ⟨s₀, h₀, rfl⟩ := hs
      obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
      rw [h]
      exact codeOnly_allocFunc (codeOnly_bump _ h₀) h
    · exact (TST.modify (Q := fun _ => CodeOnly) fun s hs => hs).bind fun _ =>
        TST.pure (Q := fun _ => CodeOnly) () fun _ h => h
  refine h.conseq (fun s hs => ?_) fun _ s ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h1, h2, h3, by simp [StG.accessFree, h2, h4], h6, h5, h7⟩
  subst hs
  exact ⟨rfl, rfl, rfl, rfl, rfl, Mem.aliveWithin_empty, by decide⟩

/-! ## Over owned memory

The termination kit for proofs over owned memory (`LTriple stL`, the body walk `llvm_bwalk`):
the body of a function from blocks proved at a ghost index (`LTriple.runBM_body_ghost_wf`), the
`-O0` locals as `alloca` slots that never run out of addresses (`SlotsA`), `main`'s call
(`ltripleL_main_of_body` in `SvComp/Logic.lean`, at `termConfig`), and the reading of its contract
as the big-step obligation (`bigStepTerminates_of_ltripleL`). -/

section Own
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- **A function body over owned memory, total correctness, with a well-founded ghost measure**, in
body mode (`LTriple.runBM_body` with a ghost): a cut map `I R n j` at every frame `R`, indexed by a
ghost `n` that it ties to the state (a counter held in an `alloca` slot); each block entered at
index `n` returns in `Q` or jumps into the cut map at an index below `n` in `rel`. Any divergence
postcondition, `DivPost.total` included. -/
theorem LTriple.runBM_body_ghost_wf {W : Type} {rel : W → W → Prop} (hwf : WellFounded rel)
    {body : Label × Env → BMl Ret}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (I : LProp → W → Label × Env → SemM.Assn St Event) (j : Label × Env)
    (hentry : ∀ R o s hi, Wf (stL.get s) ∧ own (R ∗ P o s hi) (stL.get s) → ∃ n, I R n j o s hi)
    (hbody : ∀ R n l ρ, Triple (body (l, ρ)) (I R n (l, ρ))
      (fun v o s hi => Wf (stL.get s) ∧ own (R ∗ Q v o s hi) (stL.get s))
      (fun j' o s hi => ∃ n', rel n' n ∧ I R n' j' o s hi,
        (fun e s hi => Wf (stL.get s) ∧ own (R ∗ QE e s hi) (stL.get s), D))) :
    LTriple stL (runBM body j) P Q QE D := by
  intro R
  refine FVM.runBM_total_entry_ghost_wf hwf (fun j' n => I R n j') j
    (fun o s hi hp => by
      obtain ⟨n, hn⟩ := hentry R o s hi hp
      have hle : I R n j ⊑ ⨆ n', I R n' j := le_iSup_of_le n PartialOrder.rel_refl
      exact hle o s hi hn)
    (fun ⟨l, ρ⟩ n => ⟨fun o s hi hp => by
      rw [ExceptT.wp_apply_eq]
      refine wp_mono (fun r o' s' hi' h => ?_) (fun _ _ _ h => h)
        (by have hw := (hbody R n l ρ).le_wp o s hi hp; rw [ExceptT.wp_apply_eq] at hw; exact hw)
      cases r with
      | error j' =>
        obtain ⟨n', hlt, hI⟩ := h
        have hle : I R n' j' ⊑ ⨆ n'', ⌜rel n'' n⌝ ⊓ I R n'' j' :=
          le_iSup_of_le n' (le_meet _ _ _ (le_ofProp _ _ hlt) PartialOrder.rel_refl)
        exact hle o' s' hi' hI
      | ok v => exact h⟩)

/-- **The same with a `Nat` ghost** (`rel := (· < ·)`). -/
theorem LTriple.runBM_body_ghost {body : Label × Env → BMl Ret}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (I : LProp → Nat → Label × Env → SemM.Assn St Event) (j : Label × Env)
    (hentry : ∀ R o s hi, Wf (stL.get s) ∧ own (R ∗ P o s hi) (stL.get s) → ∃ n, I R n j o s hi)
    (hbody : ∀ R n l ρ, Triple (body (l, ρ)) (I R n (l, ρ))
      (fun v o s hi => Wf (stL.get s) ∧ own (R ∗ Q v o s hi) (stL.get s))
      (fun j' o s hi => ∃ n', n' < n ∧ I R n' j' o s hi,
        (fun e s hi => Wf (stL.get s) ∧ own (R ∗ QE e s hi) (stL.get s), D))) :
    LTriple stL (runBM body j) P Q QE D :=
  LTriple.runBM_body_ghost_wf Nat.lt_wfRel.wf I j hentry hbody

/-- The alive blocks' ranges read off the global part (`Mem.occupied` there). -/
def occG (g : Glob) : List Layout.Range := (g.blocks.toList.filter (·.live = .alive)).map (·.range)

theorem occG_globOf (m : Mem) : occG (globOf m) = m.occupied := by
  simp only [occG, globOf, Mem.occupied, Array.toList_map, List.filter_map, List.map_map]
  have hf : ((fun x : BlockMeta => decide (x.live = Live.alive)) ∘ normLive) =
      fun x => decide (x.live = Live.alive) := by
    funext k; simp only [Function.comp_def, normLive_live]
  have hr : ((fun x : BlockMeta => x.range) ∘ normLive) = fun x => x.range := by
    funext k; rfl
  rw [hf, hr]

/-- `Mem.AliveWithin` read off the global part. -/
def AliveG (n S : Nat) (g : Glob) : Prop :=
  ((occG g).filter (·.size ≠ 0)).length ≤ n ∧ ∀ r ∈ occG g, r.size ≤ S

theorem aliveG_iff {n S : Nat} {m : Mem} : AliveG n S (globOf m) ↔ m.AliveWithin n S := by
  simp only [AliveG, occG_globOf]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem AliveG.allocaG {n S size align : Nat} {p : Ptr} {g g' : Glob} (h : AliveG n S g)
    (hA : AllocaG size align .alive p g g') (hsz : size ≤ S) : AliveG (n + 1) S g' := by
  obtain ⟨-, -, x, fr, frs, -, rfl⟩ := hA
  have ho : occG (allocaGlob g size align x .alive fr frs) =
      occG g ++ [(newMeta size align x .stack .alive).range] := by
    simp [occG, allocaGlob, Array.toList_push, List.filter_append, normLive]
  obtain ⟨hc, hs⟩ := h
  refine ⟨?_, ?_⟩ <;> rw [ho]
  · rw [List.filter_append, List.length_append]
    have : (List.filter (fun r => decide (r.size ≠ 0))
        [(newMeta size align x .stack .alive).range]).length ≤ 1 := by
      simp only [List.filter_cons, List.filter_nil]; split <;> simp
    omega
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact hs r hr
    · exact hsz


section
variable {w : Who}

/-- **A step whose whole-state run raises no error**, as a local triple: a contract over owned memory
whose error assertion the run never reaches (`ht`), from the states of `Φ`, has any error
assertion. -/
theorem ltripleL_noErr {α : Type} {x : M α}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE QE' : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event}
    {D : DivPost Event} (h : LTriple stL x P Q QE D) {Φ : St → Prop}
    (ht : Triple x (fun _ s _ => Φ s) (fun _ _ _ _ => True) (fun _ _ _ => False, DivPost.partial)) :
    LTriple stL x (fun o s hi r => P o s hi r ∧ Φ s) Q QE' D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP, hΦ⟩ => ?_⟩
  have h₁ := (h R).le_wp o s hi ⟨hwf, b, c, hj, r₁, r₂, hr, hR, hP⟩
  have h₂ := ht.le_wp o s hi hΦ
  rw [SemM.wp_eq] at h₁ h₂ ⊢
  revert h₁ h₂
  cases x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a => exact fun h₁ _ => h₁
    | error e => exact fun _ h₂ => h₂.elim
  | div t => exact fun h₁ _ => h₁

/-- **An `alloca` with room does not fail** (`Mem.alloca_ok_of_aliveWithin`): in a function, below
`2 ^ 63` bytes, with at most `n` alive blocks of positive size each of at most `S` bytes and the
arithmetic room below the target's bound. -/
theorem triple_alloca_ok {size align c n S : Nat} (hs : size < Mem.maxAlloc)
    (hroom : max align 1 * (size + S + 1) * (n + 1) + size < Mem.layout.top) :
    Triple (LHeap.access (H := Mem) w (.alloca size align false c) : M Ptr)
      (fun _ s _ => s.mem.frames ≠ [] ∧ s.mem.AliveWithin n S) (fun _ _ _ _ => True)
      (fun _ _ _ => False, DivPost.partial) :=
  ⟨fun o s hi ⟨hf, ha⟩ => by
    obtain ⟨p, m', hok⟩ := Mem.alloca_ok_of_aliveWithin (sd := false) (c := c) hf hs ha hroom
    show wp (liftMem (·.alloca size align false c) : M Ptr) _ _ o s hi
    rw [SemM.wp_eq, run_liftMem, hok]
    trivial⟩

end

/-! ## `i32` slots that leave room -/

/-- **The facts of a body's `i32` slots, with room for more** (`SlotsΦ`, `IR/Own/BodyAlloca.lean`):
the fast path, the innermost frame owning exactly the slots `ps` (newest first), their guards; and
at most `k + |ps|` alive blocks of positive size, each of at most 4 bytes (`AliveG`, the global
part's `Mem.AliveWithin`): `k` the caller had, one per slot. A termination proof carries it so that
each `alloca` finds an address (`oom` is a bad end for termination). -/
def SlotsA (k : Nat) (ps : List Ptr) (s : St) : Prop :=
  SlotsΦ ps s ∧ AliveG (k + ps.length) 4 (glob (stL.get s))

section
variable {w : Who}

theorem SlotsA.frames {k : Nat} {ps : List Ptr} {s : St} (h : SlotsA k ps s) : s.mem.frames ≠ [] :=
  h.1.frames

theorem SlotsA.alive {k : Nat} {ps : List Ptr} {s : St} (h : SlotsA k ps s) :
    s.mem.AliveWithin (k + ps.length) 4 :=
  aliveG_iff.1 h.2

theorem SlotsA.keepG {k : Nat} {ps : List Ptr} {s : St} {m : Mem} (h : SlotsA k ps s)
    (hf : m.frames = s.mem.frames) (hb : (glob m).blocks = (glob (stL.get s)).blocks) :
    SlotsA k ps (stL.set m s) := by
  refine ⟨h.1.keepG hf hb, ?_⟩
  have ho : occG (glob (stL.get (stL.set m s))) = occG (glob (stL.get s)) := by
    show occG (glob m) = _; simp only [occG, hb]
  have h2 := h.2
  unfold AliveG at h2 ⊢
  rw [ho]; exact h2

theorem SlotsA.keep {k : Nat} {ps : List Ptr} {s : St} {m : Mem} (h : SlotsA k ps s)
    (hg : glob m = glob (stL.get s)) : SlotsA k ps (stL.set m s) :=
  h.keepG (congrArg Glob.frames hg) (congrArg Glob.blocks hg)

theorem SlotsA.charge {k : Nat} {ps : List Ptr} {s : St} {m : Mem} {n : Nat} (h : SlotsA k ps s)
    (hg : glob m = chargedG (glob (stL.get s)) n) : SlotsA k ps (stL.set m s) :=
  h.keepG (congrArg Glob.frames hg) (by rw [hg]; rfl)

theorem SlotsA.bump {k : Nat} {ps : List Ptr} {s : St} (c : ChoiceKind) (h : SlotsA k ps s) :
    SlotsA k ps (HasTicks.bump s c) := h

/-- **An `alloca` of an `i32` slot adds it** in front, with one more alive block. -/
theorem SlotsA.alloca {k : Nat} {ps : List Ptr} (p : Ptr) (s : St) (m' : Mem) (h : SlotsA k ps s)
    (hA : AllocaG ((1#32).toNat * (Ty.int 32).allocSize) (alignOr (Ty.int 32) 4) .alive p
      (glob (stL.get s)) (glob m')) : SlotsA k (p :: ps) (stL.set m' s) :=
  ⟨h.1.alloca (by decide) (by decide) (by decide) p s m' hA,
    by
      have := h.2.allocaG hA (by decide)
      show AliveG (k + (ps.length + 1)) 4 (glob m')
      rwa [Nat.add_assoc] at this⟩

/-- The stack charge under the slots' facts, the adapter's semantics having no stack budget
(`semCfg.budget = none`). -/
theorem body_stackCharge_a (k : Nat) (ps : List Ptr) {n : Nat} (D : DivPost Event) (F : LProp) :
    LTriple stL (stackWrite (Stack.charge semCfg.budget n) : M Unit)
      (fun _ s _ r => (SlotsA k ps s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ SlotsA k ps s) ∧ F r) (fun _ _ _ _ => False) D :=
  body_stackCharge (B := semCfg.budget) (SlotsA k ps) (SlotsA k ps) (fun _ _ _ h => nomatch h)
    (fun _ _ h hg => h.charge hg) D F

/-- `chooseInt` under the slots' facts. -/
theorem body_chooseInt_a (k : Nat) (ps : List Ptr) (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => (SlotsA k ps s ∧ True) ∧ F r)
      (fun _ _ s _ r => SlotsA k ps s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseInt (SlotsA k ps) (fun _ h => h.bump _) D F

/-- **An `i32` slot's `alloca` that finds an address** (`LTriple.bodySpecNew`): the new slot in
front, `SlotsA k (p :: ps)` after; no `oom` (the error assertion `False`, in the shape
`bodySpecNew` takes), when the alive blocks leave room (`hroom`, decided by `decide` on literal
counts: `16 * (k + |ps| + 1) + 4 < 2 ^ 47`). -/
theorem body_allocaSlot_a (k : Nat) (ps : List Ptr) {c : Nat}
    (hroom : max (alignOr (Ty.int 32) 4) 1 * ((1#32).toNat * (Ty.int 32).allocSize + 4 + 1) *
      (k + ps.length + 1) + (1#32).toNat * (Ty.int 32).allocSize < Mem.layout.top)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca ((1#32).toNat * (Ty.int 32).allocSize)
        (alignOr (Ty.int 32) 4) false c) : M Ptr)
      (fun _ s _ r => (SlotsA k ps s ∧ True) ∧ F r)
      (fun p _ s _ r => SlotsA k (p :: ps) s ∧
        (slotU p ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun _ _ _ r => False ∧ F r) D :=
  (ltripleL_noErr (body_allocaSlot (by decide) (SlotsA k ps) (fun p => SlotsA k (p :: ps))
    (fun _ h => h.frames) (fun p s m' h hA => h.alloca p s m' hA) D F)
    (Φ := SlotsA k ps) ⟨fun o s hi h =>
      (triple_alloca_ok (by decide) hroom).le_wp o s hi ⟨h.frames, h.alive⟩⟩).pre
    fun _ _ _ _ h => ⟨h, h.1.1⟩

/-- **The first store into an `i32` slot** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slotU_a {k : Nat} {ps : List Ptr} {q : Ptr} (x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsA k ps s ∧ q ∈ ps) ∧
        (slotU q ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsA k ps s) ∧ (slotI 32 q x ∗ F) r) (fun _ _ _ _ => False)
      D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotsA k ps)
      (fun _ h => (h.1.2.2.2 q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A store into an `i32` slot holding `y`** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slot_a {k : Nat} {ps : List Ptr} {q : Ptr} (y x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsA k ps s ∧ q ∈ ps) ∧ (slotI 32 q y ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsA k ps s) ∧ (slotI 32 q x ∗ F) r) (fun _ _ _ _ => False)
      D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slot (wd := 32) (by decide) y x (by decide) (SlotsA k ps)
      (fun _ h => (h.1.2.2.2 q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A load from an `i32` slot holding `x`** under the slots' facts (`q ∈ ps`). -/
theorem body_loadInt32_slot_a {k : Nat} {ps : List Ptr} {q : Ptr} (x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4)
      (fun _ s _ r => (SlotsA k ps s ∧ q ∈ ps) ∧ (slotI 32 q x ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val x) ∧ SlotsA k ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SlotsA k ps)
      (fun _ h => (h.1.2.2.2 q hq).2) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **The `ret`'s pop of the slots `ps`** (their atoms `Ds`) under their facts: the records freed,
the slots dropped (`body_popFrame_slots_k`). -/
theorem body_popFrame_slots_a (k : Nat) (ps : List Ptr) (Ds : List LProp)
    (hD : SlotsRec Ds (ps.map Ptr.blk)) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => (SlotsA k ps s ∧ True) ∧ (sepList Ds ∗ F) r)
      (fun _ _ _ _ r => True ∧ ((fun _ => True) ∗ F) r) (fun _ _ _ _ => False) D :=
  (body_popFrame_slots_k ps Ds hD D F).pre fun _ _ _ _ ⟨⟨h, t⟩, hr⟩ => ⟨⟨h.1, t⟩, hr⟩

end


/-! ### Entering `main` with room -/

/-- **Entering a function with no `memory(...)` attribute keeps `accessFree`**: its activation
grants `readwrite`. -/
theorem accessFree_enterSt {cfg : SemCfg} {f : FnId} {s : St} (h : s.accessFree = true)
    (a : FnAttrs) (ha : a.mem = {}) : (enterSt cfg f a s).accessFree = true := by
  simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and, enterSt, StG.setMem, StG.setActs,
    StG.setActive] at h ⊢
  simp [List.all_cons, h, FnAttrs.act, ha, MemEffects.uniform?]

/-- **The slots' facts at a body's entry**, no slot yet: entered on the fast path from a state with
at most `k` alive blocks of positive size, each of at most 4 bytes. -/
theorem slotsA_enter {f : FnId} {a : FnAttrs} {s : St} {k : Nat} (hf : s.accessFree = true)
    (ha : a.mem = {}) (haw : s.mem.AliveWithin k 4) : SlotsA k [] (enterSt semCfg f a s) := by
  obtain ⟨fr, frs, h1, h2⟩ := enterSt_topFrameEmpty semCfg f a s
  refine ⟨⟨accessFree_enterSt hf a ha, ⟨fr, frs, h1, h2⟩, List.nodup_nil, fun _ h => nomatch h⟩, ?_⟩
  exact aliveG_iff.2 (haw.of_blocks rfl)

/-- **The big-step obligation of a termination task from a native contract on `main`**: admission
for termination, an initialisation into `I` (with `Mem.Wf`, `init_wf`), and a total contract of
`main`'s call over owned memory from a state of `I` owning nothing, with no error. -/
theorem bigStepTerminates_of_ltripleL {m : Module} {main : FnId} {I : St → Prop}
    (hadm : admitModule termConfig m = .ok main)
    (hinit : TST (· = St.init) (IR.initModule m) (fun _ => I))
    (hc : LTriple stL (call termConfig m ⟨.fn main, [], [], {}⟩ : M Ret)
      (fun _ s _ r => I s ∧ emp r) (fun _ _ _ _ _ => True) (fun _ _ _ _ => False) DivPost.total) :
    BigStepTerminates m main (fun s => I s ∧ s.mem.Wf) :=
  ⟨hadm, init_wf hinit, triple_of_ltripleL_pure (A := fun _ s _ => I s)
    (B := fun _ _ _ _ => True) (hc.post fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ hs => ⟨hs.2, hs.1, own_emp _⟩) fun _ _ _ _ _ _ _ _ _ => trivial⟩

end Own

end SvComp

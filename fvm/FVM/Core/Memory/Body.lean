import FVM.Core.Memory.Prog
import FVM.Core.Logic.Contracts

/-!
# The body view: a body proved over the whole state, inside a local triple

Part of the memory layer's program logic (docs: memory layer, "The body view"). A local triple
`LTriple L x P Q QE D` is, by definition, a plain triple (`Std.WP.Triple`) beside every assertion
`R` (`FVM/Core/Memory/Prog.lean`). A body (a function's control-flow graph, or any program) can
therefore be proved beside one fixed `R` over the whole state, as a walk of plain triples proves it,
and the local triple read back off it with no new rule. This module gives the pieces:

* **the body's state** `Body L R As Φ s`: the memory model's invariant, the owned memory as the
  separating conjunction `sepList As` of a literal list of atoms beside `R`, and the facts `Φ` on
  the state. A structure, so that a walk carries it as one hypothesis and never looks inside;
* **a local triple as a plain triple on the body's state**: `LTriple.bodySpecAt` (a triple whose
  owned atom `A` sits at a known position of the list, the others beside it; the side condition `C`
  a goal of its own; the answer fixed, so that the rest of the program sees the value),
  `LTriple.bodySpec0` (a step that touches no atom, such as a check), `LTriple.bodySpec` (the answer
  free). Each holds at every postcondition, so a walk applies it as a backward rule, with no
  entailment;
* **the local triple from the body**: `LTriple.ofBody` (any program), `LTriple.runBM_body` (a
  control-flow graph with a plain cut map beside each `R`; `cutBody`, the cut map from its
  functional part with the body's state in the hole, as `cutOf`), `LTriple.runBM_body_ghost_wf`
  and `LTriple.runBM_body_ghost` (a cut map indexed by a ghost that the state ties, such as a
  counter held in memory, lowered by each jump in a well-founded order or in `Nat`), the entry and
  the exit `Body.ofPre`, `Body.toPost` (and `Body.ofPre1`, `Body.toPost1`, `Body.of`, `Body.to`);
* **the frame lemma of one request over the whole memory**, from its guarded locality `LocalG`:
  `LocalG.body_ok`, `LocalG.body_err`.

The steps that create, drop or hand over atoms are in `FVM.Core.Memory.BodyCall`, and the walker
that applies these rules, `BodyWalk`, in `FVM.Core.Memory.BodyWalk`.
-/

open Lean.Order Std.WP

namespace FVM.Memory

open FVM FVM.SemM MemModel LawfulMemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E : Type}

/-- **The separating conjunction of a list of atoms**, `A₁ ∗ … ∗ Aₙ ∗ emp`: the body view's owned
memory, whose atoms a walk finds by their position in the list (`MProp.sepAll As id`). -/
def sepList : List (MProp Blk Loc Cell Info) → MProp Blk Loc Cell Info
  | [] => emp
  | A :: As => A ∗ sepList As

/-- **The body's state**: the invariant, the frame `R` and the owned atoms `As`, the facts `Φ`. -/
structure Body (L : Lens σ μ) (R : MProp Blk Loc Cell Info)
    (As : List (MProp Blk Loc Cell Info)) (Φ : σ → Prop) (s : σ) : Prop where
  /-- the memory model's invariant, at the memory the lens reaches -/
  wf : Wf (L.get s)
  /-- the assertion `R` beside the atoms, owned -/
  own : own (R ∗ sepList As) (L.get s)
  /-- the facts on the state -/
  facts : Φ s

/-- A pure fact beside an owned atom is a fact beside the ownership. -/
theorem own_sep_pure {R A : MProp Blk Loc Cell Info} {φ : Prop} {m : μ} :
    own (R ∗ fun r => φ ∧ A r) m ↔ φ ∧ own (R ∗ A) m := by
  constructor
  · rintro ⟨b, c, hj, a, b', hab, hR, hφ, hA⟩
    exact ⟨hφ, b, c, hj, a, b', hab, hR, hA⟩
  · rintro ⟨hφ, b, c, hj, a, b', hab, hR, hA⟩
    exact ⟨b, c, hj, a, b', hab, hR, hφ, hA⟩

/-- `wp_mono` at one oracle: the postcondition implication needed only at the oracle of the run
(the effects layer's `SemM.wp_mono_at`). -/
theorem wp_mono_at {α : Type} {x : SemM ε σ E α} {post post' : α → Assn σ E}
    {EU EU' : ε → σ → List E → Prop} {D : DivPost E} {o : Orc}
    (hp : ∀ a s h, post a o s h → post' a o s h) (he : ∀ e s h, EU e s h → EU' e s h)
    {s : σ} {h : List E} : wp x post (EU, D) o s h → wp x post' (EU', D) o s h :=
  SemM.wp_mono_at hp he

/-- The atoms' order does not matter. -/
theorem sepList_perm {As Bs : List (MProp Blk Loc Cell Info)} (h : As.Perm Bs) :
    sepList As = sepList Bs := by
  induction h with
  | nil => rfl
  | cons A _ ih => simp only [sepList, ih]
  | swap A B As =>
    simp only [sepList]
    rw [← sep_assoc, sep_comm B A, sep_assoc]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

variable {L : Lens σ μ} {α : Type}

/-- **A local triple from its body over the whole state**: a plain triple between the body's
states beside every assertion `R` (soundness of the view: `intro R`). -/
theorem LTriple.ofBody {x : SemM ε σ E α} {Φ : σ → Prop} {As : List (MProp Blk Loc Cell Info)}
    {Ψ : α → σ → Prop} {Bs : α → List (MProp Blk Loc Cell Info)}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (h : ∀ R, Triple x (fun _ s _ => Body L R As Φ s) (fun v _ s _ => Body L R (Bs v) (Ψ v) s)
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D)) :
    LTriple L x (fun _ s _ r => Φ s ∧ sepList As r) (fun v _ s _ r => Ψ v s ∧ sepList (Bs v) r)
      QE D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  obtain ⟨hΦ, hown⟩ := own_sep_pure.1 hown
  exact wp_mono (fun v o s hi ⟨hwf, hown, hΨ⟩ => ⟨hwf, own_sep_pure.2 ⟨hΨ, hown⟩⟩)
    (fun _ _ _ h => h) ((h R).le_wp o s hi ⟨hwf, hown, hΦ⟩)

/-- **A local triple as a plain triple on the body's state**: the step's atom `A` first, the rest of
the atoms beside it. The precondition is the body's state and the rest of the program from the new
body's state, so that a walk applies it backward at every postcondition, as it applies any plain
triple. -/
theorem LTriple.bodySpec {x : SemM ε σ E α} {A : MProp Blk Loc Cell Info}
    {A' : α → MProp Blk Loc Cell Info} {Φ : σ → Prop} {Ψ : α → σ → Prop} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => Φ s ∧ (A ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (A' v ∗ F) r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (Rest : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R (A :: Rest) Φ s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (A' v :: Rest) (Ψ v) s' → Q v o s' hi')) Q (EU, D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨hb, hk⟩ := hp
  have := (h (sepList Rest) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨hb.facts, hb.own⟩⟩
  exact wp_mono_at (fun v s' hi' ⟨hwf, hown⟩ => by
      obtain ⟨hΨ, hown⟩ := own_sep_pure.1 hown
      exact hk v s' hi' ⟨hwf, hown, hΨ⟩)
    (fun _ _ _ ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr fun _ h => h).elim) this

/-- **A control-flow graph with a plain cut map beside each assertion**: the program-logic
layer's `runBM_total_entry` beside every `R`. -/
theorem LTriple.runBM_body {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Blk Loc Cell Info σ E} {Q : T' → SAssn Blk Loc Cell Info σ E}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (I : MProp Blk Loc Cell Info → Label × Args → Assn σ E) (m : Label × Args → Nat)
    (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → I R j o s hi)
    (hbody : ∀ R j, Triple (body j) (I R j)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' => ⌜m j' < m j⌝ ⊓ I R j',
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  fun R => FVM.runBM_total_entry (I R) m j (fun o s hi h => hentry R o s hi h) (hbody R)

/-- **A control-flow graph with a ghost-indexed cut map beside each assertion, total correctness,
with a well-founded measure on the ghost**: the program-logic layer's `runBM_total_entry_ghost_wf`
beside every `R`, its joins written as existentials. Provisional. The cut map `I R j n` is indexed
by a ghost `n` that it ties to the state, such as a counter held in memory, which a measure on the
label and arguments (`LTriple.runBM_body`) does not see. The entry gives the cut map at some index,
and each block entered at `n` returns in `Q` or jumps into the cut map at an index below `n` in
`rel`. Any divergence postcondition. -/
theorem LTriple.runBM_body_ghost_wf {Label Args T' W : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Blk Loc Cell Info σ E} {Q : T' → SAssn Blk Loc Cell Info σ E}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E} {rel : W → W → Prop}
    (hwf : WellFounded rel) (I : MProp Blk Loc Cell Info → Label × Args → W → Assn σ E)
    (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → ∃ n, I R j n o s hi)
    (hbody : ∀ R j n, Triple (body j) (I R j n)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' o s hi => ∃ n', rel n' n ∧ I R j' n' o s hi,
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  fun R => FVM.runBM_total_entry_ghost_wf hwf (I R) j
    (fun o s hi h => let ⟨n, hn⟩ := hentry R o s hi h
      (le_iSup_of_le n PartialOrder.rel_refl : I R j n ⊑ ⨆ n, I R j n) o s hi hn)
    fun j n => ⟨PartialOrder.rel_trans (hbody R j n).le_wp (WP.wp_econs _ _ _ _
      ⟨fun j' o s hi ⟨n', hlt, hI⟩ =>
        (le_iSup_of_le n' (le_meet _ _ _ (le_ofProp _ _ hlt) PartialOrder.rel_refl) :
          I R j' n' ⊑ ⨆ n', ⌜rel n' n⌝ ⊓ I R j' n') o s hi hI,
       PartialOrder.rel_refl⟩)⟩

/-- **`LTriple.runBM_body_ghost_wf` with a `Nat` ghost** (`rel := (· < ·)`): each jump lowers the
counter. Provisional. -/
theorem LTriple.runBM_body_ghost {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Blk Loc Cell Info σ E} {Q : T' → SAssn Blk Loc Cell Info σ E}
    {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (I : MProp Blk Loc Cell Info → Label × Args → Nat → Assn σ E) (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → ∃ n, I R j n o s hi)
    (hbody : ∀ R j n, Triple (body j) (I R j n)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' o s hi => ∃ n', n' < n ∧ I R j' n' o s hi,
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  LTriple.runBM_body_ghost_wf Nat.lt_wfRel.wf I j hentry hbody

/-- **The frame lemma of one request, from its `LocalG`, over the whole memory**: the frame
condition that a proof over the whole state otherwise states by hand per request, derived once for
every request. -/
theorem LocalG.body_ok [LawfulMemModel μ] {β : Type} {o : Op β} {G : Γ → Prop}
    {pre : MProp Blk Loc Cell Info} {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop}
    {fails : Err → Prop} (hloc : LocalG μ o G pre post G' fails) {R : MProp Blk Loc Cell Info}
    {m m' : μ} {v : β} (hwf : Wf m) (hG : G (glob m)) (hown : own (R ∗ pre) m)
    (hr : MemModel.run o m = .ok (v, m')) :
    Wf m' ∧ own (R ∗ post v) m' ∧ G' v (glob m) (glob m') := by
  obtain ⟨r, c, hj, a, b, hab, hR, hpre⟩ := hown
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  have := hloc m b ac hwf hG hbac.comm hpre
  rw [hr] at this
  obtain ⟨hG', b', hpost, hj'⟩ := this
  obtain ⟨ab', hab', hcab'⟩ := Res.Join.assoc hac.comm hj'
  exact ⟨wf_run o _ m' v hwf hr, ⟨ab', c, hcab', a, b', hab', hR, hpost⟩, hG'⟩

/-- Its error half: a request from an owned precondition fails only as `LocalG` allows. -/
theorem LocalG.body_err {β : Type} {o : Op β} {G : Γ → Prop}
    {pre : MProp Blk Loc Cell Info} {post : β → MProp Blk Loc Cell Info} {G' : β → Γ → Γ → Prop}
    {fails : Err → Prop} (hloc : LocalG μ o G pre post G' fails) {R : MProp Blk Loc Cell Info}
    {m : μ} {e : Err} (hwf : Wf m) (hG : G (glob m)) (hown : own (R ∗ pre) m)
    (hr : MemModel.run o m = .error e) : fails e := by
  obtain ⟨r, c, hj, a, b, hab, hR, hpre⟩ := hown
  obtain ⟨ac, hac, hbac⟩ := Res.Join.assoc hab.comm hj.comm
  have := hloc m b ac hwf hG hbac.comm hpre
  rw [hr] at this
  exact this

/-- Two lists of atoms, appended. -/
theorem sepList_append (As Bs : List (MProp Blk Loc Cell Info)) :
    sepList (As ++ Bs) = (sepList As ∗ sepList Bs) := by
  induction As with
  | nil => simp only [List.nil_append, sepList, emp_sep]
  | cons A As ih => simp only [List.cons_append, sepList, ih, sep_assoc]

/-- **A local triple at a position of the atom list**, with a side condition `C` (a goal of its
own, never mixed into the body's state) and the answer fixed (`v = e`), so that the rest of the
program sees the value: the atom at position `|l₁|` is the step's, the others beside it, and the
position is kept. -/
theorem LTriple.bodySpecAt {x : SemM ε σ E α} {A A' : MProp Blk Loc Cell Info} {Φ Ψ C : σ → Prop}
    {e : α} {D : DivPost E}
    (h : ∀ F, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (A ∗ F) r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ (A' ∗ F) r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (l₁ l₂ : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ A :: l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R (l₁ ++ A' :: l₂) Ψ s' → Q e o s' hi')) Q (EU, D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have hown : own (R ∗ (A ∗ sepList (l₁ ++ l₂))) (L.get s) := by
    have := hb.own; rwa [sepList_perm List.perm_middle] at this
  have := (h (sepList (l₁ ++ l₂)) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨⟨hb.facts, hc⟩, hown⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_)
    (fun _ _ _ ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr fun _ h => h).elim) this
  obtain ⟨hwf, hown'⟩ := hpost
  obtain ⟨⟨hv, hΨ⟩, hown''⟩ := own_sep_pure.1 hown'
  subst hv
  refine hk s' hi' ⟨hwf, ?_, hΨ⟩
  rw [sepList_perm List.perm_middle]; exact hown''

/-- **A plain cut map from its functional part**: `cutOf`'s hole filled with the body's state beside
the assertion `R` instead of `G s ∧ S r`. -/
def cutBody {J : Type} (L : Lens σ μ) (F : J → Prop → Prop) (Φ : σ → Prop)
    (As : List (MProp Blk Loc Cell Info)) (R : MProp Blk Loc Cell Info) : J → Assn σ E :=
  fun j _ s _ => F j (Body L R As Φ s)

/-- **The entry**: a local triple's precondition over the atoms gives the body's state. -/
theorem Body.ofPre {R : MProp Blk Loc Cell Info} {Φ : σ → Prop}
    {As : List (MProp Blk Loc Cell Info)} {s : σ}
    (h : Wf (L.get s) ∧ FVM.Memory.own (R ∗ fun r => Φ s ∧ sepList As r) (L.get s)) :
    Body L R As Φ s :=
  let ⟨hwf, hown⟩ := h; let ⟨hΦ, hown⟩ := own_sep_pure.1 hown; ⟨hwf, hown, hΦ⟩

/-- **The exit**: the body's state gives a local triple's postcondition over the atoms. -/
theorem Body.toPost {R : MProp Blk Loc Cell Info} {Φ : σ → Prop}
    {As : List (MProp Blk Loc Cell Info)} {s : σ} {φ : Prop} (hb : Body L R As Φ s) (hφ : φ) :
    Wf (L.get s) ∧ FVM.Memory.own (R ∗ fun r => (φ ∧ Φ s) ∧ sepList As r) (L.get s) :=
  ⟨hb.wf, own_sep_pure.2 ⟨⟨hφ, hb.facts⟩, hb.own⟩⟩

/-- One atom. -/
theorem sepList_one (A : MProp Blk Loc Cell Info) : sepList [A] = A := by
  simp only [sepList, sep_emp]

/-- **A local triple that touches no atom, as a plain triple on the body's state**: a check, or the
pop of a call frame. The facts move from `Φ` to `Ψ`, the atoms stay. -/
theorem LTriple.bodySpec0 {x : SemM ε σ E α} {Φ Ψ C : σ → Prop} {e : α} {D : DivPost E}
    (h : ∀ F : MProp Blk Loc Cell Info, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ F r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ F r) (fun _ _ _ _ => False) D)
    (R : MProp Blk Loc Cell Info) (As : List (MProp Blk Loc Cell Info)) (Q : α → Assn σ E)
    (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R As Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R As Ψ s' → Q e o s' hi')) Q (EU, D) := by
  refine ⟨fun o s hi hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hb, hc⟩, hk⟩ := hp
  have := (h (sepList As) R).le_wp o s hi ⟨hb.wf, own_sep_pure.2 ⟨⟨hb.facts, hc⟩, hb.own⟩⟩
  refine wp_mono_at (fun v s' hi' hpost => ?_)
    (fun _ _ _ ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr fun _ h => h).elim) this
  obtain ⟨hwf, hown'⟩ := hpost
  obtain ⟨⟨hv, hΨ⟩, hown''⟩ := own_sep_pure.1 hown'
  subst hv
  exact hk s' hi' ⟨hwf, hown'', hΨ⟩

/-- The entry with one atom: a precondition `Φ s ∧ S r` gives the body's state over `[S]`. -/
theorem Body.ofPre1 {R S : MProp Blk Loc Cell Info} {Φ : σ → Prop} {s : σ}
    (h : Wf (L.get s) ∧ FVM.Memory.own (R ∗ fun r => Φ s ∧ S r) (L.get s)) :
    Body L R [S] Φ s :=
  Body.ofPre (As := [S]) (by rw [sepList_one]; exact h)

/-- The exit with one atom: the body's state over `[S]` gives a postcondition `(φ ∧ Φ s) ∧ S r`. -/
theorem Body.toPost1 {R S : MProp Blk Loc Cell Info} {Φ : σ → Prop} {s : σ} {φ : Prop}
    (hb : Body L R [S] Φ s) (hφ : φ) :
    Wf (L.get s) ∧ FVM.Memory.own (R ∗ fun r => (φ ∧ Φ s) ∧ S r) (L.get s) := by
  have := hb.toPost hφ; rwa [sepList_one] at this

/-- Two atoms. -/
theorem sepList_two (A B : MProp Blk Loc Cell Info) : sepList [A, B] = (A ∗ B) := by
  simp only [sepList, sep_emp]

/-- **The entry, any precondition**: an owned precondition `P` that gives the facts and the atoms
gives the body's state. -/
theorem Body.of {R P : MProp Blk Loc Cell Info} {Φ : σ → Prop} {As : List (MProp Blk Loc Cell Info)}
    {s : σ} (h : Wf (L.get s) ∧ FVM.Memory.own (R ∗ P) (L.get s))
    (hP : ∀ r, P r → Φ s ∧ sepList As r) : Body L R As Φ s :=
  Body.ofPre ⟨h.1, own_mono (sep_mono hP) h.2⟩

/-- **The exit, any postcondition**: the body's state gives an owned postcondition `P` that the
facts and the atoms give. -/
theorem Body.to {R P : MProp Blk Loc Cell Info} {Φ : σ → Prop} {As : List (MProp Blk Loc Cell Info)}
    {s : σ} (hb : Body L R As Φ s) (hP : ∀ r, Φ s ∧ sepList As r → P r) :
    Wf (L.get s) ∧ FVM.Memory.own (R ∗ P) (L.get s) :=
  ⟨hb.wf, own_mono (sep_mono hP) (own_sep_pure.2 ⟨hb.facts, hb.own⟩)⟩

/-- **A pure fact the first atom carries**, read off the body's state. -/
theorem Body.head_fact {R A : MProp Blk Loc Cell Info} {As : List (MProp Blk Loc Cell Info)}
    {Φ : σ → Prop} {s : σ} {φ : Prop} (hb : Body L R (A :: As) Φ s) (hA : ∀ r, A r → φ) : φ :=
  own_elim hb.own fun _ hr => sep_elim_right hr fun _ h => sep_elim_left h hA

end FVM.Memory

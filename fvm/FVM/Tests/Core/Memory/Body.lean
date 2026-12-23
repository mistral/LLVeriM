import FVM.Tests.Core.Memory.Wasm
import FVM.Core.Memory.BodyCall
import FVM.Core.Memory.BodyWalk
import FVM.Core.Logic.Measure

/-!
# Tests for `FVM.Core.Memory.Body` and `FVM.Core.Memory.BodyCall`: the body view at Wasm

The body view's definitions and rules (`FVM.Core.Memory.Body`, `FVM.Core.Memory.BodyCall`, and the
rules of `FVM.Core.Memory.BodyWalk`) instantiated at a second memory: the Wasm instance
(`FVM.Tests.Core.Memory.Wasm`, `LawfulMemModel` from `Wasm.lawful`), over any language state with a
lens onto the store. Each theorem below is a rule at that instance, its hypotheses the rule's own;
the ghost forms of `runBM_body` take a well-founded order on the ghost (`Measure.lexNat`'s
for a loop with two phases) or a `Nat` ghost; the last is a body's state at a concrete store (the
empty store, nothing owned).
`FVM.Tests.Core.Memory.BodyWalk` runs the walker at this instance, with the requests' local triples
proved and a body's state over an owned byte at a concrete store.
-/

open Std.WP Lean.Order FVM FVM.SemM FVM.Memory MemModel MProp
open FVM.Tests.Core.Memory.Wasm

namespace FVM.Tests.Core.Memory.Body

/-- The Wasm instance's assertions on owned memory. -/
abbrev WProp := MProp Nat (Nat × Nat) UInt8 Nat

/-- The Wasm instance's error assertions on owned memory. -/
abbrev WEAssn (ε σ E : Type) := SEAssn Nat (Nat × Nat) UInt8 Nat ε σ E

variable {σ ε E α : Type} (L : Lens σ Store)

/-- `ofBody`: a contract from its body at every frame. -/
theorem ofBody_wasm {x : SemM ε σ E α} {Φ : σ → Prop} {As : List WProp} {Ψ : α → σ → Prop}
    {Bs : α → List WProp} {QE : WEAssn ε σ E} {D : DivPost E}
    (h : ∀ R : WProp, Triple x (fun _ s _ => Body L R As Φ s)
      (fun v _ s _ => Body L R (Bs v) (Ψ v) s)
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D)) :
    LTriple L x (fun _ s _ r => Φ s ∧ sepList As r) (fun v _ s _ r => Ψ v s ∧ sepList (Bs v) r)
      QE D :=
  LTriple.ofBody h

/-- `bodySpecAt`: a frame-quantified local spec at a position of the atom list. -/
theorem bodySpecAt_wasm {x : SemM ε σ E α} {A A' : WProp} {Φ Ψ C : σ → Prop} {e : α}
    {D : DivPost E}
    (h : ∀ F : WProp, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ (A ∗ F) r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ (A' ∗ F) r) (fun _ _ _ _ => False) D)
    (R : WProp) (l₁ l₂ : List WProp) (Q : α → Assn σ E) (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ A :: l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R (l₁ ++ A' :: l₂) Ψ s' → Q e o s' hi')) Q (EU, D) :=
  LTriple.bodySpecAt h R l₁ l₂ Q EU

/-- `bodySpec`: a frame-quantified local spec on the first atom, the answer free. -/
theorem bodySpec_wasm {x : SemM ε σ E α} {A : WProp} {A' : α → WProp} {Φ : σ → Prop}
    {Ψ : α → σ → Prop} {D : DivPost E}
    (h : ∀ F : WProp, LTriple L x (fun _ s _ r => Φ s ∧ (A ∗ F) r)
      (fun v _ s _ r => Ψ v s ∧ (A' v ∗ F) r) (fun _ _ _ _ => False) D)
    (R : WProp) (Rest : List WProp) (Q : α → Assn σ E) (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R (A :: Rest) Φ s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (A' v :: Rest) (Ψ v) s' → Q v o s' hi')) Q (EU, D) :=
  LTriple.bodySpec h R Rest Q EU

/-- `bodySpec0`: a step that touches no atom. -/
theorem bodySpec0_wasm {x : SemM ε σ E α} {Φ Ψ C : σ → Prop} {e : α} {D : DivPost E}
    (h : ∀ F : WProp, LTriple L x (fun _ s _ r => (Φ s ∧ C s) ∧ F r)
      (fun v _ s _ r => (v = e ∧ Ψ s) ∧ F r) (fun _ _ _ _ => False) D)
    (R : WProp) (As : List WProp) (Q : α → Assn σ E) (EU : ε → σ → List E → Prop) :
    Triple x ((fun _ s _ => Body L R As Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ s' hi', Body L R As Ψ s' → Q e o s' hi')) Q (EU, D) :=
  LTriple.bodySpec0 h R As Q EU

/-- `runBM_body`: a control-flow graph from its blocks against a cut map at each frame. -/
theorem runBM_body_wasm {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Nat (Nat × Nat) UInt8 Nat σ E} {Q : T' → SAssn Nat (Nat × Nat) UInt8 Nat σ E}
    {QE : WEAssn ε σ E} {D : DivPost E}
    (I : WProp → Label × Args → Assn σ E) (m : Label × Args → Nat) (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → I R j o s hi)
    (hbody : ∀ R j, Triple (body j) (I R j)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' => ⌜m j' < m j⌝ ⊓ I R j',
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  LTriple.runBM_body I m j hentry hbody

/-- `runBM_body_ghost_wf`: a control-flow graph against a ghost-indexed cut map at each frame,
the ghost lowered in a well-founded order. -/
theorem runBM_body_ghost_wf_wasm {Label Args T' W : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Nat (Nat × Nat) UInt8 Nat σ E} {Q : T' → SAssn Nat (Nat × Nat) UInt8 Nat σ E}
    {QE : WEAssn ε σ E} {D : DivPost E} {rel : W → W → Prop} (hwf : WellFounded rel)
    (I : WProp → Label × Args → W → Assn σ E) (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → ∃ n, I R j n o s hi)
    (hbody : ∀ R j n, Triple (body j) (I R j n)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' o s hi => ∃ n', rel n' n ∧ I R j' n' o s hi,
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  LTriple.runBM_body_ghost_wf hwf I j hentry hbody

/-- The same for a loop with two phases: the ghost a pair `(phase, count)` under
`Measure.lexNat`'s order, whose well-foundedness the rule takes as it is. -/
example {Label Args T' : Type} {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Nat (Nat × Nat) UInt8 Nat σ E} {Q : T' → SAssn Nat (Nat × Nat) UInt8 Nat σ E}
    {QE : WEAssn ε σ E} {D : DivPost E}
    (I : WProp → Label × Args → Nat × Nat → Assn σ E) (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → ∃ n, I R j n o s hi)
    (hbody : ∀ R j n, Triple (body j) (I R j n)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' o s hi => ∃ n', Measure.lexNat.rel n' n ∧ I R j' n' o s hi,
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  LTriple.runBM_body_ghost_wf Measure.lexNat_wf I j hentry hbody

/-- `runBM_body_ghost`: the same with a `Nat` ghost, such as a counter held in memory that each
jump lowers. -/
theorem runBM_body_ghost_wasm {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'}
    {P : SAssn Nat (Nat × Nat) UInt8 Nat σ E} {Q : T' → SAssn Nat (Nat × Nat) UInt8 Nat σ E}
    {QE : WEAssn ε σ E} {D : DivPost E}
    (I : WProp → Label × Args → Nat → Assn σ E) (j : Label × Args)
    (hentry : ∀ R o s hi, Wf (L.get s) ∧ own (R ∗ P o s hi) (L.get s) → ∃ n, I R j n o s hi)
    (hbody : ∀ R j n, Triple (body j) (I R j n)
      (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
      (fun j' o s hi => ∃ n', n' < n ∧ I R j' n' o s hi,
        (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D))) :
    LTriple L (FVM.runBM body j) P Q QE D :=
  LTriple.runBM_body_ghost I j hentry hbody

/-- `runBM_one_body`: a one-block function from its block at every frame. -/
theorem runBM_one_body_wasm {Label Args T' : Type}
    {body : Label × Args → BM Label Args (SemM ε σ E) T'} {j₀ : Label × Args} {Φ : σ → Prop}
    {As : List WProp} {Q : T' → SAssn Nat (Nat × Nat) UInt8 Nat σ E} {QE : WEAssn ε σ E}
    {D : DivPost E}
    (h : ∀ R : WProp, Triple (body j₀).run (fun _ s _ => Body L R As Φ s)
      (pushExcept (fun v o s hi => Wf (L.get s) ∧ own (R ∗ Q v o s hi) (L.get s))
        (fun _ _ _ _ => False))
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D)) :
    LTriple L (FVM.runBM body j₀) (fun _ s _ r => Φ s ∧ sepList As r) Q QE D :=
  LTriple.runBM_one_body h

/-- `bodySpecCall`: a callee's contract, stated from its entry state, at a position of the
caller's atom list. -/
theorem bodySpecCall_wasm {x : SemM ε σ E α} {A : WProp} {A' : α → WProp} {Φ C : σ → Prop}
    {Ψ : α → σ → Prop} {QEc : WEAssn ε σ E} {D : DivPost E}
    (h : ∀ s₀, Φ s₀ → C s₀ → LTriple L x (fun _ s _ r => s = s₀ ∧ A r)
      (fun v _ s _ r => Ψ v s ∧ A' v r) QEc D)
    (R : WProp) (l₁ l₂ : List WProp) (Q : α → Assn σ E) (QE : WEAssn ε σ E)
    (hE : ∀ e s hi r, QEc e s hi r → QE e s hi r) :
    Triple x ((fun _ s _ => Body L R (l₁ ++ A :: l₂) Φ s) ⊓ (fun _ s _ => C s) ⊓
      (fun o _ _ => ∀ v s' hi', Body L R (l₁ ++ A' v :: l₂) (Ψ v) s' → Q v o s' hi')) Q
      (fun e s hi => Wf (L.get s) ∧ own (R ∗ QE e s hi) (L.get s), D) :=
  LTriple.bodySpecCall h R l₁ l₂ Q QE hE

/-- `LocalG.body_ok`: one operation's frame lemma over the whole store, from its `LocalG`. -/
theorem localG_body_ok_wasm {β : Type} {o : WOp β} {G : List MemType → Prop} {pre : WProp}
    {post : β → WProp} {G' : β → List MemType → List MemType → Prop} {fails : WErr → Prop}
    (hloc : LocalG Store o G pre post G' fails) {R : WProp} {m m' : Store} {v : β}
    (hwf : Wf m) (hG : G (glob m)) (hown : own (R ∗ pre) m)
    (hr : MemModel.run o m = .ok (v, m')) :
    Wf m' ∧ own (R ∗ post v) m' ∧ G' v (glob m) (glob m') :=
  LocalG.body_ok hloc hwf hG hown hr

/-- `LocalG.body_err`: an operation from an owned precondition fails only as its `LocalG` allows. -/
theorem localG_body_err_wasm {β : Type} {o : WOp β} {G : List MemType → Prop} {pre : WProp}
    {post : β → WProp} {G' : β → List MemType → List MemType → Prop} {fails : WErr → Prop}
    (hloc : LocalG Store o G pre post G' fails) {R : WProp} {m : Store} {e : WErr}
    (hwf : Wf m) (hG : G (glob m)) (hown : own (R ∗ pre) m)
    (hr : MemModel.run o m = .error e) : fails e :=
  LocalG.body_err hloc hwf hG hown hr

/-- The walk's step into a lifted step of the semantic monad, over a block monad at this state. -/
theorem bwE_lift_wasm {J : Type} {x : SemM ε σ E α} {Q : α → Assn σ E} {EJ : J → Assn σ E}
    {EP : EPost ε σ E} {o : Orc} {s : σ} {hi : List E} (hw : wp x Q EP o s hi) :
    wp (liftM x : ExceptT J (SemM ε σ E) α) Q (EJ, EP) o s hi :=
  bw_block_lift hw

/-- **A body's state at a concrete store**: the empty store, its invariant, nothing owned under
the empty frame. -/
theorem body_empty : Body (Lens.self Store) emp ([] : List WProp) (fun _ => True)
    Store.empty :=
  ⟨lawful.wf_init, ⟨Res.emp, view Store.empty,
    Res.Join.comm (Res.Join.emp_left_iff.2 rfl), Res.emp, Res.emp,
    Res.Join.emp_left_iff.2 rfl, rfl, rfl⟩, trivial⟩

end FVM.Tests.Core.Memory.Body

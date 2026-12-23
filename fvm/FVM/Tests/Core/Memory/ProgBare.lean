import FVM.Tests.Core.Memory.Bridge
import FVM.Core.Memory.ProgBare
import FVM.Core.Memory.ProgUnknown

/-!
# Tests for `FVM.Core.Memory.ProgBare`

The program logic on the bare state, on the toy memory, with the requests' `LocalG`s of
`FVM.Tests.Core.Memory.Bridge`:

* a program of two requests: a store then a load, each beside the other's cell
  (`store_then_load`), proved from the two `LocalG`s with the frame and sequencing rules of
  `LTripleBare`, without unfolding `run`; the load returns the value of the cell beside the store
  (`store_then_load_answer`, through `toTriple` and `wp_mono`), and the answer is a pure fact of
  the post (`LTripleBare.conseq`);
* errors by kind: an allocation under `kindEPost` (`alloc_ltripleBare`: exhaustion accepted, `ub`
  excluded), and `no_ubBare` read off it;
* unknown code on the bare state: the store-then-load program keeps the invariant and the capacity
  (`ViaRun.keeps` at the identity lens);
* ownership is stated over the view's parts (`InView`) and unfolds to the composition with the
  view, by definition (`own_iff_join`).
-/

open Std.WP

namespace FVM.Tests.Core.Memory.ProgBare

open FVM FVM.SemM FVM.Memory FVM.Tests.Core.Memory.Toy FVM.Tests.Core.Memory.Bridge
  MemModel MProp

/-- **A program of two requests**: a store to `l₁`, then a load of `l₂`, with `l₂` beside the
store and `l₁` beside the load. Proved from `store_localG` and `load_localG` by the request, frame
and sequencing rules only. -/
theorem store_then_load (l₁ l₂ : Nat × Nat) (x : Nat) (Ep : EPost TErr TM Unit) :
    LTripleBare (memOpBare (.store l₁ 5) >>= fun _ => memOpBare (.load l₂) : SemM TErr TM Unit Nat)
      (fun _ => True) (cellPt l₁ Perm.full x ∗ cellPt l₂ Perm.half 7) (fun _ _ => True)
      (fun v => cellPt l₁ Perm.full 5 ∗ fun b => v = 7 ∧ cellPt l₂ Perm.half 7 b) Ep := by
  have hS := (LTripleBare.memOp (Φ := fun _ => True) (Ψ := fun _ _ => True) (E := Unit) (Ep := Ep)
    (store_localG l₁ x 5) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ h => h.elim)).frame (cellPt l₂ Perm.half 7)
  have hL := (LTripleBare.memOp (Φ := fun _ => True) (Ψ := fun _ _ => True) (E := Unit) (Ep := Ep)
    (load_localG l₂ Perm.half 7) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ h => h.elim)).frame (cellPt l₁ Perm.full 5)
  rw [sep_comm (cellPt l₂ Perm.half 7) (cellPt l₁ Perm.full x),
    sep_comm (cellPt l₂ Perm.half 7) (cellPt l₁ Perm.full 5)] at hS
  exact LTripleBare.bind hS (fun _ => hL)

/-- The program's answer is the value of the cell beside the store. -/
theorem store_then_load_answer (l₁ l₂ : Nat × Nat) (x : Nat)
    (EU : TErr → TM → List Unit → Prop) (D : DivPost Unit) :
    Triple (memOpBare (.store l₁ 5) >>= fun _ => memOpBare (.load l₂) : SemM TErr TM Unit Nat)
      (fun _ m _ => MemModel.Wf m ∧ True ∧ own (cellPt l₁ Perm.full x ∗ cellPt l₂ Perm.half 7) m)
      (fun v _ _ _ => v = 7) (EU, D) := by
  have ht := (store_then_load l₁ l₂ x (EU, D)).toTriple
  exact ⟨fun o s h hpre => wp_mono (fun _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ => hv)
    (fun _ _ _ h => h) (ht.le_wp o s h hpre)⟩

/-- **Consequence** (`LTripleBare.conseq`): the load's answer pulled out of the separating
conjunction as a pure fact, under a stronger global precondition (the capacity is 1) and a weaker
outcome postcondition. -/
example (l₁ l₂ : Nat × Nat) (x : Nat) (EU : TErr → TM → List Unit → Prop) (D : DivPost Unit) :
    LTripleBare (memOpBare (.store l₁ 5) >>= fun _ => memOpBare (.load l₂) : SemM TErr TM Unit Nat)
      (fun g => g.2 = 1) (cellPt l₁ Perm.full x ∗ cellPt l₂ Perm.half 7) (fun _ _ => True)
      (fun v r => v = 7 ∧ (cellPt l₁ Perm.full 5 ∗ cellPt l₂ Perm.half 7) r)
      (fun _ _ _ => True, D) := by
  refine (store_then_load l₁ l₂ x (EU, D)).conseq (fun _ _ => trivial) (fun _ h => h)
    (fun _ _ h => h) ?_ (fun _ _ _ _ => trivial)
  rintro v r ⟨r₁, r₂, hj, h₁, hv, h₂⟩
  exact ⟨hv, r₁, r₂, hj, h₁, h₂⟩

/-- **Error kinds in a triple**: an allocation under `kindEPost`; exhaustion is accepted, `ub` is
excluded, and no trap can occur. -/
theorem alloc_ltripleBare (n : Nat) (tp : TErr → TM → List Unit → Prop) (D : DivPost Unit) :
    LTripleBare (memOpBare (.alloc n) : SemM TErr TM Unit Nat) (fun _ => True) MProp.emp
      (fun _ _ => True) (fun v => blockPt v n) (kindEPost tp D) :=
  LTripleBare.memOp (alloc_localG n) (fun _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun e s h hk => (kindEPost_kinds tp D e s h).2.1 hk)

/-- `no_ubBare`: an allocation that fails from a state satisfying `alloc_ltripleBare`'s precondition
does not fail with `ub`. -/
example (n : Nat) (tp : TErr → TM → List Unit → Prop) (D : DivPost Unit) {o : Orc} {s s' : TM}
    {h l : List Unit} {e : TErr} (hpre : Wf s ∧ True ∧ own MProp.emp s)
    (hrun : (memOpBare (.alloc n) : SemM TErr TM Unit Nat).run o s = .ret l (.error e, s')) :
    TErr.kind e ≠ .ub :=
  ErrKind.ne_ub_of_allowed (no_ubBare (alloc_ltripleBare n tp D).toTriple (h := h) hpre hrun)

/-- `ViaRun.keeps` at the identity lens: the store-then-load program is unknown code on the bare
state; it keeps the invariant and the capacity (a `GRel`-stable fact), on return and on error. -/
example (l₁ l₂ : Nat × Nat) (c : Nat) (D : DivPost Unit)
    (hD : ∀ hi, Lean.Order.admissible (fun t => D (Str.prepend hi t))) :
    Triple (memOpBare (.store l₁ 5) >>= fun _ => memOpBare (.load l₂) : SemM TErr TM Unit Nat)
      (fun _ m _ => Wf m ∧ (glob m).2 = c) (fun _ _ m _ => Wf m ∧ (glob m).2 = c)
      (fun _ m _ => Wf m ∧ (glob m).2 = c, D) :=
  ViaRun.keeps (L := Lens.self TM) (ι := id) (.bind _ _ (.op _) fun _ => .op _) (fun g => g.2 = c)
    (fun _ _ h hr => hr.2.trans h) D hD

/-- **Ownership unfolds to the composition with the view**, by definition. -/
theorem own_iff_join (P : MProp Nat (Nat × Nat) Nat Nat) (m : TM) :
    own P m ↔ ∃ b c, Res.Join c b (view m) ∧ P b :=
  Iff.rfl

end FVM.Tests.Core.Memory.ProgBare

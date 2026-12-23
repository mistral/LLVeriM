import FVM.Tests.Core.Memory.BodyWalk

/-!
# Tests for `FVM.Core.Memory.BodyWalk`: the body walk from a cut entry, at Wasm

The two blocks of `FVM.Tests.Core.Memory.BodyWalk`'s program, stated from their entry in the cut
map (`cut x k R (l, w)`, the block's argument `w` free) instead of from the body's state. The core's
walker opens the entry itself before walking (`BodyWalk.openEntry`, from `BodyWalk.start`): block
1's equation of its argument is substituted, so the walk meets the loaded byte. The local triple is
then assembled by a `match` on the label alone (`body_contractE`), and applies at the same concrete
store as `body_contract`. A cut map's entry with an existential and a pure conjunct is opened the
same way (`blk1X`: the witness named after its binder, the conjunct a hypothesis).
-/

open Lean.Order Std.WP FVM FVM.SemM FVM.Memory MemModel MProp
open FVM.Tests.Core.Memory.Wasm FVM.Tests.Core.Memory.BodyWalk

namespace FVM.Tests.Core.Memory.BodyEntry

/-- Block `j` in the body view beside `R`, from its entry in the cut map. -/
abbrev BE (x : UInt8) (k : Nat) (R : WProp) (j : Nat × Byte) : Prop :=
  ⦃cut x k R j⦄ body j
  ⦃fun y _ s _ => Wf (L.get s) ∧ own (R ∗ fun r =>
      (y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
        cellPt (0, 0) Perm.full (encodeBV y 0) r) (L.get s);
    (fun j' => ⌜μ j' < μ j⌝ ⊓ cut x k R j',
      (fun _ s _ => Wf (L.get s) ∧ own (R ∗ fun _ => False) (L.get s), DivPost.total))⦄

/-- Block 0 from its entry: the entry is the body's state itself. -/
theorem blk0E (x : UInt8) (k : Nat) (R : WProp) (w : Byte) : BE x k R (0, w) := by
  wasm_bwalk [LTriple.bodySpecAtLit (ld_spec x k DivPost.total) R
    [cellPt (0, 0) Perm.full x] [cellPt (0, 0) Perm.full x] [] [] rfl rfl]
  case vc1 => simp [μ]
  case vc2 => rename_i hb; exact ⟨rfl, hb⟩

/-- Block 1 from its entry: the argument's equation substituted by the walk, then as `blk1`. -/
theorem blk1E (x : UInt8) (k : Nat) (R : WProp) (w : Byte) : BE x k R (1, w) := by
  wasm_bwalk [LTriple.bodySpecAtLit (st_spec (decodeBV (Width.bytes .b1) (fun _ => x)) x k
    DivPost.total) R [cellPt (0, 0) Perm.full x] [cellPt (0, 0) Perm.full (encodeBV
    (decodeBV (Width.bytes .b1) (fun _ => x)) 0)] [] [] rfl rfl]
  rename_i hb
  exact hb.to fun r ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, by rwa [sepList_one] at hr⟩

/-- **The program's local triple, assembled by a `match` on the label alone**: `body_contract`'s
statement. -/
theorem body_contractE (x : UInt8) (k : Nat) (w : Byte) :
    LTriple L (runBM body (0, w)) (fun _ s _ r => s.2 = k ∧ sepList [cellPt (0, 0) Perm.full x] r)
      (fun y _ s _ r => (y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
        cellPt (0, 0) Perm.full (encodeBV y 0) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cut x k) μ _ (fun R _ _ _ h => Body.ofPre h) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0E x k R ρ
  | 1 => exact blk1E x k R ρ
  | _ + 2 => exact ⟨fun _ _ _ h => h.elim⟩

/-- `body_contractE` applies at the concrete store of `body_contract_applies`. -/
theorem body_contractE_applies (w : Byte) : Applies (body_contractE 0 5 w) (store₁, 5) :=
  fun _ _ => ⟨wf_store₁, own_mono (fun r hr => ⟨rfl, by rw [sepList_one]; exact hr⟩)
    (own_cell store₁ (0, 0) 0 (by decide))⟩

/-- A cut map's functional part with an existential and a pure conjunct at block 1. -/
def envX (x : UInt8) : Nat × Byte → Prop → Prop
  | (0, _), K => K
  | (1, y), K => ∃ z, z = x ∧ y = decodeBV (Width.bytes .b1) (fun _ => z) ∧ K
  | _, _ => False

/-- Block 1 from an entry with a witness: the walk opens `∃ z`, substitutes `z = x` (an
equation of the entry's own existential) and the argument's equation, then walks as `blk1E`. -/
theorem blk1X (x : UInt8) (k : Nat) (R : WProp) (w : Byte) :
    ⦃cutBody L (envX x) (fun s => s.2 = k) [cellPt (0, 0) Perm.full x] R (1, w)⦄ body (1, w)
    ⦃fun y _ s _ => Wf (L.get s) ∧ own (R ∗ fun r =>
        (y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
          cellPt (0, 0) Perm.full (encodeBV y 0) r) (L.get s);
      (fun j' => ⌜μ j' < μ (1, w)⌝ ⊓ cutBody L (envX x) (fun s => s.2 = k)
        [cellPt (0, 0) Perm.full x] R j',
        (fun _ s _ => Wf (L.get s) ∧ own (R ∗ fun _ => False) (L.get s), DivPost.total))⦄ := by
  wasm_bwalk [LTriple.bodySpecAtLit (st_spec (decodeBV (Width.bytes .b1) (fun _ => x)) x k
    DivPost.total) R [cellPt (0, 0) Perm.full x] [cellPt (0, 0) Perm.full (encodeBV
    (decodeBV (Width.bytes .b1) (fun _ => x)) 0)] [] [] rfl rfl]
  rename_i hb
  exact hb.to fun r ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, by rwa [sepList_one] at hr⟩


end FVM.Tests.Core.Memory.BodyEntry

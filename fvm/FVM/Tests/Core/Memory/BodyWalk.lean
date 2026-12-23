import FVM.Tests.Core.Memory.Wasm
import FVM.Core.Memory.BodyWalk
import FVM.Core.Memory.Concrete

/-!
# Tests for `FVM.Core.Memory.BodyWalk`: the body walk at the Wasm linear memory

The core's body walk (`BodyWalk.Config.make`, `BodyWalk.start`) run with no language's own tactic,
on a program over a second memory: the Wasm instance (`FVM.Tests.Core.Memory.Wasm`). The test proves
the requests' local triples, walks a two-block program of the block monad and assembles its local
triple:

* the one-byte store and load of a Wasm memory, local (`store1_localG`, `load1_localG`, through
  `LocalG.of_spec`), and in the body view's shape (`st_spec`, `ld_spec`: `LTriple.memOp`, with an
  assertion beside it);
* a program of the block monad over `SemM` (`body`): block 0 loads the owned byte and jumps to
  block 1 with it; block 1 runs a step that does nothing, `chk 7`, stores the byte back and returns
  it. Each block is walked by the core's walker through a test tactic (`wasm_bwalk`: no literal
  set, `body` the unfold set): the load and the store by position in the atom list
  (`LTriple.bodySpecAtLit`), the jump into a `cutBody` cut map, the measure and the cut map's entry
  left as VCs;
* the specification order: `chk 7` has a general specification whose closed guard is false
  (`chk_small`) ahead of a specific one (`chk_seven`) in the discrimination tree; the walk skips the
  general one, and with no other candidate (`chk2`) it stops with "no spec", saying why;
* the local triple from the blocks (`body_contract`, `LTriple.runBM_body`), which applies at a
  concrete store owning the byte (`body_contract_applies`); a body's state over that byte at that
  store (`body_store₁`), and the store's frame lemma on a concrete run (`store_body_ok`).
-/

open Lean.Order Std.WP FVM FVM.SemM FVM.Memory MemModel MProp
open FVM.Tests.Core.Memory.Wasm

namespace FVM.Tests.Core.Memory.BodyWalk

abbrev WProp := MProp Nat (Nat × Nat) UInt8 Nat

/-! ## One byte of a Wasm memory, owned: its store and its load -/

theorem cell_of {m : Store} {a ea : Nat} {x : UInt8} (h : Store.cell m (a, ea) = some x) :
    ∃ p, m.pages a = some p ∧ ea < p * pageSize ∧ m.data a ea = x := by
  unfold Store.cell at h
  split at h
  · next p hp =>
    split at h
    · next hlt => exact ⟨p, hp, hlt, Option.some.inj h⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

theorem cell_write_none {m : Store} {a i n : Nat} {f : Nat → UInt8} {l : Nat × Nat}
    (h : Store.cell m l = none) : Store.cell (m.write a i n f) l = none := by
  unfold Store.cell at h ⊢
  simp only [Store.write]
  split at h <;> simp_all

theorem inb_one {m : Store} {a ea p : Nat} (hp : m.pages a = some p) (hlt : ea < p * pageSize) :
    m.inb a ea (Width.bytes .b1) = true := by
  unfold Store.inb; rw [hp]; simp only [Width.bytes, Bool.and_eq_true]
  exact ⟨by decide, decide_eq_true hlt⟩

theorem range_one {a ea : Nat} : ∀ l : Nat × Nat, range a ea (Width.bytes .b1) l → l = (a, ea) := by
  rintro ⟨l1, l2⟩ ⟨h1, h2, h3⟩
  simp only [Width.bytes] at h3
  simp only at h1 h2 h3 ⊢; subst h1; congr; omega

/-- A byte of the Wasm memory, as an access sees it. -/
abbrev Byte := BitVec (8 * Width.bytes .b1)

/-- **The store of one byte**, local: from the owned cell, to the cell holding the stored byte; no
error. -/
theorem store1_localG (a ea : Nat) (v : Byte) (x : UInt8) :
    LocalG Store (WOp.store a ea .b1 v) (fun _ => True) (cellPt (a, ea) Perm.full x)
      (fun _ => cellPt (a, ea) Perm.full (encodeBV v 0)) (fun _ _ _ => True)
      (fun _ => False) := by
  refine LocalG.of_spec fun m b c _ _ hj hb => ?_
  obtain ⟨p, hp, hlt, -⟩ := cell_of (Res.cell_of_join hj hb.1)
  refine ⟨?_, ?_⟩
  · show Covers b (WOp.fp (.store a ea .b1 v) m)
    rw [fp_store_inb (inb_one hp hlt)]
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun _ h => h.elim, fun _ h => h.elim⟩
    · rw [range_one l hl, hb.1]; rfl
    · rw [range_one l hl, hb.1]; exact ⟨x, rfl⟩
  · have hrun : MemModel.run (WOp.store a ea .b1 v) m = .ok ((), m.write a ea 1 (encodeBV v)) := by
      show WOp.run (.store a ea .b1 v) m = _
      simp only [WOp.run, hp, Width.bytes, show ea + 1 ≤ p * pageSize from hlt, ↓reduceIte]
    rw [hrun]
    refine ⟨trivial, ?_, fun k hk => ?_, fun k => ?_⟩
    · rw [Res.after_cell_some hb.1]
      show (Store.cell (m.write a ea 1 (encodeBV v)) (a, ea)).map _ = _
      simp [Store.cell, Store.write, hp, hlt]
    · show Frag.after b.cells (Store.cell m) (Store.cell (m.write a ea 1 (encodeBV v))) k = none
      unfold Frag.after; rw [hb.2.1 k hk]
      cases hc : Store.cell m k with
      | none => simp [cell_write_none hc]
      | some _ => rfl
    · show Frag.after b.recs m.pages (m.write a ea 1 (encodeBV v)).pages k = none
      unfold Frag.after; rw [hb.2.2 k]
      cases hc : m.pages k with
      | none => simp [Store.write, hc]
      | some _ => rfl

/-- **The load of one byte**, local: from the owned cell, its byte; the cell kept; no error. -/
theorem load1_localG (a ea : Nat) (x : UInt8) :
    LocalG Store (WOp.load a ea .b1) (fun _ => True) (cellPt (a, ea) Perm.full x)
      (fun v r => v = decodeBV (Width.bytes .b1) (fun _ => x) ∧ cellPt (a, ea) Perm.full x r)
      (fun _ _ _ => True) (fun _ => False) := by
  refine LocalG.of_spec fun m b c _ _ hj hb => ?_
  obtain ⟨p, hp, hlt, hx⟩ := cell_of (Res.cell_of_join hj hb.1)
  refine ⟨?_, ?_⟩
  · show Covers b (WOp.fp (.load a ea .b1) m)
    rw [fp_load_inb (inb_one hp hlt)]
    refine ⟨fun l hl => ?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
    rw [range_one l hl, hb.1]; rfl
  · have hrun : MemModel.run (WOp.load a ea .b1) m =
        .ok (decodeBV (Width.bytes .b1) (fun j => m.data a (ea + j)), m) := by
      show WOp.run (.load a ea .b1) m = _
      simp only [WOp.run, hp, Width.bytes, show ea + 1 ≤ p * pageSize from hlt, ↓reduceIte]
    rw [hrun]
    refine ⟨trivial, ?_, ?_⟩
    · show decodeBV 1 (fun j => m.data a (ea + j)) = decodeBV 1 (fun _ => x)
      unfold decodeBV
      rw [leDecode_congr (f := fun j => m.data a (ea + j)) (g := fun _ => x) (n := 1) fun j hj => by
        obtain rfl : j = 0 := by omega
        simpa using hx]
    · rw [Res.after_self hj]; exact hb

/-! ## A two-block program over the block monad, walked by the Core's body walk -/

/-- The language state: the store, and a number the program does not touch. -/
abbrev St := Store × Nat

/-- The lens onto the store. -/
def L : Lens St Store :=
  ⟨Prod.fst, fun m s => (m, s.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

abbrev M := SemM WErr St Unit

/-- Store the byte `v` at offset 0 of memory 0. -/
def st (v : Byte) : M Unit := memOp L id (WOp.store 0 0 .b1 v)

/-- Load the byte at offset 0 of memory 0. -/
def ld : M Byte := memOp L id (WOp.load 0 0 .b1)

/-- A step that does nothing, specified twice below (a general specification with a guard, a
specific one). -/
def chk (_ : Nat) : M Unit := pure ()

/-- Block 0 loads the byte and jumps to block 1 with it; block 1 runs `chk 7`, stores the byte back
and returns it. -/
def body : Nat × Byte → BM Nat Byte M Byte
  | (0, _) => do let y ← liftM ld; jump 1 y
  | (_, y) => do liftM (chk 7); liftM (st y); pure y

/-- `chk n` for `n ≤ 5`: a general specification whose guard is false at `7`. -/
theorem chk_small (n : Nat) (_h : n.ble 5 = true) (Q : Unit → SemM.Assn St Unit)
    (EP : SemM.EPost WErr St Unit) : Triple (chk n) (Q ()) Q EP :=
  ⟨fun _ _ _ hq => bw_pure hq⟩

/-- `chk 7`. -/
theorem chk_seven (Q : Unit → SemM.Assn St Unit) (EP : SemM.EPost WErr St Unit) :
    Triple (chk 7) (Q ()) Q EP :=
  ⟨fun _ _ _ hq => bw_pure hq⟩

attribute [bwalk_spec] chk_small chk_seven

theorem sep_pure_left {φ : Prop} {A F : WProp} {r : Res Nat (Nat × Nat) UInt8 Nat} :
    (F ∗ fun r => φ ∧ A r) r ↔ φ ∧ (A ∗ F) r := by
  rw [sep_comm]
  exact ⟨fun ⟨a, b, hj, ⟨hφ, ha⟩, hb⟩ => ⟨hφ, a, b, hj, ha, hb⟩,
    fun ⟨hφ, a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨hφ, ha⟩, hb⟩⟩

/-- **The load, in the body view's shape** (`LTriple.memOp` of `load1_localG`, framed). -/
theorem ld_spec (x : UInt8) (k : Nat) (D : DivPost Unit) (F : WProp) :
    LTriple L ld (fun _ s _ r => (s.2 = k ∧ True) ∧ (cellPt (0, 0) Perm.full x ∗ F) r)
      (fun v _ s _ r => (v = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
        (cellPt (0, 0) Perm.full x ∗ F) r) (fun _ _ _ _ => False) D :=
  ((LTriple.memOp (L := L) (ι := id) (QE := fun _ _ _ _ => False) (D := D) (load1_localG 0 0 x)
    (fun _ s _ => s.2 = k) (fun _ _ s _ => s.2 = k) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ h _ => h) (fun _ he => he.elim)).frame F).conseq
    (fun _ _ _ _ ⟨⟨hk, _⟩, hr⟩ => sep_pure_left.2 ⟨hk, hr⟩)
    (fun _ _ _ _ _ h => by
      obtain ⟨hk, a, b, hj, ⟨hv, ha⟩, hb⟩ := sep_pure_left.1 h
      exact ⟨⟨hv, hk⟩, a, b, hj, ha, hb⟩)
    (fun _ _ _ _ h => by obtain ⟨_, _, _, _, h⟩ := h; exact h)

/-- **The store, in the body view's shape** (`LTriple.memOp` of `store1_localG`, framed). -/
theorem st_spec (v : Byte) (x : UInt8) (k : Nat) (D : DivPost Unit) (F : WProp) :
    LTriple L (st v) (fun _ s _ r => (s.2 = k ∧ True) ∧ (cellPt (0, 0) Perm.full x ∗ F) r)
      (fun u _ s _ r => (u = () ∧ s.2 = k) ∧ (cellPt (0, 0) Perm.full (encodeBV v 0) ∗ F) r)
      (fun _ _ _ _ => False) D :=
  ((LTriple.memOp (L := L) (ι := id) (QE := fun _ _ _ _ => False) (D := D)
    (store1_localG 0 0 v x) (fun _ s _ => s.2 = k) (fun _ _ s _ => s.2 = k)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ h _ => h) (fun _ he => he.elim)).frame F).conseq
    (fun _ _ _ _ ⟨⟨hk, _⟩, hr⟩ => sep_pure_left.2 ⟨hk, hr⟩)
    (fun _ _ _ _ _ h => by
      obtain ⟨hk, hr⟩ := sep_pure_left.1 h
      exact ⟨⟨rfl, hk⟩, hr⟩)
    (fun _ _ _ _ h => by obtain ⟨_, _, _, _, h⟩ := h; exact h)

open Lean Elab Tactic Meta in
/-- The Core's body walk at this memory, with no instance glue: no literal set, `body` the unfold
set, the given local specifications. -/
elab "wasm_bwalk" " [" specs:term,* "]" : tactic => do
  let specs ← BodyWalk.elabSpecs (specs.getElems.map (·.raw))
  withMainContext do
    let cfg ← BodyWalk.Config.make specs #[] #[] #[``body] #[]
    replaceMainGoal (← BodyWalk.start cfg (← getMainGoal))

/-- The measure: block 0 before block 1. -/
def μ : Nat × Byte → Nat
  | (0, _) => 1
  | _ => 0

/-- The cut map's functional part: block 0 from anything, block 1 from the loaded byte. -/
def env (x : UInt8) : Nat × Byte → Prop → Prop
  | (0, _), K => K
  | (1, y), K => y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ K
  | _, _ => False

/-- The cut map: the body's state over the owned byte, the number kept. -/
abbrev cut (x : UInt8) (k : Nat) (R : WProp) : Nat × Byte → SemM.Assn St Unit :=
  cutBody L (env x) (fun s => s.2 = k) [cellPt (0, 0) Perm.full x] R

/-- Block `j` in body mode at the frame `R`. -/
abbrev BB (x : UInt8) (k : Nat) (R : WProp) (j : Nat × Byte) : Prop :=
  ⦃fun _ s _ => Body L R [cellPt (0, 0) Perm.full x] (fun s => s.2 = k) s⦄ body j
  ⦃fun y _ s _ => Wf (L.get s) ∧ own (R ∗ fun r =>
      (y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
        cellPt (0, 0) Perm.full (encodeBV y 0) r) (L.get s);
    (fun j' => ⌜μ j' < μ j⌝ ⊓ cut x k R j',
      (fun _ s _ => Wf (L.get s) ∧ own (R ∗ fun _ => False) (L.get s), DivPost.total))⦄

/-- Block 0: the load through its body form, then the jump into the cut map. -/
theorem blk0 (x : UInt8) (k : Nat) (R : WProp) (w : Byte) : BB x k R (0, w) := by
  wasm_bwalk [LTriple.bodySpecAtLit (ld_spec x k DivPost.total) R
    [cellPt (0, 0) Perm.full x] [cellPt (0, 0) Perm.full x] [] [] rfl rfl]
  case vc1 => simp [μ]
  case vc2 => rename_i hb; exact ⟨rfl, hb⟩

/-- Block 1: `chk 7` through `chk_seven` (the general `chk_small`, tried first, has a false closed
guard and is skipped), the store through its body form, then the return. -/
theorem blk1 (x : UInt8) (k : Nat) (R : WProp) :
    BB x k R (1, decodeBV (Width.bytes .b1) (fun _ => x)) := by
  wasm_bwalk [LTriple.bodySpecAtLit (st_spec (decodeBV (Width.bytes .b1) (fun _ => x)) x k
    DivPost.total) R [cellPt (0, 0) Perm.full x] [cellPt (0, 0) Perm.full (encodeBV
    (decodeBV (Width.bytes .b1) (fun _ => x)) 0)] [] [] rfl rfl]
  rename_i hb
  exact hb.to fun r ⟨hk, hr⟩ => ⟨⟨rfl, hk⟩, by rwa [sepList_one] at hr⟩

/-- **The program's contract**, from its blocks (`runBM_body`). -/
theorem body_contract (x : UInt8) (k : Nat) (w : Byte) :
    LTriple L (runBM body (0, w)) (fun _ s _ r => s.2 = k ∧ sepList [cellPt (0, 0) Perm.full x] r)
      (fun y _ s _ r => (y = decodeBV (Width.bytes .b1) (fun _ => x) ∧ s.2 = k) ∧
        cellPt (0, 0) Perm.full (encodeBV y 0) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cut x k) μ _ (fun R _ _ _ h => Body.ofPre h)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, hb => exact (blk0 x k R ρ).le_wp o s hi hb
  | 1, ⟨hy, hb⟩ => subst hy; exact (blk1 x k R).le_wp o s hi hb
  | _ + 2, h => exact h.elim

/-- Owning exactly the cell `l` of a store, at its value, in full. -/
theorem own_cell (m : Store) (l : Nat × Nat) (x : UInt8) (h : Store.cell m l = some x) :
    own (cellPt l Perm.full x : WProp) m := by
  rw [cellPt_eq_ownPt]
  refine ⟨⟨fun k => if k = l then some (Perm.full, x) else none, fun _ => none⟩,
    ⟨fun k => if k = l then none else (view (μ := Store) m).cells k, (view (μ := Store) m).recs⟩,
    ⟨fun k => ?_, fun k => ?_⟩, fun k hk => ?_, fun k hk => ?_, fun _ => rfl⟩
  · by_cases hs : k = l
    · subst hs; simp only [↓reduceIte]
      show EJoin none _ _
      rw [EJoin.none_left]
      show (Store.cell m k).map (Perm.full, ·) = _
      rw [h]; rfl
    · simp only [hs, ↓reduceIte]; exact EJoin.none_right.2 rfl
  · exact EJoin.none_right.2 rfl
  · simp only [hk, ↓reduceIte]
  · simp only [hk, ↓reduceIte]

/-- A store with one memory of one page, all zero. -/
def store₁ : Store := ⟨[⟨.i32, some 1⟩], fun a => if a = 0 then some 1 else none, fun _ _ => 0⟩

theorem wf_store₁ : WWf store₁ := fun a => by
  by_cases h : a = 0 <;> simp [store₁, h]

/-- **The contract applies at a concrete state**: the store above, its byte `(0, 0)` owned. -/
theorem body_contract_applies (w : Byte) : Applies (body_contract 0 5 w) (store₁, 5) :=
  fun _ _ => ⟨wf_store₁, own_mono (fun r hr => ⟨rfl, by rw [sepList_one]; exact hr⟩)
    (own_cell store₁ (0, 0) 0 (by decide))⟩

/-- A second step that does nothing, with only the general specification. -/
def chk2 (_ : Nat) : M Unit := pure ()

theorem chk2_small (n : Nat) (_h : n.ble 5 = true) (Q : Unit → SemM.Assn St Unit)
    (EP : SemM.EPost WErr St Unit) : Triple (chk2 n) (Q ()) Q EP :=
  ⟨fun _ _ _ hq => bw_pure hq⟩

attribute [bwalk_spec] chk2_small

/--
error: bwalk: no spec for
  chk2 7
(1 candidates; the given specifications' programs: [])
candidates skipped:
  FVM.Tests.Core.Memory.BodyWalk.chk2_small: a side condition is false: Nat.ble 7 5 = true
-/
#guard_msgs in
example (R : WProp) : ⦃fun _ s _ => Body L R [] (fun _ => True) s⦄ (chk2 7)
    ⦃fun _ _ _ _ => True; (fun _ _ _ => True, DivPost.total)⦄ := by
  wasm_bwalk []

/-- **A body's state at a concrete store**: the byte `(0, 0)` of `store₁` owned, the number `5`. -/
theorem body_store₁ : Body L MProp.emp [cellPt (0, 0) Perm.full 0] (fun s => s.2 = 5) (store₁, 5) :=
  Body.ofPre ⟨wf_store₁, own_mono (fun r hr => ⟨Res.emp, r, (Res.Join.emp_left_iff.2 rfl), rfl,
    rfl, by rw [sepList_one]; exact hr⟩) (own_cell store₁ (0, 0) 0 (by decide))⟩

/-- **The store's frame lemma on a concrete run** (`LocalG.body_ok` of `store1_localG`): storing `v`
at the owned byte of `store₁` leaves a well-formed store owning the byte `encodeBV v 0`. -/
theorem store_body_ok (v : Byte) :
    Wf (store₁.write 0 0 1 (encodeBV v)) ∧
      own (MProp.emp ∗ cellPt (0, 0) Perm.full (encodeBV v 0)) (store₁.write 0 0 1 (encodeBV v)) :=
  let h := LocalG.body_ok (store1_localG 0 0 v 0) (R := MProp.emp) (v := ())
    (m' := store₁.write 0 0 1 (encodeBV v)) wf_store₁ trivial
    (own_mono (fun r hr => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl, hr⟩)
      (own_cell store₁ (0, 0) 0 (by decide)))
    (show WOp.run (.store 0 0 .b1 v) store₁ = _ by
      simp [WOp.run, store₁, Width.bytes, pageSize])
  ⟨h.1, h.2.1⟩


end FVM.Tests.Core.Memory.BodyWalk

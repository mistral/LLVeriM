import Equiv.Whole.UBFreeOracleIndepBMemOps
import Equiv.Whole.UBFreeOracleIndepARoute

/-!
# The frame pop under the placement renaming

(B) relates two runs at two oracles through `AddrRen m m'` (`UBFreeOracleIndepB.lean:34`): the
memories are equal once every block address and the mark are erased (`Mem.blind`). (B)'s frame
leaf `frameLeaf` (`UBFreeOracleIndepBMemOps.lean:310`) proves the pop blind only under
`MemJ.noFrame`: every frame owns no block, so `endAll` kills nothing. (A) has allocas, so a pop
kills blocks. This file drops that premise.

`Mem.popFrame` (`IR/Memory/Mem.lean:1513`) ends the top frame's blocks with `endAll`
(`Mem.lean:482`), a fold of `setLive _ .dead`, and resets the frame list and `used`. None of these
reads or writes an address. So the pop commutes with `Mem.blind` (`blind_popFrame`), and two
renamed memories pop to renamed memories, or fail with the same outcome (`AddrRen.popFrame`). The
same holds for the other frame operations a step uses: `pushFrame`/`charge`/`pushFrameB` (call
entry), `uncharge`, `setFrameHidden` (tail call), and any `modifyMeta`/`setLive` whose update
does not read the address (`AddrRen.modifyMeta`).

The killed blocks' `reused` bit reads addresses (`Mem.reused`, `Mem.lean:528`), so it can differ
between the two popped memories. It is never consulted: `Mem.check` reads it only for an accessed
block, and under `InvOwn4` an accessed pointer is `VLive`, hence not dead
(`UBFreeOracleIndepARoute.check_reused_false`; `check_ren_vlive`). The rule-6 pair at the end
shows both halves: the pop is blind (`ex_pop_blind`), and `reused` after it is not
(`ex_reused_not_blind`).

At the monad level, `selfR_popFrame` is (B)'s `K.selfR_popFrame` (`UBFreeOracleIndepBCtl.lean:60`)
for any memory invariant `J` that the pop keeps, in place of `MemJ A`. The weaker invariant is
meant to be such a `J`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAPop

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole.UBFreeOracleIndepB

set_option autoImplicit false

/-! ## Block-record updates that do not read the address -/

/-- An update of a block record that commutes with erasing the address. -/
def AddrFree (f : BlockMeta → BlockMeta) : Prop := ∀ k, BlockMeta.blind (f k) = f (BlockMeta.blind k)

theorem addrFree_live (l : Live) : AddrFree fun k => { k with live := l } := fun _ => rfl

theorem addrFree_hidden (h : Bool) : AddrFree fun k => { k with hidden := h } := fun _ => rfl

theorem blind_modifyMeta (m : Mem) (b : BlockId) {f : BlockMeta → BlockMeta} (hf : AddrFree f) :
    Mem.blind (m.modifyMeta b f) = (Mem.blind m).modifyMeta b f := by
  simp only [Mem.blind, Mem.modifyMeta]
  congr 1
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split <;> cases (m.blocks[i]?) <;> simp
  exact hf _

theorem AddrRen.modifyMeta {m m' : Mem} (h : AddrRen m m') (b : BlockId)
    {f : BlockMeta → BlockMeta} (hf : AddrFree f) : AddrRen (m.modifyMeta b f) (m'.modifyMeta b f) := by
  unfold AddrRen at h ⊢
  rw [blind_modifyMeta _ _ hf, blind_modifyMeta _ _ hf, h]

theorem blind_setLive (m : Mem) (b : BlockId) (l : Live) :
    Mem.blind (m.setLive b l) = (Mem.blind m).setLive b l :=
  blind_modifyMeta m b (addrFree_live l)

theorem AddrRen.setLive {m m' : Mem} (h : AddrRen m m') (b : BlockId) (l : Live) :
    AddrRen (m.setLive b l) (m'.setLive b l) :=
  AddrRen.modifyMeta h b (addrFree_live l)

/-- **`endAll` commutes with erasing the addresses**: it sets liveness block by block. -/
theorem blind_endAll (bs : List BlockId) : ∀ m : Mem, Mem.blind (m.endAll bs) = (Mem.blind m).endAll bs := by
  induction bs with
  | nil => intro m; rfl
  | cons b bs ih =>
    intro m
    show Mem.blind ((m.setLive b .dead).endAll bs) = ((Mem.blind m).setLive b .dead).endAll bs
    rw [ih, blind_setLive]

theorem AddrRen.endAll {m m' : Mem} (h : AddrRen m m') (bs : List BlockId) :
    AddrRen (m.endAll bs) (m'.endAll bs) := by
  unfold AddrRen at h ⊢
  rw [blind_endAll, blind_endAll, h]

/-! ## The pop -/

/-- **The pop commutes with erasing the addresses**, whatever blocks the top frame owns. -/
theorem blind_popFrame (m : Mem) : m.popFrame.map Mem.blind = (Mem.blind m).popFrame := by
  unfold Mem.popFrame
  have hf : (Mem.blind m).frames = m.frames := rfl
  rw [hf]
  cases m.frames with
  | nil => rfl
  | cons fr frs =>
    show Except.ok (Mem.blind { m.endAll fr.blks with frames := frs, used := fr.usedAt }) =
      Except.ok { (Mem.blind m).endAll fr.blks with frames := frs, used := fr.usedAt }
    rw [← blind_endAll]
    rfl

/-- **(c4)** Two renamed memories pop to renamed memories, or both fail with the same outcome. No
premise on liveness or on the frames' blocks. -/
theorem AddrRen.popFrame {m m' : Mem} (h : AddrRen m m') :
    (∃ e, m.popFrame = .error e ∧ m'.popFrame = .error e) ∨
      ∃ m1 m1', m.popFrame = .ok m1 ∧ m'.popFrame = .ok m1' ∧ AddrRen m1 m1' := by
  have e1 := blind_popFrame m
  have e2 := blind_popFrame m'
  unfold AddrRen at h
  rw [h, ← e2] at e1
  cases h1 : m.popFrame <;> cases h2 : m'.popFrame <;> rw [h1, h2] at e1 <;>
    simp [Except.map] at e1
  · exact .inl ⟨_, rfl, by rw [e1]⟩
  · exact .inr ⟨_, _, rfl, rfl, e1⟩

/-- The pop as a write is blind under any memory invariant `J` it keeps. -/
theorem writeBlind_popFrame {J : Mem → Prop} (hJ : ∀ m m1, J m → m.popFrame = .ok m1 → J m1) :
    WriteBlind J (fun (mm : Mem) => mm.popFrame.map fun m1 => ((), m1)) := by
  intro m m' hr hI hI'
  rcases AddrRen.popFrame hr with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, h3⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp only [h1]; rfl, by simp only [h2]; rfl, OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp only [h1]; rfl, by simp only [h2]; rfl, h3,
      hJ _ _ hI h1, hJ _ _ hI' h2⟩))

section
variable [Who]

/-- **The frame pop over the whole state is blind** under any memory invariant `J` the pop keeps:
(B)'s `K.selfR_popFrame` without `MemJ`'s empty-frame premise. -/
theorem selfR_popFrame {J : Mem → Prop} (hJ : ∀ m m1, J m → m.popFrame = .ok m1 → J m1) :
    SelfR J (popFrame : M Unit) := by
  rw [popFrame_mem]
  exact SelfR.bind (SelfR.memWrite' (writeBlind_popFrame hJ)) fun _ =>
    SelfR.modify' (fun _ => rfl) (fun _ => rfl)

end

/-! ## Call entry, stack charge and tail calls -/

theorem blind_pushFrame (m : Mem) : Mem.blind m.pushFrame = (Mem.blind m).pushFrame := rfl

theorem AddrRen.pushFrame {m m' : Mem} (h : AddrRen m m') : AddrRen m.pushFrame m'.pushFrame := by
  unfold AddrRen at h ⊢
  rw [blind_pushFrame, blind_pushFrame, h]

theorem blind_charge (B : Option Nat) (n : Nat) (m : Mem) :
    (m.charge B n).map Mem.blind = (Mem.blind m).charge B n := by
  unfold Mem.charge
  have hu : (Mem.blind m).used = m.used := rfl
  rw [hu]
  split <;> rfl

theorem blind_uncharge (n : Nat) (m : Mem) :
    (m.uncharge n).map Mem.blind = (Mem.blind m).uncharge n := rfl

theorem blind_pushFrameB (cfg : SemCfg) (f : Nat) (m : Mem) :
    (m.pushFrameB cfg f).map Mem.blind = (Mem.blind m).pushFrameB cfg f := by
  unfold Mem.pushFrameB
  rw [blind_charge, blind_pushFrame]

/-- A memory operation that commutes with erasing the addresses keeps the renaming, or fails with
the same outcome on both sides. -/
theorem AddrRen.of_blind {g : Mem → Except Outcome Mem}
    (hg : ∀ m, (g m).map Mem.blind = (g (Mem.blind m)).map Mem.blind) {m m' : Mem}
    (h : AddrRen m m') :
    (∃ e, g m = .error e ∧ g m' = .error e) ∨
      ∃ m1 m1', g m = .ok m1 ∧ g m' = .ok m1' ∧ AddrRen m1 m1' := by
  have e1 := hg m
  have e2 := hg m'
  unfold AddrRen at h
  rw [h, ← e2] at e1
  cases h1 : g m <;> cases h2 : g m' <;> rw [h1, h2] at e1 <;> simp [Except.map] at e1
  · exact .inl ⟨_, rfl, by rw [e1]⟩
  · exact .inr ⟨_, _, rfl, rfl, e1⟩

theorem blind_blind (m : Mem) : Mem.blind (Mem.blind m) = Mem.blind m := by
  simp [Mem.blind, Array.map_map, Function.comp_def, BlockMeta.blind]

theorem AddrRen.pushFrameB {m m' : Mem} (h : AddrRen m m') (cfg : SemCfg) (f : Nat) :
    (∃ e, m.pushFrameB cfg f = .error e ∧ m'.pushFrameB cfg f = .error e) ∨
      ∃ m1 m1', m.pushFrameB cfg f = .ok m1 ∧ m'.pushFrameB cfg f = .ok m1' ∧ AddrRen m1 m1' :=
  AddrRen.of_blind (g := fun m => m.pushFrameB cfg f) (fun m => by
    rw [blind_pushFrameB, blind_pushFrameB, blind_blind]) h

theorem AddrRen.uncharge {m m' : Mem} (h : AddrRen m m') (n : Nat) :
    ∃ m1 m1', m.uncharge n = .ok m1 ∧ m'.uncharge n = .ok m1' ∧ AddrRen m1 m1' :=
  ⟨_, _, rfl, rfl, by
    have := congrArg (fun z : Mem => { z with used := z.used - n }) (show Mem.blind m = Mem.blind m' from h)
    exact this⟩

/-- Hiding or revealing the top frame's blocks (a `tail` call) commutes with erasing the
addresses. -/
theorem blind_setFrameHidden (m : Mem) (hd : Bool) :
    Mem.blind (m.setFrameHidden hd) = (Mem.blind m).setFrameHidden hd := by
  unfold Mem.setFrameHidden
  have hf : (Mem.blind m).frames = m.frames := rfl
  rw [hf]
  clear hf
  cases m.frames with
  | nil => rfl
  | cons fr _ =>
    simp only []
    generalize fr.blks = bs
    induction bs generalizing m with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ih, blind_modifyMeta _ _ (addrFree_hidden hd)]

theorem AddrRen.setFrameHidden {m m' : Mem} (h : AddrRen m m') (hd : Bool) :
    AddrRen (m.setFrameHidden hd) (m'.setFrameHidden hd) := by
  unfold AddrRen at h ⊢
  rw [blind_setFrameHidden, blind_setFrameHidden, h]

/-! ## What the pop does to liveness (address-free) -/

theorem meta?_setLive (m : Mem) (b b' : BlockId) (l : Live) :
    (m.setLive b l).meta? b' = if b = b' then (m.meta? b').map fun k => { k with live := l }
      else m.meta? b' := by
  simp only [Mem.setLive, Mem.modifyMeta, Mem.meta?, Array.getElem?_modify]

theorem meta?_endAll_of_not_mem (bs : List BlockId) {b : BlockId} (hb : b ∉ bs) :
    ∀ m : Mem, (m.endAll bs).meta? b = m.meta? b := by
  induction bs with
  | nil => intro m; rfl
  | cons c cs ih =>
    intro m
    show ((m.setLive c .dead).endAll cs).meta? b = m.meta? b
    rw [ih (fun h => hb (List.mem_cons_of_mem _ h)), meta?_setLive]
    split
    · rename_i h; subst h; exact absurd List.mem_cons_self hb
    · rfl

/-- **A pop changes only the popped frame's blocks**: every other block keeps its record, its
liveness included. With `InvOwn4`'s ownership this is why the pop leaves every held pointer live
(`invOwn4_leave` on `.frame`). -/
theorem popFrame_meta?_of_not_mem {m m1 : Mem} {fr : Frame} {frs : List Frame}
    (hf : m.frames = fr :: frs) (hp : m.popFrame = .ok m1) {b : BlockId} (hb : b ∉ fr.blks) :
    m1.meta? b = m.meta? b := by
  unfold Mem.popFrame at hp
  rw [hf] at hp
  cases hp
  exact meta?_endAll_of_not_mem fr.blks hb m

/-! ## Rule 6 (proved): the pop is blind, `reused` after it is not -/

/-- A memory with one stack block (block 1, alive at address `a`, size 8) owned by the top frame. -/
def exMem (a : BitVec 64) : Mem :=
  { blocks := #[BlockMeta.null,
      { size := 8, align := 1, addr := a, kind := .stack, live := .alive }],
    contents := ∅, frames := [{ blks := [1], usedAt := 0 }], mark := 0 }

/-- The two placements differ only in block 1's address: they are renamed. -/
theorem exMem_ren : AddrRen (exMem 16) (exMem 64) := by
  unfold AddrRen exMem Mem.blind
  simp [BlockMeta.blind]

/-- **The pop of a frame that owns a block is blind**: (B)'s `frameLeaf` does not cover it (its
`MemJ.noFrame` fails at `exMem`), and `AddrRen.popFrame` does. -/
theorem ex_pop_blind :
    ∃ m1 m1', (exMem 16).popFrame = .ok m1 ∧ (exMem 64).popFrame = .ok m1' ∧ AddrRen m1 m1' := by
  rcases AddrRen.popFrame exMem_ren with ⟨e, h1, -⟩ | h
  · simp [exMem, Mem.popFrame] at h1
  · exact h

/-- **After the pop, `reused` of the killed block depends on the placement**: add an alive block 2
at address 16 to both popped memories. Block 1, now dead, overlaps it at placement 16 and not at
placement 64. So a step that consulted `reused` on a dead block would not be blind; `InvOwn4`'s
`VLive` (`check_reused_false`) is what keeps `Mem.check` from doing so. -/
theorem ex_reused_not_blind :
    let k2 : BlockMeta := { size := 8, align := 1, addr := 16, kind := .stack, live := .alive }
    let after (a : BitVec 64) : Mem :=
      { blocks := #[BlockMeta.null,
          { size := 8, align := 1, addr := a, kind := .stack, live := .dead }, k2],
        contents := ∅, frames := [], mark := 0 }
    AddrRen (after 16) (after 64) ∧
      (after 16).reused { size := 8, align := 1, addr := 16, kind := .stack, live := .dead } = true ∧
      (after 64).reused { size := 8, align := 1, addr := 64, kind := .stack, live := .dead } = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [AddrRen, Mem.blind, BlockMeta.blind]
  · decide
  · decide

end Equiv.Whole.UBFreeOracleIndepAPop

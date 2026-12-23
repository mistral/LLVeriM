import LLVM2Lean.Kit.MemOps.Basic
import LLVM2Lean.IR.Spec.Call
import LLVM2Lean.IR.Memory.Budget
import LLVM2Lean.IR.Memory.Wf

/-!
# The `alloca` path: charge, placement, contents, frame and release

An `alloca` instruction runs `allocaStep` (`LLVM2Lean/IR/Sem/Step.lean`): the size check against
`Mem.maxAlloc` (UB at `2^63` bytes or more), the stack charge `Mem.charge cfg.budget
(cfg.cost.alloca static size)` (through `stackWrite_charge`), then the placement `Mem.alloca`; the
frame's blocks are ended (dead, not freed) and its bytes given back by `Mem.popFrame` at return. A proof of a block
with an `alloca` meets exactly these functions; this module gives what closes its goals and what a
proof needs about the new block, on the semantics' functions as they are, beyond
`LLVM2Lean.IR.Memory.Laws` (`alloca_eq_ok`, `alloca_fresh`, `meta?_alloca`, `load_alloca`,
`popFrame_eq_ok`, `popFrame_check_ub`, `popFrame_bytesOf`):

* **charge**: `charge_ok` and `charge_ne_error` (within the budget: the charge's error VC closes),
  `charge_eq_error_iff` (its only error is `stackOverflow`, over a budget), `charge_frame`,
  `frameCost_ir_alloca` and the x86 forms (what an `alloca` is charged), `pushFrameB_ok`;
* **size check**: `alloca_size_ub`;
* **the new block**: `alloca_new` (next block id, offset 0, its record: size, alignment, `stack`,
  alive unless some `lifetime.start` uses it, writable), `check_alloca_self` (accesses inside it
  pass), `alloca_blk_ne` (distinct from every existing block, so two allocas are distinct);
* **contents**: `contents_alloca`, `byteAt_alloca`, `readBytes_alloca` (no byte changes);
  `byteAt_alloca_self`, `readBytes_alloca_self`, `load_alloca_self` (in a well-formed memory the
  new block is uninitialised: poison);
* **frame**: `alloca_frame` (contents, `used`, `peak` unchanged; the block joins the innermost
  frame), `check_alloca_other` (but a dead block's read, which the new block may reuse),
  `liveOf_alloca_other`;
* **release**: `popFrame_eq_cons` (the library's `LLVM2Lean.IR.popFrame_used` with the frame named),
  `usedAt_alloca`, `popFrame_used_of_push` (after a push, steps that keep the frames' marks and the
  pop, `used` is the caller's again: the frame's charges and its allocas' are given back),
  `popFrame_dead` (the frame's allocas are dead: a load through an old pointer reads poison, a
  store is UB).

The placement's failure (`Mem.alloca … = .error .oom`, when the oracle's answer decodes to no free
address) is no lemma's to close: `oom` is not a bad outcome (`Outcome.isBad`), so a safety
contract admits it in its error postcondition.
-/

namespace LLVMKit.MemOps
open LLVM2Lean.IR

/-! ## The stack charge -/

/-- **A charge within the budget succeeds** (every budget the configuration has holds the new
usage), with `n` more bytes in use. -/
theorem charge_ok {B : Option Nat} {n : Nat} {m : Mem} (hB : ∀ b, B = some b → m.used + n ≤ b) :
    m.charge B n = .ok { m with used := m.used + n, peak := max m.peak (m.used + n) } := by
  unfold Mem.charge
  rw [ite_eq_left (by cases B with
    | none => rfl
    | some b => simpa using hB b rfl)]

/-- **The charge's error VC closes within the budget**: the form a proof meets for an
`alloca`'s or a frame's charge (`Mem.charge cfg.budget n mem = .error e → …`). -/
theorem charge_ne_error {B : Option Nat} {n : Nat} {m : Mem} (hB : ∀ b, B = some b → m.used + n ≤ b)
    (e : Outcome) : m.charge B n ≠ .error e := by
  rw [charge_ok hB]; exact fun h => nomatch h

/-- **A charge fails only over a budget, with `stackOverflow`.** -/
theorem charge_eq_error_iff {B : Option Nat} {n : Nat} {m : Mem} {e : Outcome} :
    m.charge B n = .error e ↔ (∃ b, B = some b ∧ b < m.used + n) ∧ e = .stackOverflow := by
  constructor
  · intro h
    unfold Mem.charge at h
    split at h
    · cases h
    · rename_i hB
      cases h
      cases B with
      | none => exact absurd rfl hB
      | some b => exact ⟨⟨b, rfl, by simpa using hB⟩, rfl⟩
  · rintro ⟨⟨b, rfl, hb⟩, rfl⟩
    unfold Mem.charge
    rw [ite_eq_right (by simpa using hb)]

/-- **What a charge changes**: `used` grows by `n` (`peak` follows); blocks, frames, contents and
the layout's mark are unchanged. -/
theorem charge_frame {B : Option Nat} {n : Nat} {m m' : Mem} (h : m.charge B n = .ok m') :
    m'.used = m.used + n ∧ m'.blocks = m.blocks ∧ m'.frames = m.frames ∧
      m'.contents = m.contents ∧ m'.mark = m.mark := by
  unfold Mem.charge at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- At IR costs (`FrameCost.ir`, the default) an `alloca` is charged its size. -/
@[simp] theorem frameCost_ir_alloca (st : Bool) (n : Nat) : FrameCost.ir.alloca st n = n := by
  cases st <;> rfl

/-- At x86 costs a static `alloca` is charged nothing (the frame size `su` holds it). -/
@[simp] theorem frameCost_x86_alloca_static (su ex : Nat → Nat) (n : Nat) :
    (FrameCost.x86 su ex).alloca true n = 0 := rfl

/-- At x86 costs a dynamic `alloca` is charged its size rounded up to 16 bytes. -/
@[simp] theorem frameCost_x86_alloca_dynamic (su ex : Nat → Nat) (n : Nat) :
    (FrameCost.x86 su ex).alloca false n = (n + 15) / 16 * 16 := rfl

/-- **Entering a function within the budget succeeds** (`Mem.pushFrameB`): the frame is pushed
with the caller's usage as its mark, and its cost charged; blocks and contents are unchanged. -/
theorem pushFrameB_ok {cfg : SemCfg} {m : Mem} {f : Nat}
    (hB : ∀ b, cfg.budget = some b → m.used + cfg.cost.push f ≤ b) :
    ∃ m', m.pushFrameB cfg f = .ok m' ∧ m'.used = m.used + cfg.cost.push f ∧
      m'.frames.map (·.usedAt) = m.used :: m.frames.map (·.usedAt) ∧ m'.blocks = m.blocks ∧
      m'.contents = m.contents :=
  ⟨_, charge_ok (m := m.pushFrame) hB, rfl, rfl, rfl, rfl⟩

/-! ## The size check and the new block -/

/-- **An `alloca` of `2^63` bytes or more is UB** (in a function frame; `allocaStep` checks the
same bound before it charges). -/
theorem alloca_size_ub {m : Mem} {size align c : Nat} {d : Bool} (hfr : m.frames ≠ [])
    (hs : Mem.maxAlloc ≤ size) : ∃ why, m.alloca size align d c = .error (.ub why) := by
  unfold Mem.alloca
  split
  · exact absurd ‹_› hfr
  · rw [ite_eq_left hs]; exact ⟨_, rfl⟩

/-- **The new block**: the pointer is offset 0 of the next block id, the memory has one block
more, and the block's record has the `alloca`'s size and alignment, kind `stack`, alive unless some
`lifetime.start` uses it (`d`), not hidden and writable. -/
theorem alloca_new {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) :
    p = ⟨m.blocks.size, 0, []⟩ ∧ m'.blocks.size = m.blocks.size + 1 ∧
      ∃ k, m'.meta? p.blk = some k ∧ k.size = size ∧ k.align = align ∧ k.kind = .stack ∧
        k.live = (if d then .dead else .alive) ∧ k.hidden = false ∧ k.readOnly = false := by
  obtain ⟨-, -, ⟨a, hk⟩, -⟩ := Mem.alloca_fresh h
  obtain ⟨fr, frs, x, -, -, -, hp, hm⟩ := Mem.alloca_eq_ok h
  exact ⟨hp, by rw [hm]; simp, _, hk, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **An access inside a fresh alive `alloca` passes the check**, read or write: in bounds, at an
alignment that divides the block's (the `alloca`'s `align`) and the offset. `hnull`: the memory has
its null block (`Mem.Wf.nonnull`), so the new block is not block 0. -/
theorem check_alloca_self {m m' : Mem} {size align c : Nat} {p q : Ptr}
    (h : m.alloca size align false c = .ok (p, m')) (hnull : 0 < m.blocks.size)
    (hb : q.blk = p.blk) {n a : Nat} (hn : q.off.toNat + n ≤ size)
    (ha : 0 < align ∧ align % a = 0) (ho : q.off.toNat % a = 0) (acc : Mem.Access) :
    ∃ k, m'.check q n a acc = .ok k ∧ k.size = size ∧ k.live = .alive := by
  obtain ⟨hp, -, k, hk, hsz, hal, -, hlive, hhid, hro⟩ := alloca_new h
  simp only [Bool.false_eq_true, ite_false] at hlive
  refine ⟨k, Mem.check_eq_ok_iff.mpr ⟨?_, hb ▸ hk, by rw [hlive]; simp, hhid,
    fun _ => ⟨hlive, hro⟩, by omega, by rw [hal]; exact ⟨ha.1, .inl ha.2⟩, .inl ho,
    fun _ => by simp [Mem.reused, hlive]⟩, hsz, hlive⟩
  rw [hb, hp]; exact Nat.pos_iff_ne_zero.mp hnull

/-- **The new block is none of the existing ones**: every block with a record before the `alloca`
differs from it (so two allocas give two blocks, whatever runs between them). -/
theorem alloca_blk_ne {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} {b : BlockId}
    {k : BlockMeta} (h : m.alloca size align d c = .ok (p, m')) (hb : m.meta? b = some k) :
    b ≠ p.blk := by
  intro he
  rw [he, (Mem.alloca_fresh h).2.1] at hb
  cases hb

/-! ## Contents -/

/-- `alloca` writes no byte. -/
theorem contents_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) : m'.contents = m.contents := by
  obtain ⟨fr, frs, x, -, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok h
  rfl

/-- Every byte reads as before an `alloca`. -/
theorem byteAt_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) (b : BlockId) (o : Nat) :
    m'.byteAt b o = m.byteAt b o := by
  simp only [Mem.byteAt, contents_alloca h]

/-- Every byte range reads as before an `alloca`. -/
theorem readBytes_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) (b : BlockId) (o n : Nat) :
    m'.readBytes b o n = m.readBytes b o n := by
  simp only [Mem.readBytes, byteAt_alloca h]

/-- **A fresh block is uninitialised**: in a well-formed memory (`Mem.Wf`: no stored byte outside
an existing block), every byte of the new block reads as poison. -/
theorem byteAt_alloca_self {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.alloca size align d c = .ok (p, m')) (o : Nat) : m'.byteAt p.blk o = Byte.poison := by
  rw [byteAt_alloca h]
  unfold Mem.byteAt
  apply Std.ExtTreeMap.getD_eq_fallback
  intro hmem
  obtain ⟨k, hk, -⟩ := hw.contents _ _ hmem
  rw [(Mem.alloca_fresh h).2.1] at hk
  cases hk

/-- A fresh block's bytes read as poison (`byteAt_alloca_self`). -/
theorem readBytes_alloca_self {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.alloca size align d c = .ok (p, m')) (o n : Nat) :
    m'.readBytes p.blk o n = Byte.poisons n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [Mem.readBytes, byteAt_alloca_self hw h]

/-- **A load from a fresh block decodes poison bytes** (an integer load gives poison), given the
load's check. -/
theorem load_alloca_self {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.alloca size align d c = .ok (p, m')) {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (ht : t.storable = true) (hq : m'.check q t.storeSize a .read = .ok k) (hb : q.blk = p.blk) :
    m'.load t (.val q) a = .ok (decode t (Byte.poisons t.storeSize)) := by
  rw [Mem.load_eq ht hq]
  unfold Mem.bytesOf
  split
  · rw [Mem.loadBytes_poisons]
  · rw [hb, readBytes_alloca_self hw h, Mem.loadBytes_poisons]

/-! ## Frame -/

/-- **What an `alloca` changes besides its block**: contents, stack usage and peak unchanged; the
new block joins the innermost frame, the other frames unchanged. -/
theorem alloca_frame {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) :
    m'.contents = m.contents ∧ m'.used = m.used ∧ m'.peak = m.peak ∧
      ∃ fr frs, m.frames = fr :: frs ∧ m'.frames = { fr with blks := p.blk :: fr.blks } :: frs := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok h
  exact ⟨rfl, rfl, rfl, fr, frs, hf, rfl⟩

/-- **Every access check to another block is unchanged by an `alloca`**, but a read of a dead
block: the new block may take its addresses, which makes the read `unsupported` (`Mem.reused`). -/
theorem check_alloca_other {m m' : Mem} {size align c : Nat} {d : Bool} {p q : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) (hq : q.blk ≠ p.blk) (n a : Nat)
    (acc : Mem.Access) (hd : acc = .write ∨ ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) :
    m'.check q n a acc = m.check q n a acc := by
  rcases hd with rfl | hd
  · exact Mem.check_congr_write n a (Mem.meta?_alloca h hq)
  · exact Mem.check_congr_reused n a acc (Mem.meta?_alloca h hq) fun k hk => by
      rw [Mem.reused_of_live_ne (hd k hk), Mem.reused_of_live_ne (hd k hk)]

/-- Every other block's lifecycle state is unchanged by an `alloca`. -/
theorem liveOf_alloca_other {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) {b : BlockId} (hb : b ≠ p.blk) :
    m'.liveOf b = m.liveOf b := by
  simp only [Mem.liveOf, Mem.meta?_alloca h hb]

/-! ## Release at return -/

/-- **A return gives the frame's bytes back**: `used` becomes the innermost frame's mark (the
usage when it was pushed, `LLVM2Lean.IR.popFrame_used`), and that frame is dropped. -/
theorem popFrame_eq_cons {m m' : Mem} (h : m.popFrame = .ok m') :
    ∃ fr frs, m.frames = fr :: frs ∧ m'.used = fr.usedAt ∧ m'.frames = frs := by
  obtain ⟨fr, frs, hf, hf', -⟩ := Mem.popFrame_eq_ok h
  have hu := LLVM2Lean.IR.popFrame_used h
  rw [hf] at hu
  have hu' : some fr.usedAt = some m'.used := hu
  exact ⟨fr, frs, hf, (Option.some.inj hu').symm, hf'⟩

/-- An `alloca` keeps every frame's mark. -/
theorem usedAt_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) :
    m'.frames.map (·.usedAt) = m.frames.map (·.usedAt) := by
  obtain ⟨-, -, -, fr, frs, hf, hf'⟩ := alloca_frame h
  rw [hf, hf']; rfl

/-- **After a push and steps that keep the frames' marks, the pop gives the caller's usage
back**: whatever the frame and its allocas charged (`charge_frame`, `usedAt_alloca`; stores and
the memory intrinsics keep the frames). The memory `m₀` is the one entered from: the push is
`m₀.pushFrame` (`Mem.pushFrameB` charges after it, which keeps the frames). -/
theorem popFrame_used_of_push {m₀ m m' : Mem}
    (hfr : (m.frames.map (·.usedAt)).head? = some m₀.used) (h : m.popFrame = .ok m') :
    m'.used = m₀.used := by
  rw [List.head?_map] at hfr
  exact Option.some.inj ((LLVM2Lean.IR.popFrame_used h).symm.trans hfr)

/-- **The pop ends the frame's blocks**, its allocas among them: dead, not freed (a stack end is
not a free). -/
theorem popFrame_dead {m m' : Mem} {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (h : m.popFrame = .ok m') {b : BlockId} (hb : b ∈ fr.blks) {k : BlockMeta}
    (hk : m.meta? b = some k) : m'.liveOf b = .dead := by
  obtain ⟨fr', frs', hf', -, hl, -⟩ := Mem.popFrame_eq_ok h
  rw [hf] at hf'
  cases hf'
  rw [hl b, ite_eq_left ⟨hb, by simp [hk]⟩]

end LLVMKit.MemOps

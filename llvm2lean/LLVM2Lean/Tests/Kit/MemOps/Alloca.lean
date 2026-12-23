import LLVM2Lean.Kit.MemOps.AllocaArr

/-!
# Tests of `LLVM2Lean.Kit.MemOps.Alloca`

* **In proofs.** The charge's error goal of a 64-byte static `alloca` under a budget at
  IR costs (FactRec's mutant), closed from room in the budget, and its overflow; the size check; two
  `int` arrays allocated in `main` (5 and 4 ints, as ReverseInplace's caller): distinct blocks, each
  writable over its size, the first's `i32` loads poison; a frame's push, charge, `alloca` and pop
  giving the caller's usage back and freeing the block.
* **On runs.** From the empty memory: push, charge 64 bytes under a budget of 100, `alloca` 64
  bytes: the block reads poison and `used` is 64; the pop gives `used = 0` back and frees the block;
  the same charge under a budget of 32 overflows.
-/

namespace LLVMKitTests.MemOps.Alloca
open LLVM2Lean.IR LLVM2Lean.IR.Logic LLVMKit.MemOps

/-! ## In proofs -/

/-- **FactRec's mutant at its `alloca`**: the charge's error VC of a static 64-byte `alloca` at IR
costs closes when the budget has room for 64 more bytes. -/
example {cfg : SemCfg} {m : Mem} {b : Nat} (hc : cfg.cost = FrameCost.ir)
    (hb : cfg.budget = some b) (hroom : m.used + 64 ≤ b) (e : Outcome) :
    m.charge cfg.budget (cfg.cost.alloca true 64) ≠ .error e := by
  rw [hc, frameCost_ir_alloca]
  exact charge_ne_error (fun b' hb' => by rw [hb] at hb'; cases hb'; exact hroom) e

/-- Without room the same charge overflows the stack (and nothing else). -/
example {m : Mem} (h0 : m.used = 0) :
    m.charge (some 0) (FrameCost.ir.alloca true 64) = .error .stackOverflow :=
  charge_eq_error_iff.mpr ⟨⟨0, rfl, by simp [h0]⟩, rfl⟩

/-- The size check: an `alloca` of `2^63` bytes in a frame is UB. -/
example {m : Mem} {c : Nat} : ∃ why, m.pushFrame.alloca (2 ^ 63) 1 false c = .error (.ub why) :=
  alloca_size_ub (by simp [Mem.pushFrame]) (Nat.le_refl _)

/-- **`main`'s two `int` arrays** (5 and 4 ints, `align 16`): two distinct blocks, each writable
over its 20 or 16 bytes at `i32` alignment, and the first one's `i32` loads read poison. -/
example {m m₁ m₂ : Mem} {c₁ c₂ : Nat} {p q : Ptr} (hw : m.Wf)
    (h₁ : m.alloca 20 16 false c₁ = .ok (p, m₁)) (h₂ : m₁.alloca 16 16 false c₂ = .ok (q, m₂)) :
    p.blk ≠ q.blk ∧ (∃ k, m₂.check p 20 4 .write = .ok k) ∧ (∃ k, m₂.check q 16 4 .write = .ok k) ∧
      m₁.load (.int 32) (.val p) 4 = .ok (.int 32 .poison) := by
  obtain ⟨hp, hsz, k₁, hk₁, -⟩ := alloca_new h₁
  obtain ⟨hq, -, -⟩ := alloca_new h₂
  have hne : p.blk ≠ q.blk := alloca_blk_ne h₂ hk₁
  obtain ⟨k, hck, -⟩ := check_alloca_self h₁ hw.nonnull (q := p) rfl (n := 20) (a := 4)
    (by rw [hp]; simp) (by decide) (by rw [hp]; simp) .write
  obtain ⟨k', hck', -⟩ := check_alloca_self h₂ (by omega) (q := q) rfl (n := 16) (a := 4)
    (by rw [hq]; simp) (by decide) (by rw [hq]; simp) .write
  obtain ⟨kr, hkr, -⟩ := check_alloca_self h₁ hw.nonnull (q := p) rfl (n := 4) (a := 4)
    (by rw [hp]; simp) (by decide) (by rw [hp]; simp) .read
  refine ⟨hne, ⟨k, by rw [check_alloca_other h₂ hne _ _ _ (.inl rfl)]; exact hck⟩, ⟨k', hck'⟩, ?_⟩
  rw [load_alloca_self hw h₁ rfl hkr rfl]
  rfl

/-- **A frame's life gives the stack back**: push, charge 64 bytes, `alloca` them, pop: `used` is
the caller's again and the block is dead (a stack end is not a free). -/
example {m m₁ m₂ m₃ : Mem} {B : Option Nat} {c : Nat} {p : Ptr}
    (hc : m.pushFrame.charge B 64 = .ok m₁) (h₁ : m₁.alloca 64 16 false c = .ok (p, m₂))
    (h₂ : m₂.popFrame = .ok m₃) : m₃.used = m.used ∧ m₃.liveOf p.blk = .dead := by
  obtain ⟨-, -, hfr, -, -⟩ := charge_frame hc
  obtain ⟨-, -, -, fr, frs, hf, hf'⟩ := alloca_frame h₁
  obtain ⟨-, -, k, hk, -⟩ := alloca_new h₁
  refine ⟨popFrame_used_of_push (m₀ := m) ?_ h₂, popFrame_dead hf' h₂ (by simp) hk⟩
  rw [usedAt_alloca h₁, hfr]
  rfl

/-- **`main`'s 5-`int` array as `reverse` needs it** (`AllocaArr`): room for its 20 bytes, every
element writable at `i32`, and still writable after a store of its first element. -/
example {m m₁ m₂ : Mem} {c : Nat} {p : Ptr} (hw : m.Wf) (h : m.alloca 20 16 false c = .ok (p, m₁))
    (hs : m₁.store (.int 32) (.val p) (.int 32 (.val 7)) 4 = .ok m₂) :
    Room m₁ p 20 ∧
      ∀ i < 5, ∃ k, m₂.check (p.add (i * 4)) (Ty.int 32).storeSize 4 .write = .ok k := by
  refine ⟨room_alloca h hw.nonnull (Nat.le_refl _), fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := alloca_elems_writable (w := 32) (n := 5) (sz := 4) (al := 4) h hw.nonnull
    (by decide) (by decide)
    (by decide) (by decide) i hi
  obtain ⟨q, k', -, -, -, -, rfl⟩ := Mem.store_eq_ok hs
  exact ⟨k, by rw [Mem.check_writeBytes]; exact hk⟩

/-! ## On runs -/

/-- Push a frame on the empty memory, charge 64 bytes under budget `B`, `alloca` 64 bytes. -/
def frame64 (B : Option Nat) : Except Outcome (Ptr × Mem) := do
  let m ← Mem.empty.pushFrame.charge B 64
  m.alloca 64 16 false 0

-- Under a budget of 100: the block reads poison and `used` is 64; the pop gives 0 back and ends
-- the block (dead, not freed).
#guard match frame64 (some 100) with
  | .ok (p, m) =>
    m.readBytes p.blk 0 64 == Byte.poisons 64 && m.used == 64 &&
      match m.popFrame with
      | .ok m' => m'.used == 0 && m'.liveOf p.blk == .dead
      | .error _ => false
  | .error _ => false

-- Under a budget of 32 the charge overflows.
#guard match frame64 (some 32) with
  | .error .stackOverflow => true
  | _ => false

end LLVMKitTests.MemOps.Alloca

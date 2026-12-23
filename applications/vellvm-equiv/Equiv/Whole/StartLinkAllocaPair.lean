import Equiv.Whole.StartLinkMemOom

/-!
# The `alloca` arm's memory core under the address-free `MemRen`

The part of the `.mem` arm's `alloca` case that sees only memories: the
arm becomes a thin wrapper once `StRen`/`Rel` are restated.

`allocaStep` (LLVM2Lean `IR/Sem/Step.lean`) reads the count, raises UB at `maxAlloc ≤ size`, draws
an integer `c`, charges the stack (`Stack.charge cfg.budget …`, budget `none` at the start link's
configuration) and calls `Mem.alloca size (alignOr t al) startsDead c`. The two runs
place their blocks independently, so the linked answer `cL` need not be the unlinked one.

* `place_some_of_room`: room (`liveBytes m + size ≤ B + E`, `E ≤ 2^20`, `align ≤ B`) gives a
  placement at **every** oracle answer (`alloc_ne_oom_slack`).
* `MemRen.alloca_pair`: from `MemRen` and the unlinked room (`AllocaRoom`'s two conjuncts,
  StartLinkStepMem.lean:96, at `size := n.toNat * t.allocSize`, `align := alignOr t al`), the two
  `Mem.alloca` calls at any answers `cU`, `cL` are related: equal errors (the `maxAlloc` UB), or both
  succeed with the linked pointer the renamed unlinked one, the new block `mU.blocks.size`, and
  `MemRen` on the results. Neither side is `oom`. The linked room comes from `MemRen.liveBytes_le`
  with the extras' bytes bounded (`hE`, `ExtraBound`'s `extraBound_hE`).
* `MemRen.charge_alloca_pair`: the same after the budget-free charge, in `allocaStep`'s order, with
  every premise read on the memories before the charge (the charge keeps `blocks`, `frames` and
  the live bytes).

No premise beyond `alloca_ren`'s `hnext`/`hfr` and the room; no address is paired.
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.PlaceOk (liveBytes B)

/-- **Room gives a placement at every answer.** -/
theorem place_some_of_room (m : Mem) {size align E : Nat} (live : Live) (c : Nat)
    (hE : E ≤ 2 ^ 20) (hT : liveBytes m + size ≤ B + E) (hA : align ≤ B) :
    ∃ x, m.place live size (max align 1) c = some x := by
  cases hp : m.place live size (max align 1) c with
  | some x => exact ⟨x, rfl⟩
  | none =>
    exfalso
    apply alloc_ne_oom_slack m .stack live c false false 0 .all false hE hT hA
    unfold Mem.alloc
    rw [hp]

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **The `alloca` pair under the unlinked room** (module docstring). -/
theorem MemRen.alloca_pair (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) (hE : exBytes mL ex ≤ 2 ^ 20)
    (size align : Nat) (startsDead : Bool) (cU cL : Nat) (hfr : mU.frames ≠ [])
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1)
    (hT : liveBytes mU + size ≤ B) (hA : align ≤ B) :
    ExRel (fun (rU : Ptr × Mem) (rL : Ptr × Mem) => rL.1 = renPtr ren rU.1 ∧
        rU.1.blk = mU.blocks.size ∧
        MemRen ren δ extra Z rU.2 rL.2)
      (mU.alloca size align startsDead cU) (mL.alloca size align startsDead cL) := by
  have hU0 : liveBytes mU + size ≤ B + 0 := hT
  obtain ⟨xU, hU⟩ := place_some_of_room mU (E := 0) (if startsDead then .dead else .alive) cU
    (Nat.zero_le _) hU0 hA
  have hLB := h.liveBytes_le ex hex
  have hL0 : liveBytes mL + size ≤ B + 2 ^ 20 := by
    generalize liveBytes mL = a at hLB ⊢
    generalize liveBytes mU = b at hLB hT
    generalize exBytes mL ex = e at hLB hE
    generalize (2 : Nat) ^ 20 = t at hE ⊢
    omega
  obtain ⟨xL, hL⟩ := place_some_of_room mL (E := 2 ^ 20) (if startsDead then .dead else .alive) cL
    (Nat.le_refl _) hL0 hA
  exact h.alloca_ren size align startsDead cU cL hfr hU hL hnext

/-- The budget-free charge keeps the blocks and the frames. -/
theorem charge_none_eq (m : Mem) (n : Nat) :
    m.charge none n = .ok { m with used := m.used + n, peak := max m.peak (m.used + n) } := by
  unfold Mem.charge
  simp

/-- **The charge then the `alloca`**, in `allocaStep`'s order, with the budget `none` (the start
link's `SemCfg`); every premise is on the memories before the charge. -/
theorem MemRen.charge_alloca_pair (h : MemRen ren δ extra Z mU mL) (ex : List BlockId)
    (hex : ∀ b', extra b' → b' ∈ ex) (hE : exBytes mL ex ≤ 2 ^ 20) (k : Nat)
    (size align : Nat) (startsDead : Bool) (cU cL : Nat) (hfr : mU.frames ≠ [])
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1)
    (hT : liveBytes mU + size ≤ B) (hA : align ≤ B) :
    ExRel (fun (rU : Ptr × Mem) (rL : Ptr × Mem) => rL.1 = renPtr ren rU.1 ∧
        rU.1.blk = mU.blocks.size ∧
        MemRen ren δ extra Z rU.2 rL.2)
      ((mU.charge none k).bind fun m => m.alloca size align startsDead cU)
      ((mL.charge none k).bind fun m => m.alloca size align startsDead cL) := by
  rw [charge_none_eq mU, charge_none_eq mL]
  have hc := h.charge_ren k
  rw [charge_none_eq mU, charge_none_eq mL] at hc
  exact MemRen.alloca_pair hc ex hex hE size align startsDead cU cL hfr hnext hT hA

end

end Equiv.Whole.StartLinkRen

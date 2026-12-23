import LLVM2Lean.Tests.IR.Own.Globals

/-!
# `ptrtoint` and owned-frame exits over owned memory, at concrete states

The states of `LLVM2Lean/Tests/IR/Own/Globals.lean`: `sG` (one global block holding `1, 2, 3, 4`, its start
as global `0`'s address) and `sIn f` (inside a call of `f` entered from it, the frame owning no
block). At them:

* `ltripleL_ptrtoint` applies at `sG`, with the exposure stated after the step: the block has
  escaped (`St.escaped_expose`), so the step reports the escape LangRef asks for;
* `ltripleL_popFrame_wr` applies at `sIn 1`;
* `Specs2`'s pointer differences apply at `sIn`, at `g + 16` and `g` (`pdiff_body`,
  `spanExit_body`, the difference `16` bytes, `4` `int`s);
* `Specs2`'s owned-frame exits apply at `sIn 1`, the frame owning no block (`max2_body`,
  `mm_body`, `small_body`, `abs_body`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.PtrToInt

open LLVM2Lean.Tests.IR.Own.Globals LLVM2Lean.Tests.IR.Logic.Specs2

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- The global block's address at `sG`. -/
def adG0 : BitVec 64 := (memG.addrOf (gptr 0)).getD 0

theorem sG_addr : sG.mem.addrOf (gptr 0) = some adG0 := by decide +kernel

/-- The block is neither `unnamed_addr` nor a label, and exists. -/
theorem sG_ok : sG.mem.unnamedAt (gptr 0).blk = false ∧ sG.mem.labelAt (gptr 0).blk = false ∧
    (sG.mem.meta? (gptr 0).blk).isSome = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The library's steps -/

/-- **`ptrtoint` of the global's address at `sG`**: the address, and after it the block has
escaped. -/
theorem ptrtoint_applies :
    Applies (ltripleL_ptrtoint (w := Who.main) {} 64 (gptr 0) adG0 (fun s => s = sG)
      (fun s => s.mem.isEscaped (gptr 0).blk = true)
      (fun _ h => by
        subst h
        exact ⟨sG_ok.1, sG_ok.2.1, rfl, by rw [PPtr.toInt_val_eq sG_addr rfl]; simp⟩)
      (fun _ h => by subst h; exact St.escaped_expose sG (gptr 0) sG_ok.2.2) emp
      (fun _ _ _ _ => False) DivPost.total) sG := fun _ _ =>
  ⟨sG_wf, own_mono (fun _ h => ⟨rfl, h⟩) (own_emp _)⟩

/-- The exposure keeps the pointers the environment held (`St.envHeld_expose`). -/
example (s : St) (q : Ptr) (e : BlockId × List Root) (he : e ∈ s.envHeld) :
    e ∈ (s.expose q).envHeld :=
  exposeStable_envHeld e s q he

/-- The exit of a reader inside a call that writes nothing, at `sIn 1`. -/
theorem popFrame_wr_applies :
    Applies (ltripleL_popFrame_wr (w := Who.main) (f := 1) (W := []) sG
      (fun s => InCallWR 1 [] sG s ∧ TopFrameEmpty s.mem) (fun _ h => h) emp
      (fun _ _ _ _ => False) DivPost.total) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨(sIn_kept 1).inCallWR [], (sIn_kept 1).frame⟩, h⟩)
    (own_emp _)⟩

/-! ## `Specs2`'s pointer differences -/

theorem sIn0_addr : (sIn 0).mem.addrOf (gptr 0) = some adG := by rw [sIn_mem]; decide +kernel
theorem sIn0_addr16 : (sIn 0).mem.addrOf ((gptr 0).add 16) = some adG16 := by
  rw [sIn_mem]; decide +kernel

/-- `pdiff(g + 16, g)` inside a call of `pdiff` (function `1`) from `sG`. -/
theorem pdiff_body_applies (call : CallTarget → M Ret) :
    Applies (pdiff_body (w := Who.main) ((gptr 0).add 16) (gptr 0) adG16 adG rfl rfl sG call)
      (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨(sIn_kept 1).inCallWR [], (sIn_kept 1).frame, sIn_addr16,
    sIn_addr1, by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel,
    by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel, rfl, rfl⟩, h⟩) (own_emp _)⟩

/-- `span_sum`'s exit at `b = g`, `e = g + 16`, `n = 0`: `16` bytes are `4` `int`s, exactly, and
`0 + 4` does not overflow. -/
theorem spanExit_body_applies (call : CallTarget → M Ret) :
    Applies (spanExit_body (w := Who.main) (gptr 0) ((gptr 0).add 16) adG adG16 0 rfl rfl
      (by decide +kernel) (by decide +kernel) .unit sG call) (sIn 0) := fun _ _ =>
  ⟨sIn_wf 0, own_mono (fun _ h => ⟨⟨(sIn_kept 0).inCallWR [], (sIn_kept 0).frame, sIn0_addr,
    sIn0_addr16, by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel,
    by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel, rfl, rfl⟩, h⟩) (own_emp _)⟩

/-! ## `Specs2`'s owned-frame exits, the frame owning no block -/

theorem max2_body_applies (call : CallTarget → M Ret) :
    Applies (max2_body (w := Who.main) 3 5 call [] fun _ => .alive) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨(sIn_kept 1).frame, by rw [recsPt_nil]; exact h⟩)
    (own_emp _)⟩

theorem mm_body_applies (call : CallTarget → M Ret) :
    Applies (mm_body (w := Who.main) 3 5 call [] fun _ => .alive) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨(sIn_kept 1).frame, by rw [recsPt_nil]; exact h⟩)
    (own_emp _)⟩

theorem small_body_applies (call : CallTarget → M Ret) :
    Applies (small_body (w := Who.main) call [] fun _ => .alive) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨(sIn_kept 1).frame, by rw [recsPt_nil]; exact h⟩)
    (own_emp _)⟩

theorem abs_body_applies (call : CallTarget → M Ret) :
    Applies (abs_body (w := Who.main) 3 5 (by decide) (by decide) call [] fun _ => .alive)
      (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨(sIn_kept 1).frame, by rw [recsPt_nil]; exact h⟩)
    (own_emp _)⟩

end LLVM2Lean.Tests.IR.Own.PtrToInt

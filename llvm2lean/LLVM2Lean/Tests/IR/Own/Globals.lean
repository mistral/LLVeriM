import LLVM2Lean.Tests.IR.Logic.CallSite
import LLVM2Lean.Tests.IR.Logic.Specs2
import LLVM2Lean.IR.Own.Concrete

/-!
# Global operands and call-site checks over owned memory, at concrete states

The caller state `sG`: one read-only global block holding `1, 2, 3, 4` (`globalsMem`), its start
as global `0`'s address, no activation; `sIn f` is the state inside a call of `f` entered from it
without a root. The local specifications of `IR/Own/Globals.lean` apply at `sG`
(`ltripleL_const_global`, `ltripleL_checkAttrsAll_int_val`), `Specs2`'s `phi` blocks apply at `sG`,
and each block body of `LLVM2Lean/Tests/IR/Logic/CallSite.lean` applies at `sIn` under any callee
specification whose precondition `A` holds there: the state facts the bodies start from
(`MainSt`, `RefSt`, `AddrSt`, `DerefSt`, `TailSt`) hold at a concrete state. One callee is proved
(`tail_sum`'s `sum`, `gsum_call`): its call-site specification read as a local triple
(`ltripleL_call_of_spec`), and `tail_body` at it, apply at `sIn 1`, with nothing left abstract.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

namespace LLVM2Lean.Tests.IR.Own.Globals

open LLVM2Lean.Tests.IR.Logic LLVM2Lean.Tests.IR.Logic.CallSite

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- One read-only global block holding `1, 2, 3, 4`, aligned to 16. -/
def memG : Mem := globalsMem [.ints 32 [1, 2, 3, 4] 16 true]

/-- The caller's state: the block, its start as global `0`'s address, no activation. -/
def sG : St := { mem := memG, addrs := { globals := #[gptr 0] } }

/-- The state inside a call of `f` from `sG`, entered without a root. -/
def sIn (f : FnId) : St := (enterR {} f m5.f1 {} [] sG).2

/-- The block's address. -/
def adG : BitVec 64 := ((pushMem {} 1 memG).addrOf (gptr 0)).getD 0

/-- `g_arr + 16`'s address. -/
def adG16 : BitVec 64 := ((pushMem {} 1 memG).addrOf ((gptr 0).add 16)).getD 0

theorem sG_wf : sG.mem.Wf := globalsMem_wf _ _

theorem sIn_mem (f : FnId) : (sIn f).mem = pushMem {} f memG := by
  unfold sIn; rw [enterR_mem]; rfl

theorem sIn_wf (f : FnId) : (sIn f).mem.Wf := by
  rw [sIn_mem]; exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial)

theorem sIn_kept (f : FnId) : InCallKept f sG (sIn f) := by
  have hroot : rootsNeeded {} m5.f1 {} [] = false := by root_simp
  have hi := InCallR.enter {} f m5.f1 {} [] sG
  unfold sIn
  rw [enterR_of_unrooted sG hroot] at hi ⊢
  exact ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩

theorem sIn_addr1 : (sIn 1).mem.addrOf (gptr 0) = some adG := by
  rw [sIn_mem]; decide +kernel

theorem sIn_addr3 : (sIn 3).mem.addrOf (gptr 0) = some adG := by
  rw [sIn_mem]; decide +kernel

theorem sIn_addr16 : (sIn 1).mem.addrOf ((gptr 0).add 16) = some adG16 := by
  rw [sIn_mem]; decide +kernel

theorem adG_ne : adG ≠ 0 := by decide +kernel
theorem adG16_ne : adG16 ≠ 0 := by decide +kernel

/-! ## The library's local specifications at `sG` -/

/-- A global's address from the table. -/
example : Applies (ltripleL_const_global (w := Who.main) 0 (gptr 0) (fun s => s.addrs.globals[0]? = some (gptr 0))
    (fun _ h => h) emp (fun _ _ _ _ => False) DivPost.total) sG := by
  concrete_applies using sG_wf

/-- The arguments of `main`'s call of `sum` end nothing after it: the table's lift applies to its
`noundef nonnull` record (`triple_checkReturnedArgs_quiet`'s condition holds). -/
example : Arg.quiet ⟨.ptr 0, .const (.global 0), { noundef := true, nonnull := true }⟩ = true := rfl

/-- A `byval`, `dead_on_return` or `returned` record does end something: the lift does not apply. -/
example : Arg.quiet ⟨.ptr 0, .const (.global 0), { byval := some (.int 32) }⟩ = false := rfl
example : Arg.quiet ⟨.ptr 0, .const (.global 0), { deadOnReturn := true }⟩ = false := rfl
example : Arg.quiet ⟨.ptr 0, .const (.global 0), { returned := true }⟩ = false := rfl

/-- `byref`'s result `5` under its `range` and the site's `noundef`. -/
example : Applies (ltripleL_checkAttrsAll_int_val (w := Who.main) (pend := false) "call result"
    [{ noundef := true, range := some (2147483649, 2147483648) }, { noundef := true }] (5#32)
    (by decide) (fun _ => True) emp (fun _ _ _ _ => False) DivPost.total) sG := by
  concrete_applies using sG_wf

/-! ## `CallSite`'s block bodies at `sIn`, under any callee whose precondition holds there -/

theorem main_body_applies (A : St → Prop) (hF) (hA : A (sIn 1)) :
    Applies (main_body (w := Who.main) sG (gptr 0) adG A hF) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨⟨sIn_kept 1, rfl, sIn_addr1, adG_ne⟩, hA⟩, h⟩) (own_emp _)⟩

theorem ref_body_applies (A : St → Prop) (hF) (hA : A (sIn 1)) :
    Applies (ref_body (w := Who.main) (gptr 0) adG 5 (by decide) sG A hF) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨⟨sIn_kept 1, sIn_addr1, adG_ne,
    by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel⟩, hA⟩, h⟩) (own_emp _)⟩

theorem c1_body_applies (A : St → Prop) (hF) (hA : A (sIn 1)) :
    Applies (c1_body (w := Who.main) (gptr 0) adG 5 sG A hF) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨⟨sIn_kept 1, sIn_addr1, adG_ne⟩, hA⟩, h⟩) (own_emp _)⟩

theorem c2_body_applies (A : St → Prop) (hF) (hA : A (sIn 3)) :
    Applies (c2_body (w := Who.main) (gptr 0) adG 5 .unit sG A hF) (sIn 3) := fun _ _ =>
  ⟨sIn_wf 3, own_mono (fun _ h => ⟨⟨⟨⟨sIn_kept 3, sIn_addr3, adG_ne⟩,
    by rw [sIn_mem]; decide +kernel, by rw [sIn_mem]; decide +kernel⟩, hA⟩, h⟩) (own_emp _)⟩

theorem pass_body_applies (A : St → Prop) (hF) (hA : A (sIn 1)) :
    Applies (pass_body (w := Who.main) sG 5 (gptr 0) adG A hF) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨⟨sIn_kept 1, sIn_addr1, adG_ne⟩, hA⟩, h⟩) (own_emp _)⟩

/-! ## A proved callee: `tail_sum`'s `sum`

`gsum_call` is proved, not assumed: its precondition (`sum` not active, `g_arr + 16`'s block,
`Mem.Wf`) holds at `sIn 1`, so the call's local triple (`ltripleL_call_of_spec`), `gsum_local`
and `tail_body` at it apply there, at the result `0` the callee returns. -/

/-- The callee's precondition at `sIn 1`: only `tail_sum` (function `1`) is active. -/
theorem gsum_pre : 0 ∉ (sIn 1).active ∧ ((sIn 1).mem.meta? ((gptr 0).add 16).blk).isSome = true ∧
    (sIn 1).mem.Wf :=
  ⟨by decide +kernel, by rw [sIn_mem]; decide +kernel, sIn_wf 1⟩

theorem gsum_local_applies :
    Applies (gsum_local (w := Who.main) ((gptr 0).add 16) [] (sIn 1)) (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨rfl, gsum_pre.1, gsum_pre.2.1⟩, h⟩) (own_emp _)⟩

theorem call_of_spec_applies :
    Applies (ltripleL_call_of_spec (w := Who.main) (gsum_call ((gptr 0).add 16) []) (sIn 1) emp)
      (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨rfl, gsum_pre⟩, h⟩) (own_emp _)⟩

theorem tail_body_applies :
    Applies (tail_body (w := Who.main) sG (gptr 0) adG16 0 _ (gsum_call ((gptr 0).add 16)))
      (sIn 1) := fun _ _ =>
  ⟨sIn_wf 1, own_mono (fun _ h => ⟨⟨⟨sIn_kept 1, rfl, by rw [sIn_mem]; decide +kernel,
    sIn_addr16, adG16_ne⟩, gsum_pre⟩, h⟩) (own_emp _)⟩

/-! ## `Specs2`'s `phi` blocks at `sG` -/

theorem pick_no_body_applies (call : CallTarget → M Ret) :
    Applies (Specs2.pick_no_body (w := Who.main) .unit call) sG := fun _ _ =>
  ⟨sG_wf, own_mono (fun _ h => ⟨trivial, h⟩) (own_emp _)⟩

theorem pickP_no_body_applies (call : CallTarget → M Ret) :
    Applies (Specs2.pickP_no_body (w := Who.main) .unit call) sG := fun _ _ =>
  ⟨sG_wf, own_mono (fun _ h => ⟨trivial, h⟩) (own_emp _)⟩

end LLVM2Lean.Tests.IR.Own.Globals

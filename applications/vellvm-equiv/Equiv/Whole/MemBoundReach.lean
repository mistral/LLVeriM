import Equiv.Whole.BadLogGlobalsReach
import Equiv.Differences.D0048
import Equiv.Whole.UBFreeF4
import Equiv.Whole.RunHypF3Examples

/-!
# `D-0048.ll`: a `BadBound` position on Vellvm's run, the rule-6 witness of `MemBound4`

`differences/D-0048.ll` is `%p = alloca [2^47 x i8], align 1; ret i32 0`. It is in F4
(`inF4_d48f`, kernel). From `@main`'s real entry (`BadLogGlobalsReach.reach4_main0_entry`), the
entry position is a `Reach4` position whose head is that `alloca`. The `alloca` requests `2^47`
bytes, over the live-byte budget `BV = 2^21`, so it is `RunHypF3.BadBound` over `withLogG`
(`d48_reach_bad`). Hence `MemBound4` fails on a real program, at a position Vellvm's run reaches
(`not_memBound4_d48`), the same pattern as `IntrF4ConstRun.const_reach_bad`.

LLVM2Lean ends this program in `oom` (`D0048.runL_d48f`), Vellvm returns `0` (`D0048.obs_d48f`):
`MemBound4` is the premise that excludes it. Standard axioms only.
-/

namespace Equiv.Whole.MemBoundReach

open Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Sim Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (withLogG Reach4)
open Equiv.Differences.D0048 (d48fP d48fV d48fM lower_d48f)
set_option autoImplicit false

/-- **D-0048.ll is in F4**, by the kernel. -/
theorem inF4_d48f : Equiv.Fragment.InF4 d48fP := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_d48f : Equiv.Ops.MemInvInitF4.ModF4 (lower d48fP) d48fM where
  globals := by rw [lower_d48f]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_d48f]; decide +kernel
  nodup := by rw [lower_d48f]; decide +kernel
  noKernel := by decide +kernel

def d48Df : definition dtyp (cfg dtyp) := d48fV.m_definitions[0]!
def d48b0 : block dtyp := (blks (df_instrs d48Df))[0]!
set_option maxRecDepth 10000 in
theorem d48defs : d48fV.m_definitions = [d48Df] := by unfold d48Df d48fV; rfl

/-- The entry block's head is an `alloca` with no element count, of a type of `2^47` bytes. -/
theorem d48_code : ∃ id t anns md c, d48b0.blk_code = ((IId id, INSTR_Alloca t anns), md) :: c ∧
    Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none ∧
    ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat = 2 ^ 47 :=
  ⟨_, _, _, _, _, rfl, by decide +kernel, by decide +kernel⟩

/-- A request of `2^47` bytes is never within the budget (`BV = 2^21`). -/
theorem not_allocOk_2p47 (live al : Nat) (addr : Int) : ¬ AllocOk live (2 ^ 47) al addr := by
  intro h; have h2 := h.2.1
  have hB : BV = 2 ^ 21 := by decide +kernel
  rw [hB] at h2; omega

set_option maxRecDepth 100000 in
/-- **D-0048.ll reaches a `BadBound` position on Vellvm's run.** `@main`'s entry position, reached
from the real entry, has the `alloca [2^47 x i8]` at its head. -/
theorem d48_reach_bad : ∃ F x, Reach4 d48fP F x ∧ BadBound F (withLogG (lower d48fP) x) := by
  obtain ⟨id, t, anns, md, c, hcode, hne, hsz⟩ := d48_code
  obtain ⟨F, x, hR, hx, -, -⟩ := BadLogGlobalsReach.reach4_main0_entry d48fP d48fM d48Df d48b0
    modF4_d48f
    (by rw [lower_d48f]; decide +kernel) (by rw [lower_d48f]; decide +kernel)
    (by rw [lower_d48f]; decide +kernel) (by rw [lower_d48f]; decide +kernel)
    (by rw [lower_d48f, d48defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold d48Df d48fV; rfl) (by unfold d48Df d48fV; rfl)
    (by unfold d48b0 d48Df d48fV; rfl)
  refine ⟨F, x, hR, id, t, anns, md, c, 1, hx.trans hcode, ?_, ?_⟩
  · show AllocaCount F anns x.st 1
    unfold AllocaCount; rw [hne]
  · show ¬ AllocOk _ _ _ _
    rw [hsz]; exact not_allocOk_2p47 _ _ _

/-- **Mutation** (rule 6): `D-0048.ll`, a real F4 program, violates `MemBound4`. -/
theorem not_memBound4_d48 : ¬ UBFreeF4.MemBound4 d48fP := fun h =>
  let ⟨F, x, hR, hB⟩ := d48_reach_bad
  h F x hR hB

end Equiv.Whole.MemBoundReach

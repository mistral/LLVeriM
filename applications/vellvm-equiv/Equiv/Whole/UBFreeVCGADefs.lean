import Equiv.Whole.UBFreeVC
import Equiv.Whole.ExamplesRunF4

/-!
# `global_array.ll`'s shared definitions

The interface between the two halves of `vc_global_array`: the `initModule` triple
(`UBFreeVCGlobalInit`) ends in `GAInit`; the call triple (`UBFreeVCGlobalArray`) starts
from it. The module has one global, `@a = global [3 x i32] [10, 20, 30]`
(global `0`, `align 4`, 12 bytes, writable), no declaration and one function, `@main`.
-/

namespace Equiv.Whole.UBFreeVC.GA

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-- `global_array.ll`'s module. -/
abbrev gaM : Module := ExamplesRunF4.F4_global_arrayM
/-- Its global `@a : [3 x i32]`. -/
abbrev g0 : Global := gaM.globals[0]!
/-- Where `initModule` places it: block `1`, offset `0`. -/
abbrev p1 : Ptr := ⟨1, 0, []⟩
/-- The initialiser's value. -/
abbrev V0 : Val := .agg [.int 32 (.val 10#32), .int 32 (.val 20#32), .int 32 (.val 30#32)]
/-- The global's 12 bytes, as `Mem.initGlobal` writes them. -/
abbrev bytes0 : List Byte := encodeInit g0.ty V0 12

/-- **The state after `initModule gaM`**: the global's block (block `1`: 12 bytes, align 4, a
writable global, alive, not hidden, at a nonzero address) holding `bytes0`, the address table,
nothing active, no root, and a well-formed memory. -/
def GAInit (s : St) : Prop :=
  (∃ k, s.mem.meta? 1 = some k ∧ k.size = 12 ∧ k.align = 4 ∧ k.kind = .global ∧
      k.live = .alive ∧ k.hidden = false ∧ k.addr ≠ 0) ∧
    s.mem.contents = Mem.writeList ∅ 1 0 bytes0 ∧ s.active = [] ∧ s.acts = [] ∧
    0 < s.nextAct ∧ s.addrs.globals = #[p1] ∧ s.tagged = false ∧ s.mem.Wf

/-! Named accessors for `GAInit`'s conjuncts, so users do not depend on their position. -/
namespace GAInit
variable {s : St} (h : GAInit s)
include h

theorem block : ∃ k, s.mem.meta? 1 = some k ∧ k.size = 12 ∧ k.align = 4 ∧ k.kind = .global ∧
    k.live = .alive ∧ k.hidden = false ∧ k.addr ≠ 0 := h.1
theorem contents : s.mem.contents = Mem.writeList ∅ 1 0 bytes0 := h.2.1
theorem active : s.active = [] := h.2.2.1
theorem acts : s.acts = [] := h.2.2.2.1
theorem nextAct_pos : 0 < s.nextAct := h.2.2.2.2.1
theorem globals : s.addrs.globals = #[p1] := h.2.2.2.2.2.1
theorem tagged : s.tagged = false := h.2.2.2.2.2.2.1
theorem wf : s.mem.Wf := h.2.2.2.2.2.2.2

end GAInit

end Equiv.Whole.UBFreeVC.GA

import Equiv.Whole.UBFreeF4ConverseExact

/-!
# The call push / return pop leaf of `Exact3`

`UBFreeF4ConverseExact.exact_frame` moves `Exact3 = LogExact ∧ ConstExact ∧ HeapAlivePos` across a
step that keeps the log and the globals, from `FixedFwd` and `HeapAliveBack`. This file gives those
facts for the frame push of a call and the frame pop of a return, and instantiates `exact_frame` at
the run machine's call and return steps:
* **(a) push.** `MetaKept`, or any step that keeps every block record (`fixedFwd_of_metaKept`,
  `heapAliveBack_of_meta`); `pushFrame`, `pushMem` and `enterSt` keep them all (`meta?_enterSt`).
* **(b) pop.** `FixedKept` is `FixedFwd` (`fixedFwd_of_fixedKept`); `popFrame` only marks the top
  frame's blocks `dead` (`Mem.meta?_popFrame`), so an `alive` block after it was `alive` before,
  with the same record (`heapAliveBack_popFrame`).
* **(c) steps.** A `VStep4` that changes the depth of the caller stack is a `VStep.call` or a
  `VStep.ret` (a `LibCallStep` keeps the callers), which keep the log (`vstep4_log_call`,
  `vstep4_log_ret`); every `VStep4` keeps the global environment. So `exact_step_call` (the
  callee's entry state `enterSt`) and `exact_step_ret` (LLVM2Lean's `popFrame`) are `exact_frame`.
-/

namespace Equiv.Whole.UBFreeF4Converse4
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (FTab VPos)
open LLVM2Lean.IR (Mem St Who)

set_option autoImplicit false

/-! ## (a) the push -/

/-- A step that keeps every block record (`RelF3.MetaKept`'s first half) keeps the fixed
fields. -/
theorem fixedFwd_of_meta {mem mem' : Mem} (h : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) :
    FixedFwd mem mem' := fun b k hk => ⟨k, h b k hk, rfl⟩

theorem fixedFwd_of_metaKept {mem mem' : Mem} (h : Equiv.Whole.RelF3.MetaKept mem mem') :
    FixedFwd mem mem' := fixedFwd_of_meta h.1

/-- A step whose new memory has no other block record than the old one's (`pushFrame`, `enterSt`)
adds no alive heap block. -/
theorem heapAliveBack_of_meta {mem mem' : Mem} (h : ∀ b k, mem'.meta? b = some k → mem.meta? b = some k) :
    HeapAliveBack mem mem' := fun b k' _ hk' _ hl => ⟨k', h b k' hk', rfl, hl⟩

/-- `enterSt` (the callee's frame push, `Spec/Call.lean:81`) keeps every block record. -/
theorem meta?_enterSt [Who] (cfg : LLVM2Lean.IR.SemCfg) (g : LLVM2Lean.IR.FnId) (a : LLVM2Lean.IR.FnAttrs)
    (s : St) (b : LLVM2Lean.IR.BlockId) :
    (LLVM2Lean.IR.enterSt cfg g a s).mem.meta? b = s.mem.meta? b := by
  simp [LLVM2Lean.IR.enterSt, LLVM2Lean.IR.pushMem, Mem.pushFrame, LLVM2Lean.IR.StG.setMem, Mem.meta?]

theorem fixedFwd_enterSt [Who] (cfg : LLVM2Lean.IR.SemCfg) (g : LLVM2Lean.IR.FnId)
    (a : LLVM2Lean.IR.FnAttrs) (s : St) : FixedFwd s.mem (LLVM2Lean.IR.enterSt cfg g a s).mem :=
  fixedFwd_of_meta fun b k hk => by rw [meta?_enterSt]; exact hk

theorem heapAliveBack_enterSt [Who] (cfg : LLVM2Lean.IR.SemCfg) (g : LLVM2Lean.IR.FnId)
    (a : LLVM2Lean.IR.FnAttrs) (s : St) : HeapAliveBack s.mem (LLVM2Lean.IR.enterSt cfg g a s).mem :=
  heapAliveBack_of_meta fun b k hk => by rw [meta?_enterSt] at hk; exact hk

theorem fixedFwd_pushFrame (mem : Mem) : FixedFwd mem mem.pushFrame :=
  fixedFwd_of_meta fun b k hk => by rw [LLVM2Lean.IR.Mem.meta?_pushFrame]; exact hk

theorem heapAliveBack_pushFrame (mem : Mem) : HeapAliveBack mem mem.pushFrame :=
  heapAliveBack_of_meta fun b k hk => by rw [LLVM2Lean.IR.Mem.meta?_pushFrame] at hk; exact hk

/-! ## (b) the pop -/

/-- `GlueF3.FixedKept` is `FixedFwd` (same body). -/
theorem fixedFwd_of_fixedKept {mem mem' : Mem} (h : Equiv.Whole.GlueF3.FixedKept mem mem') :
    FixedFwd mem mem' := h

theorem fixedFwd_popFrame {mem mem' : Mem} (hp : mem.popFrame = .ok mem') : FixedFwd mem mem' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  exact Equiv.Whole.GlueF3.FixedKept.pop (Equiv.Whole.GlueF3.FixedKept.refl mem) hf hp

/-- **`popFrame` adds no alive heap block**: it marks the top frame's blocks `dead` and keeps every
other record (`Mem.meta?_popFrame`). -/
theorem heapAliveBack_popFrame {mem mem' : Mem} (hp : mem.popFrame = .ok mem') :
    HeapAliveBack mem mem' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hp
  intro b k' fam hk' _ hl
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hp] at hk'
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hk'
  by_cases hb : b ∈ fr.blks
  · simp [hb] at hl
  · simp only [hb, ite_false] at hl ⊢
    exact ⟨k, hk, rfl, hl⟩

/-! ## (c) the call and return steps -/

open Equiv.Whole.RunHypF3 (VStep)

/-- A `VStep` that pushes a caller is a `call`, which keeps the log. -/
theorem vstep_log_call {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp} {F : FTab}
    {x y : VPos} (h : VStep q F x y) (hc : y.callers.length = x.callers.length + 1) :
    y.log = x.log := by
  cases h <;> simp_all

/-- A `VStep` that pops a caller is a `ret`, which keeps the log. -/
theorem vstep_log_ret {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp} {F : FTab}
    {x y : VPos} (h : VStep q F x y) (hc : y.callers.length + 1 = x.callers.length) :
    y.log = x.log := by
  cases h <;> simp_all

/-- A library call step keeps the callers. -/
theorem libCallStep_callers {F : FTab} {x y : VPos} (h : Equiv.Whole.GlueF4.LibCallStep F x y) :
    y.callers = x.callers := by
  cases h <;> rfl

theorem vstep4_log_call {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp} {F : FTab}
    {x y : VPos} (h : Equiv.Whole.GlueF4.VStep4 q F x y)
    (hc : y.callers.length = x.callers.length + 1) : y.log = x.log := by
  rcases h.1 with ⟨h', -⟩ | ⟨h', -⟩
  · exact vstep_log_call h' hc
  · rw [libCallStep_callers h'] at hc; omega

theorem vstep4_log_ret {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp} {F : FTab}
    {x y : VPos} (h : Equiv.Whole.GlueF4.VStep4 q F x y)
    (hc : y.callers.length + 1 = x.callers.length) : y.log = x.log := by
  rcases h.1 with ⟨h', -⟩ | ⟨h', -⟩
  · exact vstep_log_ret h' hc
  · rw [libCallStep_callers h'] at hc; omega

/-- **`Exact3` across a call's push**, for any step of LLVM2Lean's memory that keeps every block
record (`MetaKept`'s first half, and no new one): the run machine's call step keeps the log and the
globals. -/
theorem exact_step_call_meta (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) {F : FTab}
    {μ μ' : MemMap} {x x1 : VPos} {mem mem' : Mem}
    (hS : Equiv.Whole.GlueF4.VStep4 q F x x1) (hc : x1.callers.length = x.callers.length + 1)
    (hle : μ.Le μ') (hm : ∀ b, mem'.meta? b = mem.meta? b) :
    Exact3 q μ x mem → Exact3 q μ' x1 mem' :=
  exact_frame q hle (fixedFwd_of_meta fun b k hk => by rw [hm]; exact hk)
    (heapAliveBack_of_meta fun b k hk => by rw [hm] at hk; exact hk)
    (vstep4_log_call hS hc) hS.2

/-- **`Exact3` at a callee's entry** (`R_F4_callee_entry`'s memory, `enterSt`). -/
theorem exact_step_call [Who] (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) {F : FTab}
    {μ μ' : MemMap} {x x1 : VPos} (cfg : LLVM2Lean.IR.SemCfg) (g : LLVM2Lean.IR.FnId)
    (a : LLVM2Lean.IR.FnAttrs) (s : St)
    (hS : Equiv.Whole.GlueF4.VStep4 q F x x1) (hc : x1.callers.length = x.callers.length + 1)
    (hle : μ.Le μ') :
    Exact3 q μ x s.mem → Exact3 q μ' x1 (LLVM2Lean.IR.enterSt cfg g a s).mem :=
  exact_step_call_meta q hS hc hle (meta?_enterSt cfg g a s)

/-- **`Exact3` across a return's pop**: from the callee's returning position `y` and LLVM2Lean's
memory before the pop to the caller's position `x2` after `VStep.ret` and the memory after
`popFrame`. -/
theorem exact_step_ret (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) {F : FTab}
    {μ μ' : MemMap} {y x2 : VPos} {mem mem' : Mem}
    (hS : Equiv.Whole.GlueF4.VStep4 q F y x2) (hc : x2.callers.length + 1 = y.callers.length)
    (hle : μ.Le μ') (hp : mem.popFrame = .ok mem') :
    Exact3 q μ y mem → Exact3 q μ' x2 mem' :=
  exact_frame q hle (fixedFwd_popFrame hp) (heapAliveBack_popFrame hp) (vstep4_log_ret hS hc) hS.2

end Equiv.Whole.UBFreeF4Converse4

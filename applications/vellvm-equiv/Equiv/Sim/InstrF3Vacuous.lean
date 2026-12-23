import Equiv.Sim.InstrF3

/-!
# `ExcusedRest`: the D-0008 and D-0041 disjuncts are vacuous in F3

The discharge table of `InstrF3` (`ExcusedRest`) lists the D-0008 disjunct of `BlockExcused` (a
write to a read-only block) and the D-0041 one (the block is a function's) as kind (b), vacuous.
Every pointer an F3 access goes through is, by `LocalsLive` (`addr_opd3`), poison, `null` (empty
provenance) or a live stack pointer (`LiveStackPtr`). `AccessExcused` names an allocation's pointer
`(addr, some [aid])`, so poison and `null` give no excuse at all. For a live stack pointer,
`LiveStackPtr` fixes the block of `aid` (`μ.ι` and `meta?` are functions) and its kind is `.stack`.
LLVM2Lean's `BlockMeta.readOnly` is `kind == .const || kind == .func`, so that block is neither
read-only nor a function's.

* `liveStack_block`: a live stack pointer's block is the one `AccessExcused` names, of kind `.stack`.
* `accessExcused_stack`: an excused access through an F3 address operand's value (a live stack
  pointer or `null`) is at a stack block, so it is neither D-0008 nor D-0041
  (`accessExcused_not_ro`, `accessExcused_not_func`).
* `accessExcused_opd3`: the same at `addr_opd3`'s three cases, poison included, as
  `excused_rest_here` meets them.

The only premises are the `LocalsLive` facts `addr_opd3` gives; no `RunHypF3` conjunct is needed.
-/

namespace Equiv.Sim.InstrF3

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (MemMap)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- A stack block is neither read-only nor a function's (`BlockMeta.readOnly`). -/
theorem stack_not_ro {k : LLVM2Lean.IR.BlockMeta} (hs : k.kind = .stack) :
    k.readOnly = false ∧ k.kind ≠ .func := by
  refine ⟨?_, by rw [hs]; decide⟩
  simp only [LLVM2Lean.IR.BlockMeta.readOnly, hs]; decide

/-- **A live stack pointer's block** is the block `AccessExcused` reads at that pointer: the block
of `aid` under `μ.ι`, whose record has kind `.stack`. -/
theorem liveStack_block {μ : MemMap} {m : LLVM2Lean.IR.Mem} {addr addr' : Z} {aid aid' : N}
    (h : LiveStackPtr μ m (addr, some [aid])) {b : LLVM2Lean.IR.BlockId} {base : Z}
    {k : LLVM2Lean.IR.BlockMeta}
    (hpe : Equiv.Ops.vptr (addr, some [aid]) = Equiv.Ops.vptr (addr', some [aid']))
    (hb : μ.ι.blockOf aid' = some (b, base)) (hk : m.meta? b = some k) : k.kind = .stack := by
  obtain ⟨a0, aid0, b0, base0, k0, hp, hb0, hk0, hs, -⟩ := h
  simp only [Equiv.Ops.vptr] at hpe
  injection hpe with hpe; injection hpe with hpe
  obtain ⟨-, h2⟩ := Prod.mk.inj hpe
  injection h2 with h2; injection h2 with h2; subst h2
  obtain ⟨-, h3⟩ := Prod.mk.inj hp
  injection h3 with h3; injection h3 with h3; subst h3
  rw [hb0] at hb; cases hb
  rw [hk0] at hk; cases hk
  exact hs

/-- **An excused access through a live stack pointer or `null`** is at a stack block of the
allocation `aid` (and `null`, with empty provenance, is never excused): the D-0008 and D-0041
disjuncts of `BlockExcused` do not hold there. -/
theorem accessExcused_stack {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    {n al : Nat} {w : Bool} (hp : LiveStackPtr μ m p ∨ p.2 = some [])
    (h : AccessExcused μ m (Equiv.Ops.vptr p) n al w) :
    ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
      p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      k.kind = .stack ∧ BlockExcused μ aid k (addr.toInt - base.toInt) n al w := by
  obtain ⟨addr, aid, b, base, k, hpe, hb, hk, hx⟩ := h
  have hpq : p = (addr, some [aid]) := by
    simpa [Equiv.Ops.vptr] using hpe
  subst hpq
  rcases hp with hl | h0
  · exact ⟨addr, aid, b, base, k, rfl, hb, hk, liveStack_block hl rfl hb hk, hx⟩
  · simp at h0

/-- D-0008 is vacuous at an F3 address: no write to a read-only block. -/
theorem accessExcused_not_ro {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    {n al : Nat} {w : Bool} (hp : LiveStackPtr μ m p ∨ p.2 = some [])
    (h : AccessExcused μ m (Equiv.Ops.vptr p) n al w) :
    ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
      p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      k.readOnly = false ∧ BlockExcused μ aid k (addr.toInt - base.toInt) n al w := by
  obtain ⟨addr, aid, b, base, k, h1, h2, h3, hs, h5⟩ := accessExcused_stack hp h
  exact ⟨addr, aid, b, base, k, h1, h2, h3, (stack_not_ro hs).1, h5⟩

/-- D-0041 is vacuous at an F3 address: the block is not a function's. -/
theorem accessExcused_not_func {μ : MemMap} {m : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    {n al : Nat} {w : Bool} (hp : LiveStackPtr μ m p ∨ p.2 = some [])
    (h : AccessExcused μ m (Equiv.Ops.vptr p) n al w) :
    ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
      p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      k.kind ≠ .func ∧ BlockExcused μ aid k (addr.toInt - base.toInt) n al w := by
  obtain ⟨addr, aid, b, base, k, h1, h2, h3, hs, h5⟩ := accessExcused_stack hp h
  exact ⟨addr, aid, b, base, k, h1, h2, h3, (stack_not_ro hs).2, h5⟩

/-- **At `addr_opd3`'s three cases** (poison, `null`, a live stack pointer), an excused access is at
a stack block: neither read-only (D-0008) nor a function's (D-0041). This is the form
`excused_rest_here` meets. -/
theorem accessExcused_opd3 {μ : MemMap} {m : LLVM2Lean.IR.Mem} {a : dvalue} {n al : Nat} {w : Bool}
    (ha : a = .DVALUE_Base .DVALUE_Poison ∨ (∃ addr : Z, a = Equiv.Ops.vptr (addr, some [])) ∨
      ∃ (addr : Z) (aid : N), a = Equiv.Ops.vptr (addr, some [aid]) ∧
        LiveStackPtr μ m (addr, some [aid]))
    (h : AccessExcused μ m a n al w) :
    ∃ (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
      μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
      k.readOnly = false ∧ k.kind ≠ .func := by
  rcases ha with rfl | ⟨addr, rfl⟩ | ⟨addr, aid, rfl, hl⟩
  · obtain ⟨_, _, _, _, _, he, -⟩ := h; simp [Equiv.Ops.vptr] at he
  · obtain ⟨_, _, b, base, k, h1, h2, h3, hs, -⟩ := accessExcused_stack (.inr rfl) h
    simp at h1
  · obtain ⟨_, aid', b, base, k, -, h2, h3, hs, -⟩ := accessExcused_stack (.inl hl) h
    exact ⟨aid', b, base, k, h2, h3, stack_not_ro hs⟩

end Equiv.Sim.InstrF3

namespace Equiv.Sim.InstrF3.VacuousExamples

/-- Mutation: the stack kind is what excludes D-0008 and D-0041. At a constant block the D-0008
disjunct holds (`ExcusedExamples.d0008`) and `stack_not_ro`'s conclusion fails. -/
example : ¬ ((({ size := 4, align := 4, addr := 4096, kind := .const, live := .alive } :
    LLVM2Lean.IR.BlockMeta)).readOnly = false) := by decide
/-- … and at a function's block the D-0041 disjunct's kind holds. -/
example : ¬ ((({ size := 0, align := 4, addr := 4096, kind := .func, live := .alive } :
    LLVM2Lean.IR.BlockMeta)).kind ≠ .func) := by decide
/-- Instance: the stack block of `ExcusedExamples.kA` meets `stack_not_ro`. -/
example : (({ size := 4, align := 4, addr := 4096, kind := .stack, live := .alive } :
    LLVM2Lean.IR.BlockMeta)).readOnly = false := (stack_not_ro rfl).1

end Equiv.Sim.InstrF3.VacuousExamples

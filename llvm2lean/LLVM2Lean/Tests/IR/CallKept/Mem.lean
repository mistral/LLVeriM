import LLVM2Lean.Tests.IR.CallKept.Main

/-!
# Tests for `LLVM2Lean.IR.CallKept.Mem`

* **The lemmas in use.** A call's own frame, pushed, kept by its body and popped, gives `CallKept`
  from before the push (`fnKept_pushFrameB`, `FnKept.callKept`, `callKept_popFrame`); a heap
  block's life and an `alloca` then a `stacksave` in a running frame compose their lemmas.
* **On runs.** `malloc`, `memset` and `free` of a heap block keep `CallKept`'s clauses as a `Bool`
  (`keptB`), and so does the environment's escape of a block; an `alloca` in a pushed frame keeps
  `FnKept`'s (`fnKeptB`) and breaks `CallKept`'s (it registers the block in the frame).
-/

namespace LLVM2Lean.Tests.IR.CallKept.Mem

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept
open LLVM2Lean.Tests.IR.CallKept (keptB fnKeptB)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The lemmas in use -/

/-- A call's own frame: pushed, kept by the body, popped. -/
example {g : Glob} {cfg : SemCfg} {f : Nat} {m₀ m₁ m₂ m₃ : Mem} (h₀ : CallKept g (globOf m₀))
    (h₁ : m₀.pushFrameB cfg f = .ok m₁) (hk : CallKept (globOf m₁) (globOf m₂))
    (h₃ : m₂.popFrame = .ok m₃) : CallKept g (globOf m₃) :=
  callKept_popFrame ((fnKept_pushFrameB h₀ h₁).callKept hk) h₃

/-- A heap block: `malloc`, `memset`, `free`. -/
example {mm m₁ m₂ m₃ : Mem} {fam : Fam} {size align c n : Nat} {ok : Bool} {p : Ptr} {v : PVal 8}
    (h₁ : mm.malloc fam size align ok c = .ok (p, m₁)) (h₂ : m₁.memset (.val p) v n = .ok m₂)
    (h₃ : m₂.free fam (.val p) = .ok m₃) : CallKept (globOf mm) (globOf m₃) :=
  ((callKept_malloc h₁).trans (callKept_memset h₂)).trans (callKept_free h₃)

/-- An `alloca` (its charge, then its placement), then a `stacksave`, in a running frame. -/
example {g : Glob} {B : Option Nat} {mm m₀ m₁ m₂ : Mem} {sd : Bool} {n size align c c' : Nat}
    {p q : Ptr} (h : FnKept g (globOf mm)) (h₀ : mm.charge B n = .ok m₀)
    (h₁ : m₀.alloca size align sd c = .ok (p, m₁)) (h₂ : m₁.stacksave c' = .ok (q, m₂)) :
    FnKept g (globOf m₂) :=
  fnKept_stacksave (fnKept_alloca (fnKept_charge h h₀) h₁) h₂

/-! ## On runs -/

-- A heap block's life keeps `CallKept` at each step.
#guard match Mem.empty.malloc .malloc 8 8 true 0 with
  | .ok (p, m₁) =>
    match m₁.memset (.val p) (.val 7) 8 with
    | .ok m₂ =>
      match m₂.free .malloc (.val p) with
      | .ok m₃ =>
        keptB (globOf Mem.empty) (globOf m₁) && keptB (globOf m₁) (globOf m₂) &&
          keptB (globOf m₂) (globOf m₃) && keptB (globOf m₂) (globOf (m₂.escape p.blk))
      | .error _ => false
    | .error _ => false
  | .error _ => false

-- An `alloca` in a pushed frame keeps `FnKept` from before the push, not `CallKept` from after it.
#guard
  let mm := Mem.empty.pushFrame
  match mm.pushFrame.alloca 8 8 false 0 with
  | .ok (_, m₁) => fnKeptB (globOf mm) (globOf m₁) && !keptB (globOf mm.pushFrame) (globOf m₁)
  | .error _ => false

end LLVM2Lean.Tests.IR.CallKept.Mem

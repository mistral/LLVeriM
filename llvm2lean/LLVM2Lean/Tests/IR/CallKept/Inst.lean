import LLVM2Lean.IR.CallKept.Inst
import LLVM2Lean.Tests.IR.CallKept.Main
import LLVM2Lean.IR.Sem.Harness

/-!
# Tests for `LLVM2Lean.IR.CallKept.Inst`

* **The lemmas in use.** An instruction as the frame step runs it, its effect check then
  `Inst.exec` on the check's mask, keeps `CallKept`, hence a call's postcondition (`Post`) and a
  running frame's assertion (`FnKept`).
* **On a run.** After an `alloca`, a `store`, a `load`, a `ptrtoint` (which marks the block
  escaped), a `freeze`, a `gep` and an `icmp` keep `CallKept`'s clauses as a `Bool` (`keptB`):
  the global part does move (the block is escaped), within `CallKept`; and so does a load under
  an activation with `memory(write)`, whose effect check masks the bytes not yet written.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Inst

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.IR.Harness
open LLVM2Lean.Tests.IR.CallKept (keptB)
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The lemmas in use -/

/-- An instruction as the frame step runs it: its effect check, then `Inst.exec` with the mask. -/
example (ρ : Env) (i : Inst) (fp : FpCfg) :
    Keeps (checkInstEffect ρ i >>= fun r => i.exec ρ r.1 fp) :=
  (checkInstEffect_keeps ρ i).bind fun r => inst_exec_keeps ρ i r.1 fp {} .x86

example (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (g : Glob) :
    KT (Post g) (i.exec ρ ur fp) (fun _ => Post g) :=
  (inst_exec_keeps ρ i ur fp {} .x86).post g

example (ρ : Env) (i : Inst) (g : Glob) :
    KT (fun s => FnKept g (globOf s.mem)) (checkInstEffect ρ i)
      (fun _ s => FnKept g (globOf s.mem)) :=
  (checkInstEffect_keeps ρ i).fnKept g

/-! ## On a run -/

/-- An `alloca` (block `1`), then the activations `acts`, then `insts` run as the frame step runs
them, in the environment `[ptr]`: whether `keptB` holds from after the `alloca` to the end, the
block's `escaped` flag at the end, and the values the instructions return. -/
def keptAfter (insts : List Inst) (acts : List Act := []) : Option (Bool × Bool × List Val) :=
  value? (do
    let p ← allocaStep {} #[] false false (.int 32) 64 (.const (.int 64 1)) 0
    let ρ : Env := #[p]
    modify (·.setActs acts)
    let s₀ ← get
    let mut vs := []
    for i in insts do
      let (ur, pz) ← checkInstEffect ρ i
      vs := vs ++ [← i.exec ρ ur]
      poisonInits pz
    let s ← get
    return (keptB (globOf s₀.mem) (globOf s.mem), s.mem.blocks[1]?.map (·.escaped) == some true,
      vs))

/-- `keptAfter`'s first two answers, without activations. -/
def keptEscaped (insts : List Inst) : Option (Bool × Bool) :=
  (keptAfter insts).map fun r => (r.1, r.2.1)

-- A `store`, a `load`, a `ptrtoint`, a `freeze`, a `gep` and an `icmp`: `CallKept` holds, and
-- the block has escaped.
#guard keptEscaped [
    .store (.int 32) (.const (.int 32 7)) (.loc 0) 0 false,
    .load (.int 32) (.loc 0) 0 false,
    .cast .ptrtoint {} .ptr (.int 64) (.loc 0),
    .freeze (.int 32) (.const (.poison (.int 32))),
    .gep {} (.int 8) (.loc 0) [(64, .const (.int 64 2))],
    .icmp .eq false .ptr (.loc 0) (.loc 0)] == some (true, true)

-- Without the `ptrtoint`, the block stays unescaped.
#guard keptEscaped [.store (.int 32) (.const (.int 32 7)) (.loc 0) 0 false,
    .load (.int 32) (.loc 0) 0 false] == some (true, false)

-- Under an activation with `memory(write)` entered after the `alloca`, a load of bytes it has
-- not written reads them as poison (the effect check's mask): `CallKept` holds.
#guard keptAfter [.store (.int 8) (.const (.int 8 7)) (.loc 0) 0 false,
    .load (.int 32) (.loc 0) 0 false] [{ mem := .write, mark := 2 }] ==
  some (true, false, [.unit, .int 32 .poison])

end LLVM2Lean.Tests.IR.CallKept.Inst

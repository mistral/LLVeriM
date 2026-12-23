import LLVM2Lean.IR.CallKept.Layer
import LLVM2Lean.Tests.IR.CallKept.Owned

/-!
# Tests for `LLVM2Lean.IR.CallKept.Layer`

* **The theorems, instantiated**: a resumption is its layer view where `ResumeOK` holds
  (`resume_eq_layer`), every call runs through the layer from `OwnedLt` (`Module.call_eq_layer`),
  and the reference run is the layer's with no hypothesis (`runAt_eq_layer`).
* **On a run.** The layer's run (`runL`) of the module of `LLVM2Lean/Tests/IR/CallKept/Owned.lean` (`alloca`,
  a `byval` copy, `stacksave`/`stackrestore`, a `tail` call) agrees with `runAt`: the same result
  and the same final block count, frames and `used`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.Tests.IR.CallKept.Layer

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst LLVM2Lean.IR.CallKept LLVM2Lean.Frontend
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-! ## The theorems -/

/-- A defined function's resumption, where its `byval` arguments are owned by no frame. -/
example (cfg : SemCfg) (m : Module) (fr : FnFrame) (r : Ret) {o : Orc} {s : St}
    (h : CopiesOK fr.site.args fr.callArgs (globOf s.mem)) :
    ((sem cfg m).resume (.fn fr) r).run o s = ((semL cfg m).resume (.fn fr) r).run o s :=
  resume_eq_layer cfg m (.fn fr) r h

/-- **Every call runs through the layer**, from `OwnedLt`. -/
example (cfg : SemCfg) (m : Module) (c : CallTarget) :
    RunEqOn (fun s => OwnedLt (globOf s.mem)) (Module.call cfg m c) (callBig (semL cfg m) c) :=
  Module.call_eq_layer cfg m c

/-- **The reference run is the layer's**, with no hypothesis. -/
example (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc) :
    runAt cfg m f args o = (runL cfg m f args).run o St.init :=
  runAt_eq_layer cfg m f args o

/-! ## On a run -/

/-- The reference run and the layer's (`runL`) at every choice `0`: both results, and whether the
final global parts have the same blocks count, frames and `used`. -/
def runBoth (src fname : String) : Option (Except Outcome Ret × Except Outcome Ret × Bool) :=
  match elaborateText src with
  | .error _ => none
  | .ok m =>
    match m.funcs.findIdx? (·.name == fname) with
    | none => none
    | some f =>
      match runAt {} m f [] Orc.zero, (runL {} m f []).run Orc.zero St.init with
      | .ret _ (r, s), .ret _ (r', s') =>
        let g := globOf s.mem
        let g' := globOf s'.mem
        some (r, r', g.blocks.size == g'.blocks.size && g.frames == g'.frames && g.used == g'.used)
      | _, _ => none

-- `runAt_eq_layer` on the module: the layer's run returns `15` too, in the same global part.
#guard match runBoth Owned.src "f" with
  | some (.ok (.ret (.int 32 (.val x))), .ok (.ret (.int 32 (.val y))), true) =>
    x.toNat == 15 && y.toNat == 15
  | _ => false

end LLVM2Lean.Tests.IR.CallKept.Layer

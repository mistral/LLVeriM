import Equiv.Ops.EncodeInitPtr
import Equiv.Corr.ExamplesF4

/-!
# Rule 6 for `EncodeInitPtr` on real `initModule` runs

The `initGlobal_*` theorems take `initGlobal … = .ok m'`, so here are
instances where that hypothesis comes from a real set-up run of a corpus module, evaluated in the
kernel (`Exec.callSetup`, i.e. `initModule`, at `Orc.zero` from `St.init`). LLVM2Lean's
`Mem.initGlobal` is at `LLVM2Lean/IR/Memory/Mem.lean` in the vendored pin.

* **Instance (null)** `slot_initGlobal`: `differences/D-0030.ll`'s `@slot = global ptr null` is block
  1. Running the set-up with every initialiser removed (`d30Pre`) and then `initGlobal 1 ptr null`
  gives exactly the memory after the real set-up of `D-0030.ll`. So `initGlobal_null` applies
  (`slot_frags`): `@slot`'s eight bytes after `initModule` are `Ptr.null.frags 0`, all `.frag` cells.
* **Mutation** `not_initGlobal_small`: in `@s = global i32 0` (a 4-byte block) a pointer
  initialiser fails, so `initGlobal_ptr_val_eq`'s `8 ≤ k.size` is not vacuous.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.EncodeInitPtrExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops.EncodeInitPtr

/-- `differences/D-0030.ll`, whose only global is `@slot = global ptr null`. -/
def d30M : Module := ll_file% "differences/D-0030.ll"

/-- The same module with every initialiser removed. -/
def d30Pre : Module := { d30M with globals := d30M.globals.map fun g => { g with init := none } }

/-- A module with a 4-byte global. -/
def smallM : Module := ll_text% "@s = global i32 0
define i32 @main() {
  ret i32 0
}"

/-- LLVM2Lean's state after the set-up of `m` (`initModule`, then the call target) at `Orc.zero`. -/
def setupSt (m : Module) : St :=
  match ((Exec.callSetup m (0 : Nat) []).run Orc.zero St.init : T Event _) with
  | .ret _ (.ok _, s) => s
  | _ => St.init

/-- `@slot` is block 1, at offset 0, with initialiser `null` of type `ptr`. -/
theorem slot_global : (setupSt d30M).addrs.globals = #[⟨1, 0, []⟩] ∧
    d30M.globals.map (fun g => (g.ty, g.init)) = #[(.ptr 0, some (.null 0))] := by
  decide +kernel

/-- **Instance**: the real set-up's memory is `initGlobal 1 ptr null` of the set-up without
initialisers. -/
theorem slot_initGlobal :
    (setupSt d30Pre).mem.initGlobal 1 (.ptr 0) (.ptr (.val Ptr.null)) = .ok (setupSt d30M).mem := by
  decide +kernel

/-- `initGlobal_null` at that run: `@slot`'s eight bytes are `null`'s fragments. -/
theorem slot_frags : (setupSt d30M).mem.readBytes 1 0 8 = Ptr.null.frags 0 :=
  initGlobal_null slot_initGlobal

/-- Per offset (`initGlobal_ptr_val_byteAt`): each is a `.frag` cell of `null`. -/
theorem slot_byteAt (i : Fin 8) : (setupSt d30M).mem.byteAt 1 i = Byte.frag Ptr.null i 0 :=
  initGlobal_ptr_val_byteAt slot_initGlobal i

/-- **Mutation**: a pointer initialiser in a 4-byte block fails. -/
theorem not_initGlobal_small :
    ((setupSt smallM).mem.initGlobal 1 (.ptr 0) (.ptr (.val Ptr.null))).isOk = false := by
  decide +kernel

/-- The same through the lemma: success would need `8 ≤ size`, and block 1 has size 4. -/
theorem small_size : ((setupSt smallM).mem.meta? 1).map (·.size) = some 4 := by
  decide +kernel

end Equiv.Ops.EncodeInitPtrExamples

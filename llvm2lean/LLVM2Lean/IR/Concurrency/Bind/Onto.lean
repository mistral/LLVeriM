import LLVM2Lean.IR.Concurrency.Bind.Req
import FVM.Libraries.Memory.Binding.Bytes.Onto
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# Decoder completeness of the LLVM bindings

(docs: memory model and atomic orderings, "The bindings to the memory models")

The LLVM bindings' decoder is complete at the level of labels (`Binding.Lawful.choose_onto`) for
**every model** (`llvm_choose_onto`): whatever admissible accesses give a request's labels and keep
the log `pre`-consistent (`Binding.PreExt`), the decoder has a choice whose accesses give the same
graph. Admissible is one key per atomic request (`OneKey`, the bindings' `Binding.adm`): accesses
that give an atomic request's bytes different keys are not ones the guessing memory makes, and the
decoder does not offer the graphs they would give (a torn exchange, `LLVM2Lean/Tests/IR/Concurrency/Bind/
Key.lean`), though the models may accept them.

* **The choice read off the accesses** (`BReq.chOf`): each byte's value and source from the access
  at that byte, each write's key from its key (`0` for a keyless write), which an atomic request
  reads at its first byte (`keyIx`, `getD_wk_keyIx`).
* **Its accesses are the given ones, normalized** (`accs_chOf`): `BAcc.norm` forgets what no graph
  reads (a read's write key, a write's source) and keys a keyless write. Labels and sources are
  kept, keys too where there is one, so the normalized log is `pre`-consistent with the given one
  (`Binding.pre_rekey`, from `poolGraph_rekey`: a keyless write of a well-formed graph is the only
  write at its location).
* **The log before is already normal** (`map_norm_of_greaches`): the guessing memory's accesses
  are (`norm_accs`).

The definitions and proofs are the byte binding's (`FVM/Libraries/Memory/Binding/Bytes/Onto.lean`);
this module states them at LLVM's bindings.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  accs_chOf akey_of_upd akey_of_wr eq_range_of_map getD_map_eq getD_wk_keyIx
  map_norm_of_greaches norm_accs norm_of_fence norm_of_rd norm_of_upd norm_of_wr)

variable {E O : Type}

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

/-- **Decoder completeness, for every model** (`Binding.Lawful.choose_onto`): admissible accesses
(`OneKey`) with a request's labels that keep a reached log `pre`-consistent are, normalized, the
accesses of a choice (`accs_chOf`), which keeps it `pre`-consistent (`Binding.pre_rekey`), and
whose answer has the same labels. -/
theorem llvm_choose_onto (H : BLog E) (m : Unit) (hG : (llvmBinding sm race obs).GReaches H m)
    (t : Tid) {β : Type} (q : BReq β) (v : β)
    (hX : (llvmBinding sm race obs).PreExt H t ((llvmBinding sm race obs).qlab q v)) :
    ∃ c v' m', (llvmBinding sm race obs).choose H t q c ∧
      (llvmBinding sm race obs).run ((llvmBinding sm race obs).D.dec q c) m = .ok (v', m') ∧
      (llvmBinding sm race obs).qlab q v' = (llvmBinding sm race obs).qlab q v :=
  byte_choose_onto H m hG t q v hX

end

end LLVM2Lean.IR

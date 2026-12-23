import LLVM2Lean.IR.Concurrency.Bind.Extend
import FVM.Libraries.Memory.Binding.Bytes.OneThread
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay
import FVM.Libraries.Memory.WeakModels.Extension.Update

/-!
# One-thread agreement of the LLVM bindings

(docs: memory model and atomic orderings, "The bindings to the memory models")

On the main thread alone, the sequential memory (`srun`, bytes that start at `llvmInit`) answers a
sequence of requests iff the guessing memory answers it with a consistent log
(`Binding.Lawful.one_thread`), for every model fit for bytes (`ByteOk`), SC, RC11 and
coherence-only among them (`ByteOk.sc`, `ByteOk.rc11`, `ByteOk.coh`). Hence `LlvmOk` for SC and
RC11, whose models are truncation-exact (`llvmSC_ok`, `llvmRC11_ok`).

* **Generic, on one-thread graphs** (`FVM/Libraries/Concurrency/Model/Extension/OneThread.lean`:
  `seesLatestR_of_noPoCom`, `readSrc_last_of_noPoCom`, `readSrc_value_unique`): every reading
  event sees the latest earlier write, and the latest write of a location is a source for a new
  read, under every model with no `po ; com` two-cycle (SC, RC11 and coherence-only).
* **The bytes a group of byte labels leaves** (`regs_bytes`, `regs_qlab`): a request's labels
  change the bytes as `srun` does.
* **From the sequential memory to a consistent log** (`grun_of_seqRun`): each request takes, at
  each byte, the coherence-maximal write, whose value is the latest byte (`readSrc_last_of_noPoCom`,
  `readSrc_value_unique`), so the guessing memory gives `srun`'s answer (`exists_keeps`).
* **From a consistent log to the sequential memory** (`seqRun_of_grun`): the log's graph has one
  thread whose reads and updates see the latest bytes (`seesLatestR_of_noPoCom`), which is what
  `srun` answers (`srun_of_sees`).

The definitions and proofs are the byte binding's
(`FVM/Libraries/Memory/Binding/Bytes/OneThread.lean`); this module states them at LLVM's bindings.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-! The byte binding's declarations under LLVM's names (the same constants). -/

export FVM.Memory.Binding (
  ByteOk ByteOk.sc ByteOk.rc11 ByteOk.rc11J ByteOk.scJ accs_of_tagAccs grun_of_seqRun grun_shape
  lab_graph_root mlog_root notJoined_root padB_read pre_nil regs_append regs_bytes
  regs_bytes_self regs_qlab regs_reads regs_snoc regs_writes seqRun_of_grun srun_of_sees
  tagAccs_append take_range_map thr_graph_root vals_eq_read)

variable {E O : Type}

section
variable {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **One-thread agreement** (`Binding.Lawful.one_thread`), for every model fit for bytes. -/
theorem llvm_one_thread (hM : ByteOk sm) (tr : List (ReqAns BReq)) :
    (∃ s, (bL).SeqRun SMem.init tr s) ↔
      ∃ m H, (bL).GRun .root () ([] : BLog E) tr m H ∧ (bL).Cons H :=
  byte_one_thread hM tr

end

end LLVM2Lean.IR

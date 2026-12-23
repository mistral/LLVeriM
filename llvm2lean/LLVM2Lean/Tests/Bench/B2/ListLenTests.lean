import LLVM2Lean.Tests.Bench.B2.ListLen
import LLVM2Lean.IR.Own.Concrete

/-!
# `list_len`: the contracts apply at concrete states

At a concrete state with a well-formed memory (`Applies`): two global blocks of 16 bytes, aligned to
8, each a node whose `next` field (offset 8) holds the fragments of a pointer: the first node's to
the second, the second's to `null`. The caller has no activation.
- `list_len_call_own` applies there on the two-node list, its links owned as the chain's fields
  (`own_lsegO_of_ptrChain`), and on the empty list at `null`, owning nothing;
- the re-derived `list_len_rel` applies there for `k = 2` (`list_len_rel_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.ListLenTests

open BenchProofs.B2.ListLen MProp

/-- A node: 8 data bytes (the `val` field and padding), then the `next` field holding `nx`. -/
def node (nx : Ptr) : GBlock :=
  { size := 16, align := 8, bytes := List.replicate 8 (.bits 0 0) ++ encode .ptr (.ptr (.val nx)) }

/-- The memory: the first node links to the second, the second to `null`. -/
def listMem : Mem := globalsMem [node (gptr 1), node Ptr.null]

/-- The head: the first node's start. -/
def hd : PPtr := .val (gptr 0)

/-- The caller state: the memory holding the list, nothing active. -/
def s₁ : St := { mem := listMem }

section
variable {w : Who}

/-- The precondition of `list_len_rel` but for `Mem.Wf`, decided (`listPreB_sound`). -/
theorem listMem_pre : listPreB s₁ hd 2 = true := by decide +kernel

theorem listMem_lsegR : 0 ∉ s₁.active ∧ NullBlk s₁.mem ∧ LSegR s₁ s₁.mem hd 2 :=
  listPreB_sound listMem_pre

/-- **`list_len_call_own` applies at `s₁`**, on the two-node list: its links owned in full with
what the memory holds there. -/
theorem list_len_call_own_applies :
    Applies (list_len_call_own (w := w) llMod 0 llMod.get_f0 hd 2 (by decide) Perm.full
      (fun l => listMem.contents[l]?) (chainCells 8 8 listMem hd 2) (chainBlks 8 8 listMem hd 2)
      [] s₁) s₁ := by
  intro _ _
  obtain ⟨hna, hn, hseg⟩ := listMem_lsegR
  obtain ⟨hown, hO⟩ := own_lsegO_of_ptrChain hseg
  exact ⟨globalsMem_wf _ _, own_pure_and ⟨rfl, hna, hn, hO⟩ hown⟩

/-- **`list_len_call_own` applies at `s₁` on the empty list** at `null`, owning nothing. -/
theorem list_len_call_own_nil_applies :
    Applies (list_len_call_own (w := w) llMod 0 llMod.get_f0 (.val Ptr.null) 0 (by decide)
      Perm.full (fun _ => none) (fun _ => False) (fun _ => False) [] s₁) s₁ := by
  intro _ _
  refine ⟨globalsMem_wf _ _, own_pure_and ⟨rfl, List.not_mem_nil, listMem_lsegR.2.1, rfl⟩ ?_⟩
  exact own_part (fun _ => False) (fun _ => False)
    ⟨fun _ h => h.elim, fun _ _ => rfl, fun _ h => h.elim, fun _ _ => rfl⟩

/-- **`list_len_rel` applies at `s₁`** for the two-node list: its precondition, as the theorem
states it, holds there, so the call's weakest precondition does. -/
theorem list_len_rel_applies (o : Orc) :
    wp (Module.call {} llMod ⟨.fn 0, [.ptr hd], [], {}⟩) (Post s₁ 2) ET o s₁ [] :=
  (list_len_rel (w := w) hd 2 (by decide) [] s₁).le_wp o s₁ []
    ⟨rfl, listMem_lsegR.1, listMem_lsegR.2.1, listMem_lsegR.2.2, globalsMem_wf _ _⟩

end

end BenchProofs.B2.ListLenTests

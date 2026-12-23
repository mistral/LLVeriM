import Equiv.Whole.RelF4
import Equiv.Sim.NoFrag4Code
import Equiv.Whole.RelF3Lock

/-!
# `InvF4`'s `NoFrag4` conjunct across a code step and a terminator

Standalone lemmas for re-establishing `RelF4.InvF4`'s 4th conjunct
(`NoFrag4 μ (cl.s0.setMem mem) ex (locals x.st)`):

* `invNoFrag_step`: across a code step of `RelF4Walk.walk_step4_instr'`/`WalkLibF4.walk_step4_lib'`, from
  `NoFrag4Code.noFrag4_step` read at the segment's entry state with the current memory. The step
  instances are `NoFrag4Code`'s (`noFrag4_add`, `_gep`, `_store`, `_alloca`) and `NoFrag4Mem`'s
  (`malloc`, `free`, `llvm.mem*`): each gives `NoFrag4` at `s.setMem m'`, and
  `invNoFrag_of_setMem` moves it to `cl.s0.setMem m'`;
* `noFrag4_addAll`/`invNoFrag_phis`: across a jump's phi writes (`atTerm_step4`): memory
  unchanged, each phi value's pointer leaves `LeafOk` (an old non-`ex` local's, a global's, or a
  stack block's).

The call push and the resume after `ret` use `noFrag4_callee` and `noFrag4_resume`. The resume needs
the callee to add no fragment byte (`NoNewFrag s1.mem s2.mem`).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (MemMap)
open LLVM2Lean.IR (St Mem)
open Equiv.Sim.InstrF3 (PtrIn)
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Sim.NoFrag4Code (NoNewFrag LeafOk noFrag4_step)
set_option autoImplicit false

namespace Equiv.Whole.NoFragPres

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- `NoFrag4` reads only the memory and `addrs.globals`: it moves between two states with the same
memory and the same globals' table. -/
theorem noFrag4_congr {μ : MemMap} {s s' : St} {ex : Option local_id} {l : local_env}
    (h : NoFrag4 μ s ex l) (hm : s'.mem = s.mem) (hg : s'.addrs.globals = s.addrs.globals) :
    NoFrag4 μ s' ex l := by
  intro b o q j as hf
  rw [hm] at hf
  obtain ⟨hG, hL⟩ := h b o q j as hf
  exact ⟨fun g pl hpl => hG g pl (hg ▸ hpl), hL⟩

/-- **From a step lemma's state to `InvF4`'s**: a step instance gives `NoFrag4` at the current
state `s` with the new memory; `InvF4` reads it at the segment's entry state `cl.s0`, whose
globals' table is `s`'s (`GlobalsInv`'s `addrs` fact). -/
theorem invNoFrag_of_setMem {μ : MemMap} {s s0 : St} {ex : Option local_id} {l : local_env}
    {m' : Mem} (h : NoFrag4 μ (s.setMem m') ex l) (hg : s0.addrs.globals = s.addrs.globals) :
    NoFrag4 μ (s0.setMem m') ex l :=
  noFrag4_congr h rfl hg

/-- **From `InvF4`'s reading back to the walk state** (the converse of `invNoFrag_of_setMem`; for
the `hNF` that `load_sim4`/`store_sim4` take at the current state `s`). `InvF4` reads `NoFrag4` at
the segment entry's `addrs` (`s0.setMem s.mem`); the walk state's globals' table must name no slot
that `s0`'s does not (`hA`). On a non-call stretch this is `AddrsKeep.addrs_of_instsB_eq'`
(`s.addrs = s0.addrs`); across a call, `CalleeKeep4`'s table clause. -/
theorem noFrag4_of_invNoFrag {μ : MemMap} {s s0 : St} {ex : Option local_id} {l : local_env}
    (h : NoFrag4 μ (s0.setMem s.mem) ex l)
    (hA : ∀ (g : Nat) (pl : LLVM2Lean.IR.Ptr), s.addrs.globals[g]? = some pl →
      s0.addrs.globals[g]? = some pl) :
    NoFrag4 μ s ex l := by
  intro b o q j as hf
  obtain ⟨hG, hL⟩ := h b o q j as hf
  exact ⟨fun g pl hpl => hG g pl (hA g pl hpl), hL⟩

/-- **`InvF4`'s conjunct across a code step** (`walk_step4_instr'`/`walk_step4_lib'`):
`noFrag4_step` at `cl.s0.setMem mem`. The new memory adds no fragment byte (`hB`), keeps the stack
fragment-free (`hSt`, `MemF3.nofrag` at the new memory), `μ` grows onto blocks with no fragment
byte (`hfresh`), and the new locals' pointer leaves are `LeafOk`. -/
theorem invNoFrag_step {μ μ' : MemMap} {s0 : St} {mem mem' : Mem} {ex : Option local_id}
    {l l' : local_env} (hN : NoFrag4 μ (s0.setMem mem) ex l) (hle : μ.Le μ')
    (hB : NoNewFrag mem mem')
    (hSt : ∀ b k, mem'.meta? b = some k → k.kind = .stack →
      ∀ o q j as, mem'.byteAt b o ≠ .frag q j as)
    (hfresh : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e →
      ∀ o q j as, mem.byteAt e.1 o ≠ .frag q j as)
    (hleaf : ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid,
      PtrIn (addr, some [aid]) v → LeafOk μ μ' (s0.setMem mem) (s0.setMem mem') ex l aid) :
    NoFrag4 μ' (s0.setMem mem') ex l' :=
  noFrag4_step hN hle rfl hB hSt hfresh hleaf

/-- **A jump's phi writes** (`addAll`): memory and `μ` unchanged, every new value's pointer leaves
`LeafOk` (a phi operand is a local, `@g`, or a constant). -/
theorem noFrag4_addAll {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {vs : List (local_id × dvalue)} (hN : NoFrag4 μ s ex l)
    (hSt : ∀ b k, s.mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as)
    (hv : ∀ x v, (x, v) ∈ vs → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
      LeafOk μ μ s s ex l aid) :
    NoFrag4 μ s ex (Equiv.Sim.VInstr.addAll l vs) := by
  refine noFrag4_step hN (Equiv.Bridge.MemMap.Le.refl μ) rfl (NoNewFrag.refl _) hSt
    (fun aid e h1 h2 => by rw [h1] at h2; cases h2) ?_
  intro x v hx hex addr aid hp
  rcases Equiv.Whole.RelF3.lookup_addAll_cases x v vs l hx with h | h
  · exact hv x v h hex addr aid hp
  · exact .inl ⟨x, v, addr, h, hex, hp⟩

/-- **`InvF4`'s conjunct across a jump** (`atTerm_step4`): `noFrag4_addAll` at `cl.s0.setMem mem`. -/
theorem invNoFrag_phis {μ : MemMap} {s0 : St} {mem : Mem} {ex : Option local_id} {l : local_env}
    {vs : List (local_id × dvalue)} (hN : NoFrag4 μ (s0.setMem mem) ex l)
    (hSt : ∀ b k, mem.meta? b = some k → k.kind = .stack →
      ∀ o q j as, mem.byteAt b o ≠ .frag q j as)
    (hv : ∀ x v, (x, v) ∈ vs → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
      LeafOk μ μ (s0.setMem mem) (s0.setMem mem) ex l aid) :
    NoFrag4 μ (s0.setMem mem) ex (Equiv.Sim.VInstr.addAll l vs) :=
  noFrag4_addAll hN hSt hv

end Equiv.Whole.NoFragPres

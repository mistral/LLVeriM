import Equiv.Whole.RelF6CarryExamples
import Equiv.Whole.RelF6Lock

/-!
# Rule 6 for the relation-level lemmas at `{Ad}`

`RelF6`'s `MemF6.canon`, `AtBlockF6.mono`/`.weaken`/`.not_false`/`.memF6`, `MidBlockF6.mono`/`.weaken`/
`.not_false`, `R_F6.weaken`/`.toWild`; `GlueF6Step`'s `stepF6_of_lib`, `stepF6_pre`, `R_F6R.weaken`;
and `RelF6Lock`'s `Mid6.weaken`, `atBlock_mid6`, `mid_term6` take the address agreement `Ad` (and `Rq`,
`Bx` where their relation has them) as implicit arguments. Their proofs do not read `Ad`.

* Defaults unchanged: the examples below use each lemma exactly as its existing callers do (no `Ad`,
  `Rq` or `Bx` named), and get the pre-generalisation conclusion, so `Ad`/`Rq`/`Bx` are inferred at
  the defaults. The full `lake build Equiv` (every existing caller) is the check that bites.
* Instance at `AdAA R K`: `MemF6.canon` applies to the `MemF6 … (AdAA R K)` states of
  `RelF6CarryExamples` (`canon_AA_empty`, `canon_AA_escaped`); and an `AtBlockF6` position at
  `AdAA R K` gives, through `AtBlockF6.memF6`, a memory whose relocated allocation reads at Vellvm's
  base plus `K` (`atBlock_AA_reloc`), the read the relocation route needs at a block entry. It is
  conditional on that position: no `AtBlockF6` at a non-empty `R` is reached here; the reached
  instance comes with the consumers (the relocated `malloc`).
* Mutation: at the relocated state the default `Ad` fails (`CarryExamples.default_escape_fails`), so
  these lemmas at the default alone could not be used there.
* Sanity check (not a mutation): `AtBlockF6.not_false` restated at `AdAA R K`
  (`atBlock_AA_not_false`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`; no `sorry`.
-/

namespace Equiv.Whole.RelF6.RelExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.AddrExceptExamples
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes Vellvm.Semantics.Denotation
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RelF1 (HeadF1)

set_option autoImplicit false

attribute [local instance] adCarry_AA IPZ IPZTheory MemoryModelPrimitivesV

/-! ## The defaults are unchanged -/

section Defaults
variable {q : mcfg dtyp} {ws : List FnWit} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
  {m : LLVM2Lean.IR.Module} {o : FVM.Orc} {genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue}
  {w : FnWit} {d : VDef} {dead : List Vellvm.Syntax.LLVMAst.local_id} {cv : SegV} {cl : SegL}
  {Tr : Nat → Prop} {inv : LLVM2Lean.IR.Env → Mem → Prop} {x? : Option VPos} {x : VPos}

example (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x?) : ∃ s : LLVM2Lean.IR.St, MemF6 μ cv.st.1 s.mem :=
  h.memF6

example (h : AtBlockF6 q μ m o genv w d dead cv cl (fun _ => False) inv x?) : False := h.not_false

example (h : MidBlockF6 q μ F m o genv w d dead cv cl (fun _ => False) inv x?) : False := h.not_false

example (h : R_F6 q ws m F genv o μ x cv cl) : R_F6 q ws m F genv o μ x cv cl true := h.weaken

example (wild : Bool) (h : R_F6 q ws m F genv o μ x cv cl) : R_F6 q ws m F genv o μ x cv cl wild :=
  h.toWild wild

example {p : Equiv.Fragment.Prog} (h : GlueF6Step.R_F6R p ws m F genv o μ x cv cl) :
    GlueF6Step.R_F6R p ws m F genv o μ x cv cl true := h.weaken

example {p : Equiv.Fragment.Prog} (h : RelF6Lock.Mid6 p m F genv o μ x w d cv cl) :
    RelF6Lock.Mid6 p m F genv o μ x w d cv cl true := RelF6Lock.Mid6.weaken p m F genv o h

example {R : MemMap → VPos → SegV → SegL → Prop} (wild : Bool)
    (h : GlueF6Step.StepF6Lib F m o q R μ x cv cl) : GlueF6Step.StepF6 F m o q R μ x cv cl wild :=
  GlueF6Step.stepF6_of_lib h

example (hH : HeadF1 q ws m F genv w d cv cl) (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv (some x)) :
    MidBlockF6 q μ F m o genv w d dead cv cl Tr inv (some x) :=
  RelF6Lock.atBlock_mid6 q ws m F genv o hH h

end Defaults

/-! ## Instance at `AdAA R K` -/

/-- **Instance**: `MemF6.canon` at the AA start state. -/
theorem canon_AA_empty (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    PtrFragCanon (MemMap.empty pad) initial_state Mem.empty :=
  (CarryExamples.memF6AA_empty pad hpad).canon

/-- **Instance**: `MemF6.canon` after the carries (escape, `setUsed`, weaken) at `AdAA R K`. -/
theorem canon_AA_escaped (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false)
    (b : LLVM2Lean.IR.BlockId) (u p : Nat) :
    PtrFragCanon (MemMap.empty pad) initial_state {(Mem.empty.escape b) with used := u, peak := p} :=
  (CarryExamples.memF6AA_escape_setUsed_weaken pad hpad b u p).canon

/-- **Instance, relocated read at a block entry**: an `AtBlockF6` position at `AdAA R K` (through
`AtBlockF6.memF6` at that `Ad`) has its memory's relocated allocations at Vellvm's base plus `K`. -/
theorem atBlock_AA_reloc {q : mcfg dtyp} {μ : MemMap} {m : LLVM2Lean.IR.Module} {o : FVM.Orc}
    {genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue} {w : FnWit} {d : VDef}
    {dead : List Vellvm.Syntax.LLVMAst.local_id} {cv : SegV} {cl : SegL} {Tr : Nat → Prop}
    {inv : LLVM2Lean.IR.Env → Mem → Prop} {x? : Option VPos} {wild : Bool}
    (h : AtBlockF6 q μ m o genv w d dead cv cl Tr inv x? wild (AdAA R K)) :
    ∃ s : LLVM2Lean.IR.St, ∀ {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : BlockMeta},
      R aid → μ.ι.blockOf aid = some (b, base) → s.mem.meta? b = some k →
      k.addr = BitVec.ofInt 64 (base.toInt + K) := by
  obtain ⟨s, hM⟩ := h.memF6
  exact ⟨s, fun hr hb hk => hM.addr.reloc hr hb hk⟩

/-! ## Sanity check -/

/-- **Sanity check** (not a mutation; the mutation is `CarryExamples.default_escape_fails`):
`.not_false` at `AdAA R K`. -/
theorem atBlock_AA_not_false {q : mcfg dtyp} {μ : MemMap} {m : LLVM2Lean.IR.Module} {o : FVM.Orc}
    {genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue} {w : FnWit} {d : VDef}
    {dead : List Vellvm.Syntax.LLVMAst.local_id} {cv : SegV} {cl : SegL}
    {inv : LLVM2Lean.IR.Env → Mem → Prop} {x? : Option VPos} {wild : Bool} :
    ¬ AtBlockF6 q μ m o genv w d dead cv cl (fun _ => False) inv x? wild (AdAA R K) :=
  fun h => h.not_false

end Equiv.Whole.RelF6.RelExamples

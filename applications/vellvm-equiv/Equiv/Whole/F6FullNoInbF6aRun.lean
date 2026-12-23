import Equiv.Whole.F6FullNoInbF6aOp
import Equiv.Whole.F6FullNoInbF6aMem

/-!
# The assembly of `NoWildProv6`'s `Reach6` induction

This assembles the arms into `noWildProv6_reach6_stmt`, given the entry arm:
* the op arm, `F6FullNoInbF6aOp` (`locals_op`);
* `F6FullNoInbF6aFrames`: call/ret, `puts`/`putchar`, intrinsics, `alloca`,
  comments (`locals_*`), globals (`globNW_step`), memory given the stored value (`memNW_step`,
  `storeNW_nonstore`);
* `F6FullNoInbF6aMem`: `StoreNW` at a `store` head (`storeNW`) and
  `locals_load`/`locals_store`;
* the entry arm `noWildProv6_entry_stmt`: `NoWildProv6` at `VMainEntry`'s initial
  position. It is the one hypothesis of `noWildProv6_reach6_of_entry`.

The shape is `ArgvSealedStepF6`'s: `localsNW_step` dispatches on the head like
`ArgvSealedStepF6.localsSealed_step`, `noWildProv6_step` adds the memory and globals clauses, and
`noWildProv6_reach6_of_entry` is the induction of `ArgvSealedStepF6.argvSealed_reach6'`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Corr (CorrWith lower)
open Equiv.Whole.RunHypF3 (FTab VPos isCall)
open Equiv.Whole.GlueF4 (libIntr? libIO?)
open Equiv.Whole.F6 (Reach6 VStep6 InF6a)
open Equiv.Sim.VInstr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullNoInbF6a

/-- **The entry arm**: `NoWildProv6` at the initial position of `p`'s run. The binders are
`Reach6`'s existential parts (F6.lean:142), as in `ArgvSealedF6.argvSealed_entry`. -/
def noWildProv6_entry_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module) (F : FTab)
    (fv : dvalue) (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : VPos),
    CorrWith ws (lower p) m → InF6a p →
    Equiv.Whole.RunHypF3.VMainEntry (lower p) F fv a s0 x0 →
    Equiv.Whole.GlueF4.EntryPinF4 (lower p) s0 → Equiv.Whole.GlueF4.GenvPin (lower p) s0 →
    Equiv.Whole.RunHypF3.ArgsPin a → Equiv.Whole.GlueF4.PinF4 (lower p) F s0 a →
    NoWildProv6 x0

/-- **Locals: dispatch on the head** (`ArgvSealedStepF6.localsSealed_step`'s shape). An F6 head is
a terminator, an intrinsic, `puts`/`putchar`, a call, or (`lower_head_instrX`) a comment, an `op`,
an `alloca`, a `load` or a `store`. -/
theorem localsNW_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : NWHyps p F x)
    (hxy : VStep6 (lower p) F x y) : LocalsNW y := by
  have hx4 := Equiv.Whole.F6.reach4_of_reach6 hH.reach
  cases hc : x.top.code with
  | nil => exact locals_term hH hxy hc
  | cons i c =>
    cases hn : libIntr? i with
    | some n => exact locals_intr hH hxy hc hn
    | none =>
      cases hio : libIO? (lower p) i with
      | true => exact locals_io hH hxy hc hn hio
      | false =>
        cases hcall : isCall i with
        | true => exact locals_call hH hxy hc hcall hn hio
        | false =>
          obtain ⟨d, hd, b, hb, hi⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx4 hc
          obtain ⟨env, G, C, envX, ha, id, ins, hi1, hX⟩ :=
            Equiv.Whole.F6MemTyping.lower_head_instrX hH.inF6 hd hb hi
          obtain ⟨⟨iid, ins'⟩, md⟩ := i
          simp only [Prod.mk.injEq] at hi1
          obtain ⟨rfl, rfl⟩ := hi1
          simp only [Equiv.FragX.instrX, Bool.or_eq_true, Bool.and_eq_true] at hX
          simp only [Vellvm.Syntax.ModuleRefs.resolve_instr, Vellvm.Syntax.Traversal.tfmap] at hc hcall
          cases ins with
          | INSTR_Comment _ => exact locals_comment hH hxy hc
          | INSTR_Op _ =>
            cases iid with
            | IId _ => exact locals_op hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Load _ _ _ =>
            cases iid with
            | IId _ => exact locals_load hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Alloca _ _ =>
            cases iid with
            | IId _ => exact locals_alloca hH hxy hc
            | IVoid _ =>
              rcases hX with (h | h) | ⟨-, h⟩ <;>
                simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h
          | INSTR_Store _ _ _ => exact locals_store hH hxy hc
          | INSTR_Call _ _ _ _ => simp [isCall] at hcall
          | _ =>
            rcases hX with (h | h) | ⟨-, h⟩ <;> cases iid <;>
              simp [Equiv.Fragment.instrOk, Equiv.FragX.instrF3] at h

/-- **Step**: one `VStep6` from a reached position of an F6a program keeps `NoWildProv6`. The memory
clause is `memNW_step` with `StoreNW F x` from `storeNW` (at every head; `storeNW_nonstore` is the
vacuous case it subsumes). -/
theorem noWildProv6_step {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} (hH : NWHyps p F x)
    (hxy : VStep6 (lower p) F x y) : NoWildProv6 y :=
  ⟨localsNW_step hH hxy, memNW_step hH hxy (storeNW hH), globNW_step hH hxy⟩

/-- **`NoWildProv6` along the run, from the entry arm** (`ArgvSealedStepF6.argvSealed_reach6'`'s
induction). -/
theorem noWildProv6_reach6_of_entry (hE : noWildProv6_entry_stmt) : noWildProv6_reach6_stmt := by
  intro p ws m F x hc hp hx
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have h0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hI := hE p ws m F fv a s0 x0 hc hp he h1 h2 h3 h4
  clear ht he
  induction hs with
  | refl => exact hI
  | step hxy _ ih =>
    exact ih (Equiv.Whole.F6Mutations.Reach6.steps h0 (.step hxy (.refl _)))
      (noWildProv6_step ⟨⟨ws, m, hc⟩, hp, h0, hI⟩ hxy)

/-- **The target from the entry arm**: `noInboundsWild_of_F6a_of_inv` after the assembly. -/
theorem noInboundsWild_of_F6a_of_entry (hE : noWildProv6_entry_stmt) :
    noInboundsWild_of_F6a_stmt :=
  noInboundsWild_of_F6a_of_inv (noWildProv6_reach6_of_entry hE)

end Equiv.Whole.F6FullNoInbF6a

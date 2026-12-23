import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Spec.Modifies

/-!
# Benchmark B2: shared definitions

B2 (`bench/b2/README.md`) is about functions with pointer arguments, memory and loops, compiled at
Clang's default `-O1`, which infers attributes (rooted pointer parameters, `norecurse`,
`memory(argmem: …)`). Each function's contract is stated on `Module.call` and proved from the body
over owned memory (`LLVM2Lean/IR/Own/`; `NAME_call_bytes`, `NAME_call_own` and `NAME_local` below),
total correctness and UB-freedom: the readers (`sum`, `twice`, `str_len`, `find`, `arr_max`,
`arr_max_double`, both `bin_search`s, `list_len`), the writers (`add_all`, `copy`), their callers
(`add_then_sum`, `copy_then_sums`) and `main`; no B2 proof is whole-state any more. The library
gives the effect checks of accesses through the rooted arguments under any caller (`ArgPassR`,
`ArgNoteR`), the state inside a call that has written nothing (`InCallKept`) or only inside a write
set (`InCallWR`, across noted writes: `InCallWR.noteWriteViaR`), and what a caller lets its callee do (`StG.CallerPasses`: an `-O1` body
passes its own parameter's pointer on by `StG.CallerPasses.ofEntered`, calls keep it by
`StG.CallerPasses.keptR` and `StG.CallerPasses.writesOnlyR`). Below: tactics and counters for the
proofs.

## Names of the contracts

* `NAME_rel`: **the contract**, relative to the caller's state `s₀` (`⦃s = s₀ ∧ …⦄ … ⦃… ∧
  St.KeptR s₀ s⦄`, or `St.WritesOnlyR W s₀ s` for a writer), from any caller where the function is
  not active and whose activations let its accesses through each pointer argument pass
  (`StG.CallerPasses q w`; the arguments may carry roots): an unattributed caller with untagged
  pointers (`StG.CallerPasses.of_untaggedFree`), an `-O1` caller passing its own parameters'
  pointers (`StG.CallerPasses.ofEntered`), its own `alloca` (`.stack`), a constant (`.const`) or a
  root-free pointer its activations let through by their right on other memory (`.untagged`: a
  `memory(read)` caller passing a mutable global).
* `NAME_rel_call`: its call-site form (`spec_of_contract_rel_total`,
  `spec_of_contract_writesR_total`), a continuation-style rule a whole-state caller applies at the
  call.
* `NAME_call_bytes`: a reader's **native contract**, a local triple over owned memory (the array
  owned as the bytes stored there, `ownStoredG`), with `NAME_call_nil` for an empty array where the
  function has one; its `NAME_rel` is its whole-state reading with `s.mem.Wf` added
  (`llvm_from_native`, `IR/Own/Bridge.lean`).
* `NAME_local`: a writer's or a writer's caller's **native contract** over owned memory (the array
  by its values, `ownReadsG`, or the destination's slots, `ownSlotsG`), with `NAME_local_nil` for
  empty arrays (`add_then_sum` also `_same`, `_nilA`, `_nilB`); its `NAME_rel` is its whole-state
  reading with `s.mem.Wf` (`triple_of_writer32R`, `triple_of_writer32RS`,
  `triple_of_ltripleL_writer2`).
* `NAME_call_own`: the native contract of a reader whose data is a linked structure, owned as its
  links' cells (`ownCells`, `IR/Own/ListSeg.lean`): `list_len_call_own`, both entries (a rooted head
  and a null one) with one body; its `NAME_rel` adds `s.mem.Wf` (`list_len_rel`).
* Older names, kept as corollaries of `NAME_rel` for an unattributed caller (`StG.untaggedFree`,
  `StG.IdsBelow`, untagged pointers), relative to `s₀` like it: `NAME_spec` for `sum`, `twice`,
  `arr_max`, `str_len`, `list_len`, `add_then_sum`, `copy_then_sums`; `NAME_rel_spec` for `add_all`,
  `copy`; `NAME_kept` for `find`, `bin_search`, `bin_search_O2`; `NAME_call` their call-site forms.
* `NAME_spec` of `add_all`, `copy`, `find`, `bin_search`, `bin_search_O2` is the contract **from
  the environment**: in the function's own module, without `s₀`; `main_spec`, from a start state.
  So not every B2 statement is relative: every `NAME_rel` is.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR

namespace BenchProofs.B2

/-- Close an environment equation `Env.jump ρ k vs = #[…]` whose right side has existential
witnesses still to choose: compute the jump, then unify componentwise. -/
macro "env_eq" : tactic =>
  `(tactic| (simp only [Env.jump]; simp; try (and_intros <;> rfl)))

/-- The natural number an integer value holds (`0` for anything else): reads a loop counter out of
an environment, for a measure. -/
def Val.natD : Val → Nat
  | .int _ (.val x) => x.toNat
  | _ => 0

@[simp] theorem Val.natD_int (w : Nat) (x : BitVec w) : Val.natD (.int w (.val x)) = x.toNat := rfl

/-! Counters: `add nuw nsw iN %i, 1` on a counter below the signed range is a value. -/

theorem saddOverflow_one64 (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 63) :
    x.saddOverflow 1#64 = false := by
  have h1 : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.saddOverflow, h1]
  simp; omega

theorem uaddOverflow_one64 (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 64) :
    x.uaddOverflow 1#64 = false := by
  simp [BitVec.uaddOverflow]; omega

theorem saddOverflow_one32 (x : BitVec 32) (h : x.toNat + 1 < 2 ^ 31) :
    x.saddOverflow 1#32 = false := by
  have h1 : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.saddOverflow, h1]
  simp; omega

theorem uaddOverflow_one32 (x : BitVec 32) (h : x.toNat + 1 < 2 ^ 32) :
    x.uaddOverflow 1#32 = false := by
  simp [BitVec.uaddOverflow]; omega

theorem toNat_add_one64 (x : BitVec 64) (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  simp [BitVec.toNat_add]; omega

theorem toNat_add_one32 (x : BitVec 32) (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  simp [BitVec.toNat_add]; omega

/-- A non-negative `i32` is below `2³¹`. -/
theorem toNat_lt_of_msb {w : Nat} (x : BitVec w) (h : x.msb = false) : 2 * x.toNat < 2 ^ w :=
  BitVec.msb_eq_false_iff_two_mul_lt.mp h

/-! ## States and triples -/

/-- A state with its own memory set back is itself: a `tail` call hides and reveals a frame that
owns no block (`Mem.setFrameHidden_of_empty`), which leaves the state as it is. -/
theorem setMem_self (s : St) : s.setMem s.mem = s := rfl

/-- Weakening a triple's normal postcondition (`WP.wp_consequence`). -/
theorem triple_post_mono {α : Type} {x : M α} {P : SemM.Assn St Event}
    {Q Q' : α → SemM.Assn St Event} {E : SemM.EPost Outcome St Event} (h : Triple x P Q E)
    (hq : ∀ r o s hist, Q r o s hist → Q' r o s hist) : Triple x P Q' E :=
  ⟨fun o s hist hp => WP.wp_consequence x Q Q' E (fun r o s hist hr => hq r o s hist hr) o s hist
    (h.le_wp o s hist hp)⟩

end BenchProofs.B2

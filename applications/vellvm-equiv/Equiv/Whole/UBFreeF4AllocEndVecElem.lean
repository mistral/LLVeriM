import Equiv.Whole.UBFreeF4

/-!
# `AllocEndVecElem` and `KeptE`

This is an additive refinement of `UBFreeF4.Kept`'s conjunct `AllocEndVec`. Nothing in `UBFreeF4`
changes: `Kept`, `prefixLock_stmt` and the `*_of_ubfree_stmt` keep their text; `keptE_of_kept` lifts
them.

`allocEndVec` excludes every `alloca` of a `vecPad` type (`<3 x i8>`, ...), whose LLVM2Lean block
(`Ty.allocSize`, a power of two) is larger than Vellvm's (`Store_size`) (D-0026). `allocEndVecElem`
admits such an `alloca` `%x` when `%x` is used **only** as the pointer operand of a `load`/`store`
of at most the alloca's store size, so no access reaches the padding:

* `load u, ptr %x` with `Store_size u ≤ Store_size t`;
* `store u v, ptr %x` with `Store_size u ≤ Store_size t` and `%x` not in `v`;
* nowhere else: no `getelementptr`, call argument, φ, terminator, stored value, other instruction.

`UBFreeF4VecPadOnly.AllocEndVecElemD` (`Whole/UBFreeF4VecPadOnlyStmts.lean`) is the same rule on
the lowered program (`dtyp`); this one reads the F4 source (`typ`), like `allocEndVec`.

A positive witness is `docs/hypotheses/ubfree/allocend_elem_ok.v.ast` (`allocEndVecElem = true`,
`allocEndVec = false`: `UBFreeF4Examples.allocEndVecElem_elem_not_allocEndVec`); mutation
`docs/hypotheses/ubfree/allocend_v3i8.ll` (a `getelementptr` on the `<3 x i8>` alloca) has
`allocEndVecElem = false`, a real divergence that `KeptE` excludes.
-/

namespace Equiv.Whole.UBFreeF4

open Vellvm.Syntax.LLVMAst

/-- Vellvm's store size of a source type (closed F4 types: empty type environment). -/
def storeSizeT (t : typ) : Nat :=
  (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
    (Vellvm.Syntax.TypToDtyp.typ_to_dtyp [] t)).toNat

/-- One instruction's use of `%x` (a `vecPad` `alloca` of `S` bytes) is allowed. -/
def elemUseOk (x : local_id) (S : Nat) : instr typ → Bool
  | INSTR_Load u (_, EXP_Ident (ID_Local y)) _ => !(y == x) || decide (storeSizeT u ≤ S)
  | INSTR_Store (u, v) (_, EXP_Ident (ID_Local y)) _ =>
      !Equiv.FragX.mentions x v && (!(y == x) || decide (storeSizeT u ≤ S))
  | i => !Equiv.FragX.instrMentions x i

/-- Every use of `%x` in the blocks `bs` is allowed (`elemUseOk`), and none is in a φ or
    terminator. -/
def elemUsesOk (x : local_id) (S : Nat) (bs : List (block typ)) : Bool :=
  bs.all fun b =>
    !b.blk_phis.any (fun ((_, Phi _ _ args), _) => args.any (fun (_, e) => Equiv.FragX.mentions x e)) &&
    b.blk_code.all (fun ((_, i), _) => elemUseOk x S i) &&
    !Equiv.FragX.termMentions x b.blk_term.1.2

/-- **`AllocEndVecElem`** (static, decidable): every `vecPad` `alloca` `%x` of `p` is used only as
the pointer of a `load`/`store` of at most its store size (module docstring). An anonymous
`vecPad` `alloca` (no `%x` to use) is allowed. -/
def allocEndVecElem (p : Equiv.Fragment.Prog) : Bool :=
  (Equiv.Fragment.defs p).all fun d =>
    let bs := Equiv.FragX.blocksOf d
    bs.all fun b => b.blk_code.all fun
      | ((IId x, INSTR_Alloca t _), _) => !vecPad t || elemUsesOk x (storeSizeT t) bs
      | _ => true

def AllocEndVecElem (p : Equiv.Fragment.Prog) : Prop := allocEndVecElem p = true

/-- `allocEndVec` (no `vecPad` alloca) gives `allocEndVecElem`. -/
theorem allocEndVecElem_of_allocEndVec {p : Equiv.Fragment.Prog} (h : allocEndVec p = true) :
    allocEndVecElem p = true := by
  simp only [allocEndVec, List.all_eq_true] at h
  simp only [allocEndVecElem, List.all_eq_true]
  intro d hd b hb i hi
  have h1 := h d hd b hb i hi
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases iid <;> cases ins <;> simp_all

/-- **The kept premises, refined**: `Kept` with `AllocEndVec` replaced by `AllocEndVecElem`. -/
def KeptE (p : Equiv.Fragment.Prog) : Prop :=
  InboundsInObject4 p ∧ MemBound4 p ∧ GlueF4.MallocBound p ∧ AccessInRange64 p ∧ IntrRange64 p ∧
    AllocEndVecElem p ∧ AlignedRunL p

theorem keptE_of_kept {p : Equiv.Fragment.Prog} (h : Kept p) : KeptE p :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, allocEndVecElem_of_allocEndVec h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩

end Equiv.Whole.UBFreeF4

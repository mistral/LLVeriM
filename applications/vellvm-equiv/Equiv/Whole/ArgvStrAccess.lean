import Equiv.Whole.GlueF6Argv
import Equiv.Whole.ArgvStrEq

/-!
# Accesses avoid `argv`'s string block (step (ii))

`ArgvFileIndep6`'s proof runs L on `"todo"` and on `file` side by side (`ArgvStrEq`, step (i)). The
two memories differ only in the string block (`argv[0]`'s bytes and size), so the lock-step needs:
**no memory access of the `"todo"` run reaches the string block**. This file gives that fact at a
`Reach6` position, in two halves.

* **Vellvm half** (`accessAid_notArgv`): every accessed operand of a reachable head
  (`F6.headAccessOps`: a `load`/`store` address, a memory intrinsic's accessed pointers) evaluates to
  a pointer with exactly one allocation id, and that id is not `argv`'s (`RelF6.ArgvAid`). The single
  id is `NoWildAccess` (`RunHypF6` clause 3); "not `argv`" is `ArgvSealedF6.argvSealed_opdF6`, whose
  premises are `InF6`, `CorrWith`, `EntrySealedP` and `NoWildAccess`.
* **L half** (`ptrRel_blk_ne_argv`): through `PtrRel` and an injective pointer map, such a pointer is
  a block pointer whose block is not the block of any `argv` allocation, in particular not the
  string block `ι.blockOf 2`.

`accessBlk_ne_argvStr6` puts the two together: under `PtrRel` at the operand's value, the L pointer
of every access at a reachable head is a block pointer outside the string block. The lock-step of
step (iii) applies it at each `R_F6R` point of the `"todo"` run, where `R_F6` provides the operand's
`PtrRel` (`EnvRel`) and `ι`'s injectivity (`MemRel`).

**`dereferenceable` needs no premise.** A pointer without provenance is resolved over `occupied`
(which differs between the two runs) also by `checkDeref` (`Frame.lean:849`), but in F6 no call,
definition or declaration carries a nonzero `dereferenceable`/`byval`/`sret` attribute (`defX`,
`declOk`, `callX`), so that path is never taken.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrAccess

open Equiv.Bridge (PtrMap PtrRel VPtr)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Equiv.Whole.F6 (Reach6 NoWildAccess headAccessOps)
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.ArgvSealedF6 (EntrySealedP argvSealed_opdF6)

/-- A memory intrinsic accesses only its own operands. -/
theorem intrAccesses_sub {i : LLVM2Lean.IR.Intrinsic} {l : List (dtyp × exp dtyp)}
    {y : (dtyp × exp dtyp) × Bool} (h : y ∈ Equiv.Whole.GlueF4.intrAccesses i l) : y.1 ∈ l := by
  unfold Equiv.Whole.GlueF4.intrAccesses at h
  split at h <;> simp at h
  all_goals first | (subst h; simp) | (rcases h with h | h <;> subst h <;> simp)

/-- An accessed operand of the head is an operand of the head instruction (`instrOpdsD`). -/
theorem headAccessOps_opd {x : VPos} {o : dtyp × exp dtyp} (ho : o ∈ headAccessOps x) :
    ∃ i c, x.top.code = i :: c ∧ o ∈ Equiv.Corr.instrOpdsD i.1.2 := by
  unfold headAccessOps Equiv.Whole.RunHypF3.headAccess Equiv.Whole.GlueF4.headMemIntr at ho
  generalize x.top.code = cs at ho ⊢
  match cs, ho with
  | [], ho => simp at ho
  | i :: c, ho =>
    refine ⟨i, c, rfl, ?_⟩
    obtain ⟨⟨id, ins⟩, md⟩ := i
    rcases List.mem_append.1 ho with h | h
    · cases id <;> cases ins <;> simp_all [Equiv.Corr.instrOpdsD]
    · cases ins <;> try simp at h
      rename_i fe args anns obs
      obtain ⟨t, f⟩ := fe
      cases f <;> try simp at h
      rename_i g
      cases g <;> try simp at h
      rename_i n
      cases n <;> try simp at h
      rename_i s
      cases hi : Equiv.Corr.memIntr? s <;> simp only [hi, Option.map] at h
      · simp at h
      · simp only [List.mem_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        simpa [Equiv.Corr.instrOpdsD] using intrAccesses_sub hy

/-- **Vellvm half.** At a reachable head, an accessed operand evaluates to a pointer with a single
allocation id (`NoWildAccess`), and that id is not `argv`'s (`argvSealed_opdF6`). -/
theorem accessAid_notArgv {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos} {o : dtyp × exp dtyp} {a : VPtr}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hx : Reach6 p F x) (ho : o ∈ headAccessOps x)
    (he : EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ aid, VPtr.aid? a = some aid ∧ ¬ ArgvAid aid := by
  cases hA : VPtr.aid? a with
  | none => exact absurd ⟨o, a, ho, he, hA⟩ (hW F x hx)
  | some aid =>
    obtain ⟨i, c, hcode, hi⟩ := headAccessOps_opd ho
    refine ⟨aid, rfl, argvSealed_opdF6 hc hp hS0 hW hx hcode hi he aid ?_⟩
    simp [Equiv.Whole.RelF3.dvAids, hA]

/-- **L half.** A Vellvm pointer with the single allocation id `aid` is related (`PtrRel`) only to a
block pointer into `ι`'s block of `aid`; under an injective `ι`, that block is not the block of any
other allocation, in particular not of `argv`'s when `aid` is not `argv`'s. -/
theorem ptrRel_blk_ne_argv {ι : PtrMap} {a : VPtr} {q : LLVM2Lean.IR.PPtr} {aid : N}
    (hR : PtrRel ι a q) (hA : VPtr.aid? a = some aid) (hn : ¬ ArgvAid aid) (hI : ι.Injective) :
    ∃ r : LLVM2Lean.IR.Ptr, q = .val r ∧ (∃ base, ι.blockOf aid = some (r.blk, base)) ∧
      ∀ aid' base', ArgvAid aid' → ι.blockOf aid' = some (r.blk, base') → False := by
  cases hR with
  | alloc z aid0 b base hb =>
    simp only [VPtr.aid?, Option.some.injEq] at hA
    subst hA
    refine ⟨_, rfl, ⟨base, hb⟩, fun aid' base' ha' hb' => hn ?_⟩
    rwa [hI.2 _ _ _ _ _ hb hb']
  | nullBlock | noprovNil | noprovWild | nullBlockWild => simp [VPtr.aid?] at hA

/-- **Accesses avoid `argv`'s blocks** (step (ii)'s bridge). At a reachable head of an `InF6` program
under `EntrySealedP` and `NoWildAccess`, if an accessed operand's Vellvm value `a` is related by
`PtrRel` under an injective `ι` to L's pointer `q`, then `q` is a block pointer whose block is the
block of no `argv` allocation: neither the array block (`ι.blockOf 1`) nor the string block
(`ι.blockOf 2`). (`ptrRel_blk_ne_argv` also gives the non-`argv` allocation it is mapped from.) -/
theorem accessBlk_ne_argvStr6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos} {o : dtyp × exp dtyp} {a : VPtr}
    {ι : PtrMap} {q : LLVM2Lean.IR.PPtr}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hx : Reach6 p F x) (ho : o ∈ headAccessOps x)
    (he : EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a)))
    (hR : PtrRel ι a q) (hI : ι.Injective) :
    ∃ r : LLVM2Lean.IR.Ptr, q = .val r ∧
      ∀ aid' base', ArgvAid aid' → ι.blockOf aid' = some (r.blk, base') → False := by
  obtain ⟨aid, hA, hn⟩ := accessAid_notArgv hc hp hS0 hW hx ho he
  obtain ⟨r, hq, -, hne⟩ := ptrRel_blk_ne_argv hR hA hn hI
  exact ⟨r, hq, hne⟩

/-- The string block form: the block of an access is not `argv[0]`'s string block `sb`
(`ι.blockOf 2 = some (sb, _)`). Vellvm's `allocate_args` allocates the pointer array first (aid 1,
the `argv` pointer `(8, some [1])` of `EntryArgcF6`) and then the string (aid 2). -/
theorem accessBlk_ne_str6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos} {o : dtyp × exp dtyp} {a : VPtr}
    {ι : PtrMap} {q : LLVM2Lean.IR.PPtr} {sb : LLVM2Lean.IR.BlockId} {sbase : Z}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hx : Reach6 p F x) (ho : o ∈ headAccessOps x)
    (he : EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a)))
    (hR : PtrRel ι a q) (hI : ι.Injective) (hsb : ι.blockOf (N.ofNat 2) = some (sb, sbase)) :
    ∃ r : LLVM2Lean.IR.Ptr, q = .val r ∧ r.blk ≠ sb := by
  obtain ⟨r, hq, hne⟩ := accessBlk_ne_argvStr6 hc hp hS0 hW hx ho he hR hI
  exact ⟨r, hq, fun h => hne _ _ (.inr rfl) (h ▸ hsb)⟩

end Equiv.Whole.ArgvStrAccess

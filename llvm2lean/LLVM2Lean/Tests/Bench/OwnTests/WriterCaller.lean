import LLVM2Lean.Tests.Bench.B2.WriterCaller
import LLVM2Lean.IR.Own.Concrete

/-!
# B2's writer callers: the contracts apply at concrete states

`LLVM2Lean/Tests/Bench/B2/WriterCaller.lean` proves `add_then_sum` and `copy_then_sums` over owned memory,
through their callees' native contracts. Each native contract is shown here to apply at a concrete
caller state with a well-formed memory (`Applies`, `concrete_applies`), its caller's facts
(`ATSPre`, `CTSPre`) and its owned arrays (`own_ats`, `own_ats_same`, `own_cts`) read off the
arrays as loads see them:

- **two arrays in two blocks** (`abMem`): `a` holds `[1, 2]`, `b` holds `[3, 4]`;
  `add_then_sum_local` and its empty-array forms, `copy_then_sums_local` (`a` the destination,
  whatever it holds) and its empty form;
- **two arrays in one block** (`oneMem`): `a` the block's first two `int`s, `b` its last two;
  `add_then_sum_local_same`;
- **the original statements**, `add_then_sum_rel` and `copy_then_sums_rel`, at `abMem` with
  `Mem.Wf`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel

namespace BenchProofs.OwnTests.WriterCaller

open BenchProofs.B2 BenchProofs.B2.Sum BenchProofs.B2.WriterCaller

export FVM.Memory (Applies)

/-- Two global blocks of two `int`s each, aligned to 4: `[1, 2]`, then `[3, 4]`. -/
def abMem : Mem := globalsMem [.ints 32 [1, 2] 4, .ints 32 [3, 4] 4]

/-- The first block's array. -/
def pa : Ptr := gptr 0

/-- The second block's array. -/
def pb : Ptr := gptr 1

/-- The caller state: `abMem`, nothing active. -/
def stAB : St := { mem := abMem }

/-- One global block of four `int`s, aligned to 4: `[1, 2, 3, 4]`. -/
def oneMem : Mem := globalsMem [.ints 32 [1, 2, 3, 4] 4]

/-- The block's last two `int`s. -/
def qb : Ptr := ⟨1, 8, []⟩

/-- The caller state: `oneMem`, nothing active. -/
def stOne : St := { mem := oneMem }

section
variable {w : Who}

theorem abMem_wf : abMem.Wf := globalsMem_wf _ _

theorem oneMem_wf : oneMem.Wf := globalsMem_wf _ _

theorem a_intArrW : IntArrW abMem 32 4 4 pa [1, 2] := by decide +kernel

theorem b_intArrW : IntArrW abMem 32 4 4 pb [3, 4] := by decide +kernel

theorem a1_intArrW : IntArrW oneMem 32 4 4 pa [1, 2] := by decide +kernel

theorem b1_intArr : IntArr oneMem 32 4 4 qb [3, 4] := by decide +kernel

theorem hovA : ∀ x ∈ ([1, 2] : List (BitVec 32)), x.saddOverflow 1#32 = false := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide

theorem hovB : NoOv [3, 4] := by
  intro k hk
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide

/-- A caller with no activation and no `errno` object lets every access through an unrooted
pointer pass. -/
theorem passes (s : St) (hs : s.acts = []) (hn : 0 < s.nextAct) (p : Ptr) (hp : p.tags = [])
    (wr : Bool) (he : s.addrs.errno = none := by errno_free) : s.CallerPasses p wr :=
  .of_untaggedFree (by simp [StG.untaggedFree, hs]) (StG.IdsBelow.of_acts_nil hs hn) hp wr

/-- `b`'s array is outside `a`'s in `oneMem`'s block. -/
theorem one_avoids : (AddAll.wset pa [1, 2]).Avoids qb.blk qb.off.toNat (2 * 4) := by
  unfold AddAll.wset
  exact WSet.avoids_single (Or.inr (Or.inl (by decide)))

/-! ## `add_then_sum` -/

theorem ats_pre (bs : List Byte) (xs ys : List (BitVec 32))
    (hR : ReadsInts 32 (globOf abMem) pb bs ys) : ATSPre abMem pa pb xs ys bs stAB :=
  ⟨by decide, rfl, fun _ => ⟨passes _ rfl Nat.one_pos _ rfl _, passes _ rfl Nat.one_pos _ rfl _⟩,
    fun _ => passes _ rfl Nat.one_pos _ rfl _, by decide, by decide +kernel, by decide +kernel, hR⟩

theorem reads0 (g : Glob) (q : Ptr) : ReadsInts 32 g q [] [] :=
  ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ h => nomatch h⟩

/-- **`add_then_sum_local` applies**: `a`'s array by its values, `b`'s stored bytes, in two
blocks. -/
theorem add_then_sum_local_applies :
    Applies (add_then_sum_local (w := w) pa pb Perm.full (storedBytes abMem pb (2 * 4)) [1, 2]
      [3, 4] 2#32 1#32 2#32 (by decide) rfl (by decide) hovA rfl (by decide) hovB [] abMem stAB)
      stAB := by
  concrete_applies using
    ats_pre _ [1, 2] [3, 4] (readsInts32_of_intArr b_intArrW.1 (by decide) (by decide +kernel)),
    own_ats a_intArrW b_intArrW.1 (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel)

/-- **`add_then_sum_local_same` applies**: `b` the last two `int`s of `a`'s block. -/
theorem add_then_sum_local_same_applies :
    Applies (add_then_sum_local_same (w := w) pa qb rfl (storedBytes oneMem qb (2 * 4)) [1, 2]
      [3, 4] 2#32 1#32 2#32 (by decide) rfl (by decide) hovA rfl (by decide) hovB [] oneMem stOne)
      stOne := by
  concrete_applies using
    (⟨by decide, rfl, fun _ => ⟨passes _ rfl Nat.one_pos _ rfl _, passes _ rfl Nat.one_pos _ rfl _⟩,
      fun _ => passes _ rfl Nat.one_pos _ rfl _, by decide, by decide +kernel, by decide +kernel,
      readsInts32_of_intArr b1_intArr (by decide) (by decide +kernel)⟩ :
      ATSPre oneMem pa qb [1, 2] [3, 4] (storedBytes oneMem qb (2 * 4)) stOne),
    own_ats_same a1_intArrW b1_intArr (by decide) (by decide) rfl (by decide +kernel)
      (by decide +kernel) one_avoids

/-- **`add_then_sum_local_nilB` applies**: `ys` empty, nothing of `b` owned. -/
theorem add_then_sum_local_nilB_applies :
    Applies (add_then_sum_local_nilB (w := w) pa pb [1, 2] [] rfl 2#32 1#32 0#32 (by decide) rfl
      (by decide) hovA rfl [] abMem stAB) stAB := by
  concrete_applies using ats_pre [] [1, 2] [] (reads0 _ _),
    own_ownReadsG_of_intArrW a_intArrW (by decide) (by decide +kernel)

/-- **`add_then_sum_local_nilA` applies**: `xs` empty, `b`'s stored bytes. -/
theorem add_then_sum_local_nilA_applies :
    Applies (add_then_sum_local_nilA (w := w) pa pb Perm.full (storedBytes abMem pb (2 * 4)) []
      [3, 4] rfl 0#32 1#32 2#32 rfl rfl (by decide) hovB [] abMem stAB) stAB := by
  concrete_applies using
    ats_pre _ [] [3, 4] (readsInts32_of_intArr b_intArrW.1 (by decide) (by decide +kernel)),
    own_storedInts32G_of_intArr b_intArrW.1 (by decide) (by decide +kernel)

/-- **`add_then_sum_local_nil` applies**: both arrays empty, owning nothing. -/
theorem add_then_sum_local_nil_applies :
    Applies (add_then_sum_local_nil (w := w) pa pb [] [] rfl rfl 0#32 1#32 0#32 rfl rfl [] abMem
      stAB) stAB := by
  concrete_applies using ats_pre [] [] [] (reads0 _ _)

/-- **The re-derived `add_then_sum_rel`**: `add_then_sum(a, 2, 1, b, 2)` returns `3 + 4`, writes
only `a`, which then holds `[2, 3]`. -/
example :
    wp (Module.call {} writerMod ⟨.fn 3, [.ptr (.val pa), .int 32 (.val 2#32),
        .int 32 (.val 1#32), .ptr (.val pb), .int 32 (.val 2#32)], [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val (psum [3, 4] 2))) ∧
        St.WritesOnlyR (AddAll.wset pa [1, 2]) stAB s ∧
        IntArrW s.mem 32 4 4 pa (([1, 2] : List (BitVec 32)).map (· + 1#32))) ET Orc.zero stAB [] :=
  (add_then_sum_rel pa pb [1, 2] [3, 4] 2#32 1#32 2#32 rfl (by decide) hovA rfl (by decide) hovB
    (by unfold AddAll.wset; exact WSet.avoids_single (Or.inl (by decide))) [] stAB).le_wp
    Orc.zero stAB [] ⟨rfl, by decide,
      ⟨⟨passes _ rfl Nat.one_pos _ rfl _, passes _ rfl Nat.one_pos _ rfl _⟩,
        fun _ => passes _ rfl Nat.one_pos _ rfl _⟩,
      ⟨a_intArrW, Or.inl b_intArrW.1⟩, abMem_wf, by decide +kernel, by decide +kernel⟩

/-! ## `copy_then_sums` -/

theorem cts_pre (sbs : List Byte) (xs : List (BitVec 32))
    (hR : ReadsInts 32 (globOf abMem) pb sbs xs) : CTSPre abMem pa pb xs sbs stAB :=
  ⟨by decide, rfl, fun _ => ⟨passes _ rfl Nat.one_pos _ rfl _, passes _ rfl Nat.one_pos _ rfl _⟩,
    fun _ => passes _ rfl Nat.one_pos _ rfl _, by decide, by decide +kernel, by decide +kernel, hR⟩

/-- **`copy_then_sums_local` applies**: the destination `a`'s slots whatever they hold, the source
`b`'s stored bytes. -/
theorem copy_then_sums_local_applies :
    Applies (copy_then_sums_local (w := w) pa pb Perm.full (storedBytes abMem pb (2 * 4)) [3, 4]
      2#32 (by decide) rfl (by decide) hovB (by decide) [] abMem stAB) stAB := by
  concrete_applies using
    cts_pre _ [3, 4] (readsInts32_of_intArr b_intArrW.1 (by decide) (by decide +kernel)),
    own_cts ⟨b_intArrW.1, (IntArrU.of_intArrW a_intArrW : IntArrU abMem 32 4 4 pa 2)⟩ (by decide)
      (by decide) (by decide +kernel)

/-- **`copy_then_sums_local_nil` applies**: both arrays empty, owning nothing. -/
theorem copy_then_sums_local_nil_applies :
    Applies (copy_then_sums_local_nil (w := w) pa pb [] rfl 0#32 rfl [] abMem stAB) stAB := by
  concrete_applies using cts_pre [] [] (reads0 _ _)

/-- **The re-derived `copy_then_sums_rel`**: `copy_then_sums(a, b, 2)` returns `1`, writes only
`a`, which then holds `[3, 4]`. -/
example :
    wp (Module.call {} writerMod ⟨.fn 4, [.ptr (.val pa), .ptr (.val pb), .int 32 (.val 2#32)],
        [], {}⟩ : M Ret)
      (fun r _ s _ => r = .ret (.int 32 (.val 1)) ∧ St.WritesOnlyR (Copy.wset pa [3, 4]) stAB s ∧
        IntArrW s.mem 32 4 4 pa [3, 4]) ET Orc.zero stAB [] :=
  (copy_then_sums_rel pa pb [3, 4] 2#32 rfl (by decide) (by decide) hovB [] stAB).le_wp
    Orc.zero stAB [] ⟨rfl, by decide,
      ⟨⟨passes _ rfl Nat.one_pos _ rfl _, passes _ rfl Nat.one_pos _ rfl _⟩,
        passes _ rfl Nat.one_pos _ rfl _⟩,
      ⟨b_intArrW.1, (IntArrU.of_intArrW a_intArrW : IntArrU abMem 32 4 4 pa 2)⟩, abMem_wf,
      by decide +kernel⟩

end

end BenchProofs.OwnTests.WriterCaller

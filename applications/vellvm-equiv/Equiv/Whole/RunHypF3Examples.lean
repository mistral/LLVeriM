import Equiv.Whole.RunHypF3
import Equiv.Whole.RunHypF3Align
import Equiv.Corr.Literal

/-!
# `BadInbounds`: the partial-sum mutation

`%a = alloca [10 x i32]` (40 bytes), then `getelementptr inbounds [10 x i32], ptr %a, i64 2,
i64 -10`. Vellvm's steps are `[(2, 40), (-10, 4)]`: partial sums 80, then 40. The final offset 40
is inside `[0, 40]`, but the first partial sum is not, so LLVM2Lean's `gep` (`Sem/Gep.lean:199-203`)
gives poison while Vellvm gives `%a + 40`. `gepInObject` (the condition `BadInbounds` reads)
rejects it; the earlier final-pointer-only condition accepted it.

Control: `getelementptr inbounds [10 x i32], ptr %a, i64 0, i64 5` (partial sums 0, 20) is in
bounds; all-zero indices are exempt whatever the base offset.
-/

namespace Equiv.Whole.RunHypF3Examples

open Equiv.Whole.RunHypF3 Vellvm.Numeric Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Operations.Gep
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory

/-- `[10 x i32]`. -/
def arr : dtyp := DTYPE_Array false 10 (DTYPE_Base (DTYPE_I 32))

/-- An `i64` index. -/
def i64 (k : Int) : dvalue := DVALUE_Base (DVALUE_I 64 (Integers.repr 64 (Z.ofInt k)))

/-- The steps of a successful `gep_steps`, read as integers (`[]` otherwise). -/
def stepsI (r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))) : List (Int × Int) :=
  match r with
  | .raise_ret (some l) => l.map (fun (p : Z × Z) => (p.1.toInt, p.2.toInt))
  | _ => []

/-- Vellvm's steps for the mutation's indices are `[(2, 40), (-10, 4)]`, the list `mut_bad` uses. -/
theorem steps_mut : stepsI (gep_steps arr [i64 2, i64 (-10)]) = [(2, 40), (-10, 4)] := by
  decide +kernel

/-- Vellvm's steps for the control's indices are `[(0, 40), (5, 4)]`, the list `ctl_ok` uses. -/
theorem steps_ctl : stepsI (gep_steps arr [i64 0, i64 5]) = [(0, 40), (5, 4)] := by
  decide +kernel

/-- **Mutation**: out of bounds at the first partial sum (80 > 40), so `BadInbounds`. -/
theorem mut_bad : gepInObject false false 0 40 [(Z.ofInt 2, Z.ofInt 40), (Z.ofInt (-10), Z.ofInt 4)] = false := by
  decide +kernel

/-- The final offset alone (`2·40 − 10·4 = 40`) is in `[0, 40]`: the old condition missed it. -/
theorem mut_final_in : (0 : Int) ≤ 2 * 40 + (-10) * 4 ∧ 2 * 40 + (-10) * 4 ≤ (40 : Int) := by decide

/-- **Control**: in bounds. -/
theorem ctl_ok : gepInObject false false 0 40 [(Z.ofInt 0, Z.ofInt 40), (Z.ofInt 5, Z.ofInt 4)] = true := by
  decide +kernel

/-- A base already out of bounds (offset 44) that the indices bring back (`-1`): Bad. -/
theorem base_out_bad : gepInObject false false 44 40 [(Z.ofInt (-1), Z.ofInt 4)] = false := by
  decide +kernel

/-- All-zero indices are exempt. -/
theorem allZero_ok : gepInObject false true 44 40 [(Z.ofInt 0, Z.ofInt 40)] = true := by
  decide +kernel

/-- Under `nuw`, the unsigned reading counts: index `-1` read as `2^64 - 1`. -/
theorem nuw_bad : gepInObject true false 4 40 [(Z.ofInt (-1), Z.ofInt 4)] = false := by
  decide +kernel
theorem nuw_off : gepInObject false false 4 40 [(Z.ofInt (-1), Z.ofInt 4)] = true := by
  decide +kernel

/-! ## `BadAlign` on D-0009

`differences/D-0009.ll`: `%p = alloca i32, align 4`, `store i32 5, ptr %p, align 4`,
`%v = load i32, ptr %p, align 8`. In the run, `%p` is the base of its block (offset 0) and the log
records `declAlign = 4`. `BadAlign`'s condition is `k ∣ le.align ∧ k ∣ addr - le.base`, which is
LLVM2Lean's `alignsAt`. The load has `k = 8`, and `8 ∤ 4`, so the load's position is `BadAlign`
and D-0009 violates `AlignedRun`. The store (`k = 4`) passes. The aligned control (the load with
`align 4`) passes at every access. The alignments are read from Vellvm's own AST of the file.
The run-level instance is a `Reach` position at the load. -/

/-- Vellvm's program of `differences/D-0009.ll`. -/
def d0009 : Equiv.Corr.VProg := vellvm_prog% "differences/D-0009.v.ast"

/-- The code of `@main`'s entry block. -/
def code9 : List (Vellvm.Syntax.LLVMAst.instr_id × Vellvm.Syntax.LLVMAst.instr dtyp) :=
  (d0009.m_definitions.head?.map fun d =>
    (d.df_instrs.blks.head?.map fun b => b.blk_code.map Prod.fst).getD []).getD []

/-- The `alloca`'s `declAlign`, then each access's `accAlign`, in order. -/
def aligns (c : List (Vellvm.Syntax.LLVMAst.instr_id × Vellvm.Syntax.LLVMAst.instr dtyp)) : List N :=
  c.filterMap fun
    | (_, .INSTR_Alloca t anns) => some (declAlign t anns)
    | (_, .INSTR_Load t _ anns) => some (accAlign t anns)
    | (_, .INSTR_Store (t, _) _ anns) => some (accAlign t anns)
    | _ => none

/-- D-0009: `alloca` align 4, `store` align 4, `load` align 8. -/
theorem aligns_d0009 : aligns code9 = [4, 4, 8] := by decide +kernel

/-- **Mutation**: the load (`k = 8`, offset 0, block align 4) fails `BadAlign`'s condition. -/
theorem d0009_load_bad : ¬ ((8 : Nat) ∣ 4 ∧ (8 : Int) ∣ 0) := by decide

/-- The store (`k = 4`) passes. -/
theorem d0009_store_ok : (4 : Nat) ∣ 4 ∧ (4 : Int) ∣ 0 := by decide

/-- **Control** (align 4 / align 4): the load with `k = 4` passes. -/
theorem ctl_align4_ok : (4 : Nat) ∣ 4 ∧ (4 : Int) ∣ 0 := by decide

/-! ## `MemBound`

Mutation: `%a = alloca [2^47 x i8]` then `ret 0` (the D-0048 shape): the request `2^47` bytes is
over `BV = 2^21`, so `AllocOk` fails at the `alloca`'s position, read from the request alone
before Vellvm allocates (Vellvm cannot finish a per-byte allocation of `2^47` bytes). Instance: a
small `alloca i32` at an empty memory is within all three bounds. -/

/-- `[2^47 x i8]` (`2^47 = 140737488355328`). -/
def big : dtyp := DTYPE_Array false 140737488355328 (DTYPE_Base (DTYPE_I 8))

theorem big_size : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp big = 140737488355328 := by
  decide +kernel

/-- **Mutation**: `alloca [2^47 x i8]` (one element) breaks `AllocOk` at any live count. -/
theorem big_not_allocOk (live : Nat) (addr : Int) :
    ¬ AllocOk live ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp big).toNat
      (declAlign big []).toNat addr := by
  rw [big_size]; intro h; have h2 := h.2.1
  have hB : BV = 2 ^ 21 := by decide +kernel
  have hr : ((1 : N) * 140737488355328).toNat = 2 ^ 47 := by decide +kernel
  rw [hB, hr] at h2; omega

/-- **Instance**: `alloca i32` at an empty memory is within the budget. -/
theorem i32_allocOk :
    AllocOk 0 ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
      (DTYPE_Base (DTYPE_I 32))).toNat (declAlign (DTYPE_Base (DTYPE_I 32)) []).toNat 4 := by
  decide +kernel

/-- **Instance** (conjunct 4): Vellvm's first address at an empty memory is `pad_to al 1`; for
`al = 4` it is `4`, far below `2^62`. -/
theorem nextAddr_empty_4 :
    (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      (Std.TreeMap.empty : Vellvm.Utils.IntMaps.IntMap Nat) 4).toInt = 4 := by
  have h : Vellvm.Utils.IntMaps.IM_greatest_key
      (Std.TreeMap.empty : Vellvm.Utils.IntMaps.IntMap Nat) = none := by
    simp [Vellvm.Utils.IntMaps.IM_greatest_key]
  simp only [Vellvm.Semantics.Handlers.Memory.next_key_with_alignment, h]
  decide +kernel

/-- **Mutation** (conjunct 4): a small `alloca i32`, within the live-byte
budget, at a Vellvm address `2^62` (left by alignment gaps and popped frames) breaks `AllocOk`. -/
theorem addr_not_allocOk :
    ¬ AllocOk 0 ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp
      (DTYPE_Base (DTYPE_I 32))).toNat (declAlign (DTYPE_Base (DTYPE_I 32)) []).toNat (2 ^ 62) := by
  decide +kernel

/-! ## G1: flagged geps without `inbounds` (D-0020)

`BadInbounds` reads every gep flagged `inbounds`, `nusw` or `nuw` (`gepFlagged`).
Mutation: `getelementptr nusw [10 x i32], ptr %a, i64 0, i64 11` (offset 44 of 40) is flagged and
out of its object. Control: the same gep with no flag is not flagged, so it is never
`BadInbounds`. -/

open Vellvm.Syntax.LLVMAst in
/-- `nusw` alone is flagged. -/
theorem nusw_flagged : gepFlagged (mk_gep_flags false true false) = true := by decide

open Vellvm.Syntax.LLVMAst in
/-- `nuw` alone is flagged. -/
theorem nuw_flagged : gepFlagged (mk_gep_flags false false true) = true := by decide

open Vellvm.Syntax.LLVMAst in
/-- **Control**: a flagless gep is not flagged. -/
theorem flagless_not_flagged : gepFlagged (mk_gep_flags false false false) = false := by decide

/-- Vellvm's steps for `i64 0, i64 11` on `[10 x i32]` are `[(0, 40), (11, 4)]`. -/
theorem steps_nusw : stepsI (gep_steps arr [i64 0, i64 11]) = [(0, 40), (11, 4)] := by
  decide +kernel

/-- **Mutation** (G1): the `nusw` gep `0, 11` leaves `[0, 40]` (44), so it is `BadInbounds` now
that every flagged gep is read. -/
theorem nusw_mut_bad : gepInObject false false 0 40 [(Z.ofInt 0, Z.ofInt 40), (Z.ofInt 11, Z.ofInt 4)] = false := by
  decide +kernel

/-! ## G2: access past Vellvm's allocation (D-0026, `BadAllocEnd`)

`%p = alloca <3 x i8>`, a flagless `getelementptr i8, ptr %p, i64 3`, then `store i8 7` there.
Vellvm logs `1 · Store_size <3 x i8> = 3` bytes and gives UB at offset 3. LLVM2Lean's block has
the alloc size, 4, so the store succeeds. The gep is flagless, so it is not `BadInbounds`; the
store is `BadAllocEnd`. Instance: `store i8` at offset 2 is inside. -/

/-- `<3 x i8>`. -/
def v3i8 : dtyp := DTYPE_Array true 3 (DTYPE_Base (DTYPE_I 8))

/-- Vellvm's store size of `<3 x i8>` is 3 bytes (what `alloca` logs and allocates). -/
theorem v3i8_store : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp v3i8 = 3 := by
  decide +kernel

/-- `i8` is one byte. -/
theorem i8_store : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8)) = 1 := by
  decide +kernel

/-- **Mutation** (G2): one byte at offset 3 of a 3-byte allocation is outside, so `BadAllocEnd`. -/
theorem d0026_vec_bad : inAlloc 3 1 3 = false := by decide

/-- **Instance**: one byte at offset 2 is inside. -/
theorem d0026_vec_ok : inAlloc 2 1 3 = true := by decide

/-- **Instance**: an `i32` at offset 0 of `alloca i32` is inside. -/
theorem i32_access_ok : inAlloc 0 4 4 = true := by decide

/-! ### Zero-size blocks use up no address

`AllocOk` bounds raw live bytes, with no block count and no `max size 1`: LLVM2Lean's
`Layout.Disjoint` (`IR/Memory/Layout.lean:74-76`) is `s = 0 ∨ r.size = 0 ∨ …`, so a zero-size block
blocks no candidate address (`PlaceOk.count_blocked`, case `r.size = 0`). The corollary below is
`PlaceOk.alloca_ne_oom` at a memory holding `2^23` alive zero-size stack blocks (twice
`PlaceOk.B`), in a fresh frame: a 4-byte `alloca` there is still not `oom`. No mutation exists, since
`alloc_ne_oom` holds for every memory. -/

section ZeroSize
open LLVM2Lean LLVM2Lean.IR Equiv.Ops.PlaceOk

/-- An alive zero-size stack block. -/
def zblk : BlockMeta := { size := 0, align := 1, addr := 4096, kind := .stack, live := .alive }

/-- The empty memory with `n` alive zero-size blocks, and a frame pushed. -/
def zeros (n : Nat) : Mem := ({ Mem.empty with blocks := Array.replicate n zblk } : Mem).pushFrame

theorem liveBytes_zeros (n : Nat) : liveBytes (zeros n) = 0 := by
  simp [liveBytes, total, zeros, Mem.pushFrame, Mem.occupied, zblk, BlockMeta.range]

/-- Any number of zero-size blocks leaves a 4-byte `alloca` not `oom`. -/
theorem zeros_alloca_ne_oom (n : Nat) (d : Bool) (c : Nat) :
    (zeros n).alloca 4 4 d c ≠ .error .oom :=
  alloca_ne_oom _ d c (by rw [liveBytes_zeros]; decide) (by decide)

/-- **Corollary** at `2^23` zero-size blocks (`2 · PlaceOk.B`): no block count is needed. -/
theorem zeros_2p23_alloca_ne_oom (d : Bool) (c : Nat) :
    (zeros (2 ^ 23)).alloca 4 4 d c ≠ .error .oom :=
  zeros_alloca_ne_oom _ d c

end ZeroSize

/-! ## D-0050 (`VAlignFails`): `alloca {i8}` then `load i8, ptr %p, align 8`

Vellvm's declared alignment of `{i8}` is 1, so its log entry has `le.align = 1` (here at the odd
base 4097). The load (`k = 8`, offset 0) fails `BadAlign`'s condition (`8 ∤ 1`), so `AlignedRun`
excludes the program, and Vellvm's own check fails there too (`d0050_vfails`): excused, not a
gap. Control: the same load at `align 1` passes Vellvm's check through `ptrAligned_of_log`. -/
open Vellvm.Syntax.LLVMAst Vellvm.Semantics.Interfaces.Pointer

def sI8 : dtyp := DTYPE_Struct false [DTYPE_Base (DTYPE_I 8)]
def a8 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8))
def a1 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))
/-- Vellvm's declared alignment of `alloca {i8}` is 1. -/
theorem d0050_declAlign : declAlign sI8 [] = 1 := by decide +kernel
theorem d0050_acc8 : accAlign (DTYPE_Base (DTYPE_I 8)) [a8] = 8 := by decide +kernel
theorem d0050_acc1 : accAlign (DTYPE_Base (DTYPE_I 8)) [a1] = 1 := by decide +kernel
/-- **Instance (excluded)**: the `align 8` load at offset 0 of the 1-aligned entry is `BadAlign`. -/
theorem d0050_bad : ¬ ((8 : N).toNat ∣ (1 : N).toNat ∧ ((8 : N).toNat : Int) ∣ (Z.ofInt 4097).toInt - (Z.ofInt 4097).toInt) := by decide +kernel
/-- Vellvm's check fails there too (`VAlignFails`'s condition). -/
theorem d0050_vfails : ptr_aligned_to ((Z.ofInt 4097, some [1]) : ptr) 8 = false := by decide +kernel
/-- **Control** (`align 1`): passes Vellvm's check, via `ptrAligned_of_log`. -/
theorem d0050_ctl : ptr_aligned_to ((Z.ofInt 4097, some [1]) : ptr) 1 = true :=
  ptrAligned_of_log _ 1 ⟨Z.ofInt 4097, 1, 1⟩ (fun _ => by decide +kernel) (by decide) (by decide +kernel)


/-! ## The log only grows (`LogExt`)

Two `alloca`s at the fresh ids 1 and 2 (Vellvm's `next_provenance` of 0, then of 1): the second
entry extends the log, so both stay logged (`logExt_two`). The logged-at-a-used-id mutation (the
second `alloca` also at id 1) overwrites the first entry, so `LogExt` fails (`not_logExt_reuse`);
`logAfter_ext`'s freshness premise is what rules it out. -/
section LogExtEx

def leA : LogE := ⟨Z.ofInt 4096, 4, 4⟩
def leB : LogE := ⟨Z.ofInt 4104, 8, 8⟩
def logAdd (log : N → Option LogE) (aid : N) (le : LogE) : N → Option LogE :=
  fun a => if a = aid then some le else log a
def log1 : N → Option LogE := logAdd (fun _ => none) 1 leA
def log2 : N → Option LogE := logAdd log1 2 leB

/-- The ids are Vellvm's fresh ones: `next_provenance 0 = 1`, `next_provenance 1 = 2`. -/
theorem logExt_ids : @Eq N (Vellvm.Semantics.Interfaces.Provenance.next_provenance (0 : N)) 1 ∧
    @Eq N (Vellvm.Semantics.Interfaces.Provenance.next_provenance (1 : N)) 2 := by decide +kernel

theorem n12 : (1 : N) ≠ 2 := by decide +kernel

/-- **Instance**: after two fresh `alloca`s both are logged, and each log extends the previous. -/
theorem logExt_two : LogExt (fun _ => none) log1 ∧ LogExt log1 log2 ∧
    log2 1 = some leA ∧ log2 2 = some leB := by
  refine ⟨fun _ _ h => (by cases h), fun a le h => ?_, ?_, ?_⟩
  · by_cases ha : a = 1
    · subst ha; simpa [log2, logAdd, n12] using h
    · simp [log1, logAdd, ha] at h
  · simp [log2, log1, logAdd, n12]
  · simp [log2, logAdd]

/-- **Mutation**: a second `alloca` logged at the used id 1 overwrites the first entry. -/
theorem not_logExt_reuse : ¬ LogExt log1 (logAdd log1 1 leB) := by
  intro h
  have := h 1 leA (by simp [log1, logAdd])
  simp [logAdd, leA, leB] at this
  revert this; decide +kernel

end LogExtEx


/-! ## G3: `inbounds` off a null-provenance address (`BadInboundsNull`)

`%q = getelementptr i8, ptr null, i64 5` (flagless: Vellvm and LLVM2Lean both give address 5 with
empty provenance, `PtrRel.nullBlock 5`), then `%r = getelementptr inbounds i8, ptr %q, i64 1`.
Vellvm checks `inbounds` only at address 0 (`gep_flags_violated`), so `%r` is `(6, some [])`;
LLVM2Lean's base is in the null block, out of every object, so `inbounds` gives poison. That is
`BadInboundsNull` (the `GepExcused` second disjunct). Controls: the same `inbounds`
gep at address 0 is poison in Vellvm too (and `a ≠ 0` fails), a flagless or `nusw`-only gep is not
`inbounds`, and all-zero indices are exempt. -/

section G3
open Vellvm.Syntax.LLVMAst

/-- `i8`. -/
def i8T : dtyp := DTYPE_Base (DTYPE_I 8)

/-- Vellvm's `gep` result as an address with empty provenance, `none` for poison or anything else. -/
def gepAddrNoprov (fl : gep_flags) (a : Int) (vs : List dvalue) : Option Int :=
  match eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, some [])) vs with
  | .raise_ret (DVALUE_Base (DVALUE_Pointer (b, some []))) => some b.toInt
  | _ => none

/-- Whether Vellvm's `gep` result is poison. -/
def gepPoison (fl : gep_flags) (a : Int) (vs : List dvalue) : Bool :=
  match eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, some [])) vs with
  | .raise_ret (DVALUE_Base DVALUE_Poison) => true
  | _ => false

/-- The first, flagless gep off `null` gives `(5, some [])` in Vellvm. -/
theorem g3_first : gepAddrNoprov gep_no_flags 0 [i64 5] = some 5 := by decide +kernel

/-- **Mutation** (Vellvm side): `inbounds` off `(5, some [])` by 1 is defined, `(6, some [])`. -/
theorem g3_inb_value : gepAddrNoprov (mk_gep_flags true false false) 5 [i64 1] = some 6 := by
  decide +kernel

/-- **Mutation** (the clause's conditions): `inbounds`, address `5 ≠ 0`, Vellvm's steps exist and
the indices are not all zero, so the gep is `BadInboundsNull`. -/
theorem g3_mut_conds :
    (mk_gep_flags true false false).gep_inbounds = true ∧ (Z.ofInt 5).toInt ≠ 0 ∧
    stepsI (gep_steps i8T [i64 1]) = [(1, 1)] ∧
    ([i64 1].all fun w => gep_index w == some 0) = false := by
  refine ⟨rfl, by decide, by decide +kernel, by decide +kernel⟩

/-- The steps of a successful `gep_steps` (`[]` otherwise). -/
def stepsOf (r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))) : List (Z × Z) :=
  match r with
  | .raise_ret (some l) => l
  | _ => []

/-- Whether `gep_steps` succeeded. -/
def stepsOk (r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))) : Bool :=
  match r with
  | .raise_ret (some _) => true
  | _ => false

theorem eq_stepsOf {r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))} (h : stepsOk r = true) :
    r = .raise_ret (some (stepsOf r)) := by
  unfold stepsOk at h; split at h <;> first | rfl | cases h

/-- **Mutation** (at a position): a position whose head is `%r = getelementptr inbounds i8, ptr %q,
i64 1`, with `%q` evaluating to `(5, some [])` and the index to `1`, is `BadInbounds`. -/
theorem g3_mut_bad {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c)
    (he : EvalTo F (some DTYPE_Pointer) e x.st (Equiv.Ops.vptr (Z.ofInt 5, some [])))
    (hi : EvalTo F (some (DTYPE_Base (DTYPE_I 64))) ie x.st (i64 1)) : BadInbounds F x := by
  have hok : stepsOk (gep_steps i8T [i64 1]) = true := by decide +kernel
  have hs := eq_stepsOf hok
  refine Or.inr ⟨id, _, i8T, _, e, _, md, c, Z.ofInt 5, [i64 1], _, hc, rfl, he, by decide,
    rfl, ?_, hs, by decide +kernel⟩
  intro ie' w hm
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  exact hi

/-- **Control** (at a position): the same position with a flagless gep at its head is not
`BadInboundsNull`, whatever `%q` evaluates to. -/
theorem g3_ctl_flagless_pos {F : FTab} {x : VPos} {id : raw_id} {e ie : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr gep_no_flags i8T
      (DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: c) : ¬ BadInboundsNull F x := by
  rintro ⟨id', fl, t, du, e', idxs, md', c', a, vs, steps, h, hinb, -⟩
  rw [hc] at h; cases h; cases hinb

/-- **Control** (address 0): the same `inbounds` gep off `null` is poison in Vellvm as well, so it
is not a deviation; the clause's `a ≠ 0` excludes it. -/
theorem g3_ctl_null : gepPoison (mk_gep_flags true false false) 0 [i64 1] = true := by
  decide +kernel

/-- **Control** (flagless): defined in Vellvm, and not `inbounds`, so not `BadInboundsNull`. -/
theorem g3_ctl_flagless :
    gepAddrNoprov gep_no_flags 5 [i64 1] = some 6 ∧ gep_no_flags.gep_inbounds = false := by
  refine ⟨by decide +kernel, rfl⟩

/-- **Control** (`nusw` alone): not `inbounds`, so not `BadInboundsNull`; LLVM2Lean's `nusw` gives
poison only on a wrap, where Vellvm agrees. -/
theorem g3_ctl_nusw : (mk_gep_flags false true false).gep_inbounds = false := rfl

/-- **Control** (all-zero indices): exempt. -/
theorem g3_ctl_zero : ([i64 0].all fun w => gep_index w == some 0) = true := by decide +kernel

end G3

end Equiv.Whole.RunHypF3Examples

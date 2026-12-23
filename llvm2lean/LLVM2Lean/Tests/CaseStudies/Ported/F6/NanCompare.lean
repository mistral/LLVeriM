import LLVM2Lean.Tests.CaseStudies.F6.NanCompareIR
import LLVM2Lean.Kit.Arrays.Frame
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Writers64
import LLVM2Lean.IR.Own.Float
import LLVM2Lean.Tests.Bench.B2.Common

/-!
# F6 `nan_compare`, ported: `isort` over owned memory (target `isort_nan_spec`)

The card (`LLVM2Lean/Tests/CaseStudies/F6/NanCompare.lean`; the module `ncMod` and the list-level loop are in
`LLVM2Lean/Tests/CaseStudies/F6/NanCompareIR.lean`) states `isortL_nan` and `isort_nan_spec` and reads both from
here. `isort` is proved over owned memory, with no whole-state proof underneath; the list-level loop
is restated (`olt`, `inner`, `outer`, `isortL`) and checked against the IR module's in
`PortCheck`.

**The native contract** (`isort_local`): a local triple through `stL`, proved by `llvm_lvcgen`
block by block. The entry (`ltripleL_enterFn`) roots `%v` (`isortArg a s₀`) and pushes the
activation of `memory(argmem: readwrite)`, so each load's and store's effect check is the access
policy's request (`ltripleL_checkInstEffect_pol`), which the activation and the caller's let pass
with the policy state unchanged (`WriterInvG`); the `ret` pops the frame
(`ltripleL_popFrame_keptG`). The array of doubles is owned in full by its values
(`ownReadsG m₀ 64 p Perm.full .write 8 v`: the bytes stored there, whatever they are, read as the
64-bit patterns `v`, with every element's write guard), and the loads and stores of `double` go
through it (`ltripleL_loadInt64R`, `ltripleL_storeDoubleR`, `IR/Own/Writers64.lean`). `fcmp olt` on
the loaded bits is `FCmpPred.olt.bits`, deterministic, with no poison (`IR/Own/Float.lean`), so a
NaN operand makes it false and the walk keeps that case. The cut map (`cutL`) holds, at
`%for.body`, the array `v` with `outer (L - i + 1) v i = isortL xs`; at `%land.rhs`, the array `w`
at position `k` with `Rest` (what the outer loop does once `inner x w k` placed `x`); at
`%while.body` the same with `y = w[k-1]` and `olt x y`; at `%while.end` the slot `j`. The measure
(`μ`) is the outer loop's remaining steps times `2 L + 8`, then the inner position. Each loop block
first fixes the cut map's witnesses, so that the facts on its counters (`add nsw … -1` not
overflowing, the exit test on the counter) decide the walk's branches. An empty array has its own
contract, owning nothing (`isort_local_nil`).

**The original statements** (`isort_rel`, `isort_nan_spec`): from the two contracts, with `Mem.Wf`
at the call (`triple_of_writer64R`: the frame is exact at the call, so the call writes only the
array's range and keeps the caller's stack, and the array by its values is writable again).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open BenchProofs.B2 LLVMKit.Arrays MProp

namespace CaseStudies.Ported.F6.NanCompare

open CaseStudies.F6.NanCompare (ncMod ncMod.f2)

abbrev olt (x y : BitVec 64) : Bool := FCmpPred.olt.bits .double x y

/-- The inner loop at `k` (`%land.rhs`'s `%indvars.iv30`): compare `x` with `v[k-1]`; while
smaller, shift it to `k` and go on; the final array and `x`'s slot. -/
def inner (x : BitVec 64) : List (BitVec 64) → Nat → List (BitVec 64) × Nat
  | v, 0 => (v, 0)
  | v, k + 1 => if olt x (v.getD k 0) then inner x (v.set (k + 1) (v.getD k 0)) k else (v, k + 1)

/-- The outer loop from `i`, with fuel. -/
def outer : Nat → List (BitVec 64) → Nat → List (BitVec 64)
  | 0, v, _ => v
  | f + 1, v, i =>
    if i < v.length then
      let x := v.getD i 0
      let r := inner x v i
      outer f (r.1.set r.2 x) (i + 1)
    else v

/-- `isort` on a list, as the `-O1` loop runs it (`fcmp olt`). -/
def isortL (v : List (BitVec 64)) : List (BitVec 64) := outer v.length v 1

/-- `3.0, 1.0, 2.0, 0.5`. -/
abbrev d3 : BitVec 64 := 0x4008000000000000#64
abbrev d1 : BitVec 64 := 0x3FF0000000000000#64
abbrev d2 : BitVec 64 := 0x4000000000000000#64
abbrev dh : BitVec 64 := 0x3FE0000000000000#64

/-- **`isort_nan_spec`, list level** (the original's headline, restated): for every NaN `a`, `b`,
insertion sort by `fcmp olt` of `{3, 1, a, 2, 0.5, b}` gives `{1, 3, a, 0.5, 2, b}`. -/
theorem isortL_nan (a b : BitVec 64) (ha : FP.isNaN .double a = true)
    (hb : FP.isNaN .double b = true) :
    isortL [d3, d1, a, d2, dh, b] = [d1, d3, a, dh, d2, b] := by
  have h13 : olt d1 d3 = true := by decide
  have hh2 : olt dh d2 = true := by decide
  have ha3 : olt a d3 = false := FCmpPred.bits_nan_left ha
  have h2a : olt d2 a = false := FCmpPred.bits_nan_right ha
  have hha : olt dh a = false := FCmpPred.bits_nan_right ha
  have hb2 : olt b d2 = false := FCmpPred.bits_nan_left hb
  simp [isortL, outer, inner, h13, hh2, ha3, h2a, hha, hb2]

section Arith

/-- `add nsw i64 %k, -1` does not overflow for `1 ≤ k < 2⁶³`. -/
theorem saddOverflow_m1 (k : BitVec 64) (h1 : 1 ≤ k.toNat) (h : k.toNat < 2 ^ 63) :
    k.saddOverflow 18446744073709551615#64 = false := by
  have hk : k.toInt = k.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hm : (18446744073709551615#64).toInt = -1 := by simp [BitVec.toInt]
  simp only [BitVec.saddOverflow, hk, hm]; simp; omega

/-- `k - 1` for `1 ≤ k`. -/
theorem toNat_add_m1 (k : BitVec 64) (h1 : 1 ≤ k.toNat) :
    (k + 18446744073709551615#64).toNat = k.toNat - 1 := by
  have e : k + 18446744073709551615#64 = k - 1#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h1)]
  simp

/-- `inner` stops at `k ≥ 1` when `x` is not below `w[k-1]`. -/
theorem inner_stop {x : BitVec 64} {w : List (BitVec 64)} {k : Nat} (hk : 1 ≤ k)
    (h : olt x (w.getD (k - 1) 0) = false) : inner x w k = (w, k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [inner]; simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- `inner` shifts `w[k-1]` to `k` and goes on at `k - 1` when `x` is below it. -/
theorem inner_shift {x : BitVec 64} {w : List (BitVec 64)} {k : Nat} (hk : 1 ≤ k)
    (h : olt x (w.getD (k - 1) 0) = true) :
    inner x w k = inner x (w.set k (w.getD (k - 1) 0)) (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  rw [inner]; simp only [h, ↓reduceIte]

end Arith

section
variable [Who]

/-- What is left of the outer loop once its step `i` has placed `x` by `r` (array, slot). -/
def Rest (xs : List (BitVec 64)) (x : BitVec 64) (i : Nat) (r : List (BitVec 64) × Nat) : Prop :=
  outer (xs.length - i) (r.1.set r.2 x) (i + 1) = isortL xs

/-- The contract's postcondition: `isortL xs` in the array, written only there. -/
abbrev Post (s₀ : St) (a : Ptr) (xs : List (BitVec 64)) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (arrWSet a xs.length 8) s₀ s ∧
    IntArrW s.mem 64 8 8 a (isortL xs)

/-- The termination measure: the outer loop's remaining steps, then the inner position. Labels
(`ncMod.labels_f2`): 0 `%entry`, 1 `%for.body.preheader`, 2 `%for.body`, 3 `%land.rhs`,
4 `%while.body`, 5 `%while.end`, 6 `%for.cond.cleanup`. -/
def μ (N : Nat) : Label × Env → Nat
  | (0, _) => N * (2 * N + 8) + 2 * N + 8
  | (1, _) => (N - 1) * (2 * N + 8) + 7
  | (2, ρ) => (N - Val.natD (ρ.getD 4 .unit)) * (2 * N + 8) + 2 * Val.natD (ρ.getD 4 .unit) + 4
  | (3, ρ) => (N - Val.natD (ρ.getD 4 .unit)) * (2 * N + 8) + 2 * Val.natD (ρ.getD 7 .unit) + 3
  | (4, ρ) => (N - Val.natD (ρ.getD 4 .unit)) * (2 * N + 8) + 2 * Val.natD (ρ.getD 7 .unit) + 2
  | (5, ρ) => (N - Val.natD (ρ.getD 4 .unit)) * (2 * N + 8) + 1
  | _ => 0

end

/-- A list of at most one element is sorted. -/
theorem isortL_short {xs : List (BitVec 64)} (h : xs.length ≤ 1) : isortL xs = xs := by
  unfold isortL
  match xs, h with
  | [], _ => rfl
  | [x], _ => simp [outer]

/-- One outer step at `i < |v|`. -/
theorem outer_step {v : List (BitVec 64)} {i f : Nat} (h : i < v.length) :
    outer (f + 1) v i =
      outer f ((inner (v.getD i 0) v i).1.set (inner (v.getD i 0) v i).2 (v.getD i 0)) (i + 1) := by
  simp only [outer, h, ↓reduceIte]

/-- The outer loop past the end. -/
theorem outer_end {v : List (BitVec 64)} {i : Nat} (h : v.length ≤ i) : outer 1 v i = v := by
  simp [outer, Nat.not_lt.mpr h]

/-- An element's byte offset, back to its index. -/
theorem mul8_div8 (k : Nat) : k * 8 / 8 = k := by omega

theorem μ_entry_pre {N : Nat} {ρ ρ' : Env} : μ N (1, ρ') < μ N (0, ρ) := by
  simp only [μ]; have := Nat.mul_le_mul_right (2 * N + 8) (Nat.sub_le N 1); omega

theorem μ_entry_cleanup {N : Nat} {ρ ρ' : Env} : μ N (6, ρ') < μ N (0, ρ) := by
  simp only [μ]; omega

theorem μ_pre_body {N : Nat} {ρ ρ' : Env} (h : ρ'.getD 4 .unit = .int 64 (.val 1#64)) :
    μ N (2, ρ') < μ N (1, ρ) := by
  simp only [μ, h, Val.natD_int]; simp

theorem μ_body_land {N : Nat} {ρ ρ' : Env} {i : BitVec 64} (h4 : ρ.getD 4 .unit = .int 64 (.val i))
    (h4' : ρ'.getD 4 .unit = .int 64 (.val i)) (h7 : ρ'.getD 7 .unit = .int 64 (.val i)) :
    μ N (3, ρ') < μ N (2, ρ) := by
  simp only [μ, h4, h4', h7, Val.natD_int]; omega

theorem μ_3_4 {N : Nat} {ρ ρ' : Env} (h4 : ρ'.getD 4 .unit = ρ.getD 4 .unit)
    (h7 : ρ'.getD 7 .unit = ρ.getD 7 .unit) : μ N (4, ρ') < μ N (3, ρ) := by
  simp only [μ, h4, h7]; omega

theorem μ_3_5 {N : Nat} {ρ ρ' : Env} (h4 : ρ'.getD 4 .unit = ρ.getD 4 .unit) :
    μ N (5, ρ') < μ N (3, ρ) := by
  simp only [μ, h4]; omega

theorem μ_4_3 {N : Nat} {ρ ρ' : Env} (h4 : ρ'.getD 4 .unit = ρ.getD 4 .unit)
    (h7 : Val.natD (ρ'.getD 7 .unit) + 1 = Val.natD (ρ.getD 7 .unit)) :
    μ N (3, ρ') < μ N (4, ρ) := by
  simp only [μ, h4]; omega

theorem μ_4_5 {N : Nat} {ρ ρ' : Env} (h4 : ρ'.getD 4 .unit = ρ.getD 4 .unit) :
    μ N (5, ρ') < μ N (4, ρ) := by
  simp only [μ, h4]; omega

theorem μ_end_cleanup {N : Nat} {ρ ρ' : Env} : μ N (6, ρ') < μ N (5, ρ) := by
  simp only [μ]; omega

theorem μ_end_body {N : Nat} {ρ ρ' : Env} {i : BitVec 64} (h4 : ρ.getD 4 .unit = .int 64 (.val i))
    (h4' : ρ'.getD 4 .unit = .int 64 (.val (i + 1#64))) (hi1 : (i + 1#64).toNat = i.toNat + 1)
    (hlt : i.toNat < N) : μ N (2, ρ') < μ N (5, ρ) := by
  simp only [μ, h4, h4', Val.natD_int, hi1]
  have : N - i.toNat = (N - (i.toNat + 1)) + 1 := by omega
  rw [this, Nat.add_mul, Nat.one_mul]; omega

/-! ## The native contract -/

-- The measure is unfolded only where a proof asks for it (`simp only [μ]`).
attribute [local irreducible] μ

section
variable [Who]

/-- The cut map at `%for.body` (step `i` of the outer loop), the array holding `v`. -/
def cutBody (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64)) (n : BitVec 32)
    (ρ : Env) : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun _ s _ r => ∃ c i v, (ρ = #[.ptr (.val p), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i)] ∧ 1 ≤ i.toNat ∧ i.toNat < xs.length ∧
      v.length = xs.length ∧ outer (xs.length - i.toNat + 1) v i.toNat = isortL xs) ∧
    WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 v r

/-- The cut map at `%land.rhs` (the inner loop at `k`, `x` taken out of slot `i`), the array
holding `w`. -/
def cutLand (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64)) (n : BitVec 32)
    (ρ : Env) : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun _ s _ r => ∃ c i q x k w, (ρ = #[.ptr (.val p), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), q, .int 64 (.val x), .int 64 (.val k)] ∧
      1 ≤ k.toNat ∧ k.toNat ≤ i.toNat ∧ i.toNat < xs.length ∧ w.length = xs.length ∧
      Rest xs x i.toNat (inner x w k.toNat)) ∧
    WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 w r

/-- The cut map at `%while.body` (the shift of `y = w[k-1]`, below `x`, to `k`). -/
def cutShift (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64)) (n : BitVec 32)
    (ρ : Env) : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun _ s _ r => ∃ c i q x k k' q' y e w, (ρ = #[.ptr (.val p), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), q, .int 64 (.val x), .int 64 (.val k),
      .int 64 (.val k'), q', .int 64 (.val y), e] ∧ k'.toNat + 1 = k.toNat ∧
      k.toNat ≤ i.toNat ∧ i.toNat < xs.length ∧ w.length = xs.length ∧ y = w.getD k'.toNat 0 ∧
      olt x y = true ∧ Rest xs x i.toNat (inner x w k.toNat)) ∧
    WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 w r

/-- The cut map at `%while.end` (`x` goes to slot `j`), the array holding `u`. -/
def cutEnd (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64)) (n : BitVec 32)
    (ρ : Env) : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event :=
  fun _ s _ r => ∃ c i q x d₇ d₈ d₉ d₁₀ d₁₁ j u, (ρ = #[.ptr (.val p), .int 32 (.val n), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i), q, .int 64 (.val x), d₇, d₈, d₉, d₁₀,
      d₁₁, .int 64 (.val j)] ∧ 1 ≤ i.toNat ∧ i.toNat < xs.length ∧ j.toNat ≤ i.toNat ∧
      u.length = xs.length ∧ Rest xs x i.toNat (u, j.toNat)) ∧
    WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 u r

/-- **The cut map inside the call**, the array by its values off the snapshot `m₀`, `p` the
pointer the body received: the environment, the loop facts, the writer's state facts
(`WriterInvG`) and the array owned in full with its write guards. -/
def cutL (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64)) (n : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p), .int 32 (.val n)] ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 xs r
  | (1, ρ), _, s, _, r => ((∃ c, ρ = #[.ptr (.val p), .int 32 (.val n), c]) ∧ 1 < xs.length) ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 xs r
  | (2, ρ), o, s, h, r => cutBody g s₀ m₀ p xs n ρ o s h r
  | (3, ρ), o, s, h, r => cutLand g s₀ m₀ p xs n ρ o s h r
  | (4, ρ), o, s, h, r => cutShift g s₀ m₀ p xs n ρ o s h r
  | (5, ρ), o, s, h, r => cutEnd g s₀ m₀ p xs n ρ o s h r
  | (6, ρ), _, s, _, r => ∃ c u, (ρ = #[.ptr (.val p), .int 32 (.val n), c] ∧ u = isortL xs) ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 u r
  | _, _, _, _, _ => False

/-- **`isort`'s block `l` inside the call from `s₀`** (`BlockTriple`): from the cut map to a jump
into it with the measure down, or to the return, the array holding `isortL xs` and the caller its
stack and records (`KeptG s₀`). -/
abbrev BT (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64))
    (n : BitVec 32) (call : CallTarget → M Ret) (l : Label) (ρ : Env) : Prop :=
  BlockTriple stL (fnBody {} mdl call g ncMod.f2) (cutL g s₀ m₀ p xs n) (μ xs.length)
    (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
      ownReadsG m₀ 64 p Perm.full .write 8 (isortL xs) r)
    (fun _ _ _ _ => False) DivPost.total (l, ρ)

end

section
variable {w : Who}

section Blocks
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 64))
  (n : BitVec 32) (call : CallTarget → M Ret)

theorem blk_entry (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BT mdl g s₀ m₀ p xs n call 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  have hc : (1#32).slt n = decide (1 < xs.length) := by
    simp only [BitVec.slt, hnt, hL]; simp; constructor <;> intro h <;> omega
  have hs : ¬ 1 < xs.length → xs = isortL xs := fun h => (isortL_short (by omega)).symm
  llvm_lvcgen [cutL, hc, decide_eq_true_eq] using WriterInvG.top, hs
  case bb1.left => exact μ_entry_pre
  case bb6.left => exact μ_entry_cleanup

theorem blk_preheader (hn : n.msb = false) (ρ : Env) : BT mdl g s₀ m₀ p xs n call 1 ρ := by
  llvm_lvcgen [cutL, cutBody, hn] using WriterInvG.top
  case bb2.left => exact μ_pre_body rfl
  case bb2.right.right.right.right.right.left =>
    rw [show (1#64).toNat = 1 from rfl, Nat.sub_add_cancel (by omega)]; rfl

theorem blk_cleanup (ρ : Env) : BT mdl g s₀ m₀ p xs n call 6 ρ := by
  llvm_lvcgen [cutL] specs [ltripleL_popFrame_keptG s₀ (WriterInvG g s₀ p) (fun _ h => h.inG)]
    using WriterInvG.top

theorem blk_for_body (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (ρ : Env) :
    BT mdl g s₀ m₀ p xs n call 2 ρ := by
  refine LTriple.pre (P := cutBody g s₀ m₀ p xs n ρ) ?_ fun _ _ _ _ h => h
  unfold cutBody
  refine LTriple.exists fun c => LTriple.exists fun i => LTriple.exists fun v =>
    LTriple.pure_pre fun ⟨hρ, hi1, hiL, hvL, ho⟩ => ?_
  subst hρ
  have hK₀ : GuardsKept m₀ s₀.mem := .of_blocks hB₀
  have hiv : i.toNat < v.length := by omega
  have hr : Rest xs (v.getD i.toNat 0) i.toNat (inner (v.getD i.toNat 0) v i.toNat) := by
    rw [Rest, ← ho, outer_step (f := xs.length - i.toNat) hiv]
  clear ho
  llvm_lvcgen [cutL, cutLand, mul8_div8, Nat.mul_mod_left, Logic.Env.jump_toArray,
      List.take_succ_cons, List.take_zero, Array.mk.injEq, List.cons.injEq, Val.int.injEq,
      Val.ptr.injEq, PPtr.val.injEq, heq_eq_eq, exists_eq', exists_eq_left']
    specs [ltripleL_checkInstEffect_pol (Φ := WriterInvG g s₀ p),
      ltripleL_loadInt64R (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)]
    using WriterInvG.polR, WriterInvG.polW, WriterInvG.room64, WriterInvG.top
  case bb3.left => exact μ_body_land rfl rfl rfl

theorem blk_land_rhs (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BT mdl g s₀ m₀ p xs n call 3 ρ := by
  refine LTriple.pre (P := cutLand g s₀ m₀ p xs n ρ) ?_ fun _ _ _ _ h => h
  unfold cutLand
  refine LTriple.exists fun c => LTriple.exists fun i => LTriple.exists fun q =>
    LTriple.exists fun x => LTriple.exists fun k => LTriple.exists fun w =>
    LTriple.pure_pre fun ⟨hρ, hk1, hki, hiL, hwL, hr⟩ => ?_
  subst hρ
  have hK₀ : GuardsKept m₀ s₀.mem := .of_blocks hB₀
  have hL31 := toNat_lt_of_msb n hn
  have hsk := saddOverflow_m1 k hk1 (by omega)
  have hkm : (k - 1#64).toNat = k.toNat - 1 := by rw [← Logic.add_m1_64]; exact toNat_add_m1 k hk1
  have hk' : (k - 1#64).toNat + 1 = k.toNat := by omega
  have hj : (k - 1#64).toNat < w.length := by omega
  have hi1 : 1 ≤ i.toNat := by omega
  have hst : olt x (w.getD (k - 1#64).toNat 0) = false →
      Rest xs x i.toNat (w, k.toNat) := fun h => by
    rw [← inner_stop hk1 (by rw [← hkm]; exact h)]; exact hr
  llvm_lvcgen [cutL, cutShift, cutEnd, hsk, mul8_div8, Nat.mul_mod_left, Logic.Env.jump_toArray,
      List.take_succ_cons, List.take_zero, Array.mk.injEq, List.cons.injEq, Val.int.injEq,
      Val.ptr.injEq, PPtr.val.injEq, heq_eq_eq, exists_eq', exists_eq_left']
    specs [ltripleL_checkInstEffect_pol (Φ := WriterInvG g s₀ p),
      ltripleL_loadInt64R (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)]
    using WriterInvG.polR, WriterInvG.polW, WriterInvG.room64, WriterInvG.top, hst
  case bb4.left => exact μ_3_4 rfl rfl
  case bb5.left => exact μ_3_5 rfl

theorem blk_while_body (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BT mdl g s₀ m₀ p xs n call 4 ρ := by
  refine LTriple.pre (P := cutShift g s₀ m₀ p xs n ρ) ?_ fun _ _ _ _ h => h
  unfold cutShift
  refine LTriple.exists fun c => LTriple.exists fun i => LTriple.exists fun q =>
    LTriple.exists fun x => LTriple.exists fun k => LTriple.exists fun k' =>
    LTriple.exists fun q' => LTriple.exists fun y => LTriple.exists fun e =>
    LTriple.exists fun w => LTriple.pure_pre fun ⟨hρ, hk', hki, hiL, hwL, hy, hlt, hr⟩ => ?_
  subst hρ
  have hK₀ : GuardsKept m₀ s₀.mem := .of_blocks hB₀
  have hL31 := toNat_lt_of_msb n hn
  have hkt : k.toInt = k.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hkw : k.toNat < w.length := by omega
  have hc : (1#64).slt k = decide (1 < k.toNat) := by
    simp only [BitVec.slt, hkt]; simp; constructor <;> intro h <;> omega
  have hsh : inner x w k.toNat = inner x (w.set k.toNat y) k'.toNat := by
    rw [inner_shift (by omega) (by rw [show k.toNat - 1 = k'.toNat by omega, ← hy]; exact hlt),
      show k.toNat - 1 = k'.toNat by omega, ← hy]
  have hr' : Rest xs x i.toNat (inner x (w.set k.toNat y) k'.toNat) := hsh ▸ hr
  have hk1 : 1 < k.toNat → 1 ≤ k'.toNat := fun h => by omega
  have he : ¬ 1 < k.toNat → Rest xs x i.toNat (w.set k.toNat y, 0) := fun h => by
    have hk0 : k'.toNat = 0 := by omega
    rw [hk0] at hr'; exact hr'
  clear hr hsh hy hlt
  llvm_lvcgen [cutL, cutLand, cutEnd, hc, decide_eq_true_eq, i64D_int64, mul8_div8,
      Nat.mul_mod_left, List.length_set, Logic.Env.jump_toArray, List.take_succ_cons,
      List.take_zero, Array.mk.injEq, List.cons.injEq, Val.int.injEq, Val.ptr.injEq,
      PPtr.val.injEq, heq_eq_eq, exists_eq', exists_eq_left']
    specs [ltripleL_checkInstEffect_pol (Φ := WriterInvG g s₀ p),
      ltripleL_storeDoubleR (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)
        (WriterInvG.keep g s₀ p)]
    using WriterInvG.polR, WriterInvG.polW, WriterInvG.room64, WriterInvG.top, hr', hk1, he
  case bb3.left => exact μ_4_3 rfl hk'
  case bb5.left => exact μ_4_5 rfl

theorem blk_while_end (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (ρ : Env) : BT mdl g s₀ m₀ p xs n call 5 ρ := by
  refine LTriple.pre (P := cutEnd g s₀ m₀ p xs n ρ) ?_ fun _ _ _ _ h => h
  unfold cutEnd
  refine LTriple.exists fun c => LTriple.exists fun i => LTriple.exists fun q =>
    LTriple.exists fun x => LTriple.exists fun d₇ => LTriple.exists fun d₈ =>
    LTriple.exists fun d₉ => LTriple.exists fun d₁₀ => LTriple.exists fun d₁₁ =>
    LTriple.exists fun j => LTriple.exists fun u =>
    LTriple.pure_pre fun ⟨hρ, hi1, hiL, hji, huL, hr⟩ => ?_
  subst hρ
  have hK₀ : GuardsKept m₀ s₀.mem := .of_blocks hB₀
  have hL31 := toNat_lt_of_msb n hn
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1' := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = xs.length := by simp; omega
  have hju : j.toNat < u.length := by omega
  have hc : (i + 1#64 == n.setWidth 64) = decide (i.toNat + 1 = xs.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, hi1', hn64, decide_eq_true_eq]
  have hfin : i.toNat + 1 = xs.length → u.set j.toNat x = isortL xs := fun h => by
    rw [Rest, show xs.length - i.toNat = 1 by omega,
      outer_end (by simp only [List.length_set]; omega)] at hr
    exact hr
  have hnext : outer (xs.length - (i.toNat + 1) + 1) (u.set j.toNat x) (i.toNat + 1) =
      isortL xs := by
    rw [show xs.length - (i.toNat + 1) + 1 = xs.length - i.toNat by omega]; exact hr
  clear hr
  llvm_lvcgen [cutL, cutBody, hs1, hu1, hc, hi1', decide_eq_true_eq, i64D_int64, mul8_div8,
      Nat.mul_mod_left, List.length_set, Logic.Env.jump_toArray, List.take_succ_cons,
      List.take_zero, Array.mk.injEq, List.cons.injEq, Val.int.injEq, Val.ptr.injEq,
      PPtr.val.injEq, heq_eq_eq, exists_eq', exists_eq_left']
    specs [ltripleL_checkInstEffect_pol (Φ := WriterInvG g s₀ p),
      ltripleL_storeDoubleR (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)
        (WriterInvG.keep g s₀ p)]
    using WriterInvG.polR, WriterInvG.polW, WriterInvG.room64, WriterInvG.top, hfin, hnext
  case bb6.left => exact μ_end_cleanup
  case bb2.left => exact μ_end_body rfl rfl hi1' (by omega)

end Blocks

/-- **`isort`'s body inside the call from `s₀`**, as function `g` of any module, under its own
`memory(argmem: readwrite)` activation, over the array of doubles by its values owned in full
with its write guards (off a snapshot `m₀` whose global records `s₀` keeps), total: it returns,
the array holds `isortL xs`, and the caller gets its stack and blocks back (`KeptG s₀`); no UB. -/
theorem isort_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (p : Ptr) (xs : List (BitVec 64))
    (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ncMod.f2) (0, #[.ptr (.val p), .int 32 (.val n)]))
      (fun _ s _ r => WriterInvG g s₀ p s ∧ ownReadsG m₀ 64 p Perm.full .write 8 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 64 p Perm.full .write 8 (isortL xs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total_of (cutL g s₀ m₀ p xs n) (μ xs.length) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 => exact blk_entry mdl g s₀ m₀ p xs n call hL hn ρ
  | 1 => exact blk_preheader mdl g s₀ m₀ p xs n call hn ρ
  | 2 => exact blk_for_body mdl g s₀ m₀ p xs n call hB₀ ρ
  | 3 => exact blk_land_rhs mdl g s₀ m₀ p xs n call hB₀ hL hn ρ
  | 4 => exact blk_while_body mdl g s₀ m₀ p xs n call hB₀ hL hn ρ
  | 5 => exact blk_while_end mdl g s₀ m₀ p xs n call hB₀ hL hn ρ
  | 6 => exact blk_cleanup mdl g s₀ m₀ p xs n call ρ
  | _ + 7 => exact LTriple.of_false fun _ _ _ _ h => h

end

section
variable [Who]

/-- The activations `bindRoots` prunes the argument's roots over, entering `isort` from `s₀`. -/
abbrev isortActs (s₀ : St) : List Act := (ncMod.f2.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `isort`'s body receives for the caller's `v`. -/
abbrev isortArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (isortActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (isortActs s₀)).tags }

end

section
variable {w : Who}

theorem isort_rootVals (a : Ptr) (hb : a.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} ncMod.f2 {} [.ptr (.val a), .int 32 (.val n)] s₀ =
      [.ptr (.val (isortArg a s₀)), .int 32 (.val n)] := by
  root_simp [hb, isortActs]

/-- The entry, run from the caller state `s₀`: `%v` rooted (`isortArg a s₀`), inside the call;
the activation's verdicts from `isort`'s attributes (`WriterInvG.ofAttrs`). -/
theorem enter_inv (g : FnId) (a : Ptr) (n : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false ∧ s₀.CallerPasses a true)
    (hroot : rootsNeeded {} ncMod.f2 {} [.ptr (.val a), .int 32 (.val n)] = true) :
    WriterInvG g s₀ (isortArg a s₀)
      (enterR {} g ncMod.f2 {} [.ptr (.val a), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g ncMod.f2 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by rw [enterR_mem]; rfl
  exact .ofAttrs he hm hc (acts := isortActs s₀) (fun c hc => List.mem_cons_of_mem _ hc) rfl rfl
    (by decide) (by decide)

/-- **`isort` sorts by `fcmp olt`, in place, over the array by its values** (total, `-O1`; `%v` is
`nofree noundef captures(none)`, the function `nofree noinline norecurse nosync nounwind
memory(argmem: readwrite)`): in every module `mdl` that has `isort` as its function `g`, from a
caller state `s₀` where `isort` is not active and whose activations let a read and a write through
`a` pass (`a` may carry roots), with `n = |xs|` and the array of doubles owned in full by its values
`xs` with its write guards (`ownReadsG`: the bytes stored there, whatever they are, read as the
64-bit patterns `xs` off a snapshot `m₀` whose global records the caller's state has), the call
returns, the array holds `isortL xs`, and the caller gets its stack and blocks' records back
(`KeptG`); no run has UB or diverges. Any other owned memory passes the call (the frame rule). -/
theorem isort_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ncMod.f2) (a : Ptr)
    (xs : List (BitVec 64)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 64 a Perm.full .write 8 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 64 a Perm.full .write 8 (isortL xs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (isortArg a s₀)), .int 32 (.val n)] ∧
        (WriterInvG g s₀ (isortArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks) ∧
        ownReadsG m₀ 64 a Perm.full .write 8 xs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (isortArg a s₀)), .int 32 (.val n)] ∧
        WriterInvG g s₀ (isortArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownReadsG m₀ 64 a Perm.full .write 8 xs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hB⟩ => ?_⟩
    subst hs
    have hR := (GuardsKept.of_blocks hB).room hA.1
    have hb : a.blk ≠ 0 := hR.1
    have hroot : rootsNeeded {} ncMod.f2 {} [.ptr (.val a), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [isort_rootVals a hb n s]
    · exact ⟨enter_inv g a n s hc hroot, hB⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hB₀ => ?_
    exact ((isort_body mdl g s₀ m₀ hB₀ (isortArg a s₀) xs n hL hn _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The empty array -/

end

section
variable [Who]

/-- The functional part of the cut map of an empty array, `p` the pointer the body receives: the
entry, and the exit `%entry` jumps to. -/
def envN (p : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val p), .int 32 (.val 0#32)] ∧ K
  | (6, ρ), K => ∃ c, ρ = #[.ptr (.val p), .int 32 (.val 0#32), c] ∧ K
  | _, _ => False

end

section
variable {w : Who}

/-- **`isort`'s body on an empty array**, its pointer `p` whatever it is: it returns and gives the
caller its state (`St.KeptR s₀`); no UB. The loops' labels are not reached. -/
theorem isort_body_nil (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ncMod.f2) (0, #[.ptr (.val p), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have htop : ∀ s, InCallKept g s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  refine (LTriple.runBM_total_of (cutOf (envN p) (InCallKept g s₀) emp) (μ 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutOf, envN] using htop
    all_goals exact μ_entry_cleanup
  | 6 =>
    llvm_lvcgen [cutOf, envN] specs [ltripleL_popFrame_kept s₀ (InCallKept g s₀) (fun _ h => h)]
      using htop
  | 1 | 2 | 3 | 4 | 5 => exact LTriple.of_cutOf_false fun _ h => h
  | _ + 7 => exact LTriple.of_cutOf_false fun _ h => h

/-- **`isort` on an empty array**, total correctness, at `-O1`: in every module `mdl` that has
`isort` as its function `g`, from a caller state `s₀` where `isort` is not active and the pointer's
block exists (the entry's check; `a` null or not, with or without roots: no element is accessed),
owning nothing, the call returns and gives the caller its stack, blocks and bytes (`St.KeptR`); no
run has UB or diverges. -/
theorem isort_local_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ncMod.f2) (a : Ptr)
    (xs : List (BitVec 64)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ p, ρ = #[.ptr (.val p), .int 32 (.val 0#32)]) ∧ InCallKept g s₀ s ∧ emp r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val 0#32)] {}
      (Ψ := fun ρ _ s _ => (∃ p, ρ = #[.ptr (.val p), .int 32 (.val 0#32)]) ∧ InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hp⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (ncMod.f2.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : a.blk = 0
    · have hroot : rootsNeeded {} ncMod.f2 {} [.ptr (.val a), .int 32 (.val 0#32)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨a, rfl⟩
    · have hroot : rootsNeeded {} ncMod.f2 {} [.ptr (.val a), .int 32 (.val 0#32)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [isort_rootVals a hb _ s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨p, hρ⟩ => ?_
    subst hρ
    exact isort_body_nil mdl g s₀ p _

/-! ## The original statements, from the native contracts -/

/-- **`isort` sorts by `fcmp olt`, in place** (total, `-O1`, relative to its caller): in every
module whose function `g` is `isort`, from a caller state where it is not active and whose
activations let reads and writes through `a` pass, with `a` pointing to the writable doubles `xs`,
`n = |xs|`, no fragment of a parameter-based pointer in their bytes (`NoArgFrag`: an integer load of
one is refused under `captures(none)`) and a well-formed memory: the call leaves `isortL xs` in `a`,
writes nothing else and keeps the caller's stack; no run has UB or diverges. From `isort_local` (a
non-empty array,
`triple_of_writer64R`) and `isort_local_nil`. -/
theorem isort_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ncMod.f2) (a : Ptr)
    (xs : List (BitVec 64)) (n : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 64 8 8 a xs ∧ NoArgFrag (storedBytes s.mem a (xs.length * 8)) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃Post s₀ a xs; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hf, hW⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret .unit ∧ St.KeptR s₀ s; ET⦄ :=
      triple_of_ltripleL (isort_local_nil mdl g hg a xs hx n hL tys s₀)
        (fun _ _ _ ⟨hs, hna, hm, hw⟩ => ⟨hw, own_mono (fun _ h => ⟨⟨hs, hna, hm⟩, h⟩) (own_emp _)⟩)
        (fun _ _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.1)
        (fun _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.elim)
    subst hs hx
    refine (triple_post_mono T fun _ _ _ _ ⟨hr, hk⟩ =>
      ⟨hr, hk.writesOnlyR _, IntArrW.congr hA hk.blocks hk.contents⟩).le_wp o s h
      ⟨rfl, hna, IntArrOrNull.blk_isSome (Or.inl hA.1), hW⟩
  · refine (triple_of_writer64R s₀ (isort_local mdl g hg a xs n hL hn tys s₀.mem s₀)
      (Φ := fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        IntArrW s.mem 64 8 8 a xs ∧ NoArgFrag (storedBytes s.mem a (xs.length * 8)) ∧ s.mem.Wf)
      ⟨fun _ s _ ⟨hs, hna, hc, hA, hf, hW⟩ => ⟨hs, ⟨hs, hna, hc, by rw [hs]⟩, hA, hpos, hW, hf⟩,
       fun _ _ _ _ hv hw hA => ⟨hv, hw, hA⟩⟩).le_wp o s h ⟨hs, hna, hc, hA, hf, hW⟩

/-- **`isort_nan_spec`** (the card's target at the IR level): `isort` on `{3, 1, a, 2, 0.5, b}`,
`a` and `b` any NaNs, from a caller state whose memory is well formed and whose 48 bytes there hold
no fragment of a parameter-based pointer (refused to an integer load under `captures(none)`), leaves
`{1, 3, a, 0.5, 2, b}`: every comparison with a NaN is false. -/
theorem isort_nan_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some ncMod.f2) (v : Ptr)
    (a b : BitVec 64) (ha : FP.isNaN .double a = true) (hb : FP.isNaN .double b = true)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses v false ∧ s.CallerPasses v true) ∧
      IntArrW s.mem 64 8 8 v [d3, d1, a, d2, dh, b] ∧ NoArgFrag (storedBytes s.mem v 48) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val v), .int 32 (.val 6#32)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (arrWSet v 6 8) s₀ s ∧
      IntArrW s.mem 64 8 8 v [d1, d3, a, dh, d2, b]; ET⦄ := by
  rw [← isortL_nan a b ha hb]
  exact isort_rel mdl g hg v _ 6#32 rfl rfl tys s₀

end

section PortCheck

/-- The inner loop is the IR module's. -/
theorem inner_eq : inner = CaseStudies.F6.NanCompare.inner := by
  funext x v k
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp only [inner, CaseStudies.F6.NanCompare.inner, ih]

/-- The outer loop is the IR module's. -/
theorem outer_eq : outer = CaseStudies.F6.NanCompare.outer := by
  funext f v i
  induction f generalizing v i with
  | zero => rfl
  | succ f ih => simp only [outer, CaseStudies.F6.NanCompare.outer, inner_eq, ih]

/-- The list-level loop is the IR module's. -/
theorem isortL_eq : isortL = CaseStudies.F6.NanCompare.isortL := by
  funext v; unfold isortL CaseStudies.F6.NanCompare.isortL; rw [outer_eq]

end PortCheck

end CaseStudies.Ported.F6.NanCompare

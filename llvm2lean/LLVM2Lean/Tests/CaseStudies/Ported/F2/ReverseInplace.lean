import LLVM2Lean.Tests.CaseStudies.F2.ReverseInplaceIR
import LLVM2Lean.ProofKit.Perf.NegLit
import LLVM2Lean.Kit.VC.Labels
import LLVM2Lean.Kit.VC.OwnNamed
import LLVM2Lean.Tests.Bench.B2.AddAll
import LLVM2Lean.Tests.Bench.OwnTests.Concrete
import Std.Tactic.Do

/-!
# Ported F2 `reverse_inplace`: `rev_spec` over owned memory

`reverse` (`LLVM2Lean/Tests/CaseStudies/F2/ReverseInplaceIR.lean`, Clang `-O1`) swaps `a[i]` and `a[j]` from both
ends until they meet. Its proof is over owned memory, through `stL`, with no whole-state proof
underneath:

* **the shared part** (namespace `CaseStudies.Ported.F2.ReverseInplace`): the array after `i` swaps
  (`rv`, `rv_get`, `rv_step`, `rv_done`, `reverse_short`), the counters' arithmetic
  (`saddOverflow_m1`, `and_mask32`, `ofBool_ult_beq`), the measure keyed on source labels
  (`llvm_labels`: `L.entry`, `L.while_body_preheader`, `L.while_body`, `L.return_`), and the pointer
  the body receives (`revArg`, `rev_rootVals`);
* **the contracts** (namespace `CaseStudies.Own.Native.Ported.F2.ReverseInplace`): `rev_rel`, the
  call as a local triple with the array owned in full by its values and its write guards
  (`ownReadsG m₀ 32 a Perm.full .write 4 xs`: the bytes stored there, whatever they are, read as
  `xs`, room and every element's write guard off a snapshot `m₀` whose global records the caller's
  state has), proved block by block by `llvm_lvcs` (`llvm_lvcgen` with goals named after the IR,
  `LLVM2Lean/Kit/VC/OwnNamed.lean`), the loop by `LTriple.runBM_total` and a cut map. Entering roots `%a`
  (`revArg a s₀`) and pushes the callee's `memory(argmem: readwrite)` activation, so each load's and
  store's effect check is the access policy's request (`ltripleL_checkInstEffect_pol`), which the
  activation and the caller's let pass with the policy state unchanged (`ArgPassR`); the loads and
  stores are the library's over arrays owned by their values (`ltripleL_loadInt32R`,
  `ltripleL_storeInt32R`); every block keeps a writer's invariant (`WriterInvG`); the `ret` pops the
  frame back to the caller's stack and blocks (`ltripleL_popFrame_keptG`). An empty array has its
  own contract, owning nothing (`rev_local_nil`: the caller's stack, blocks and bytes kept,
  `St.KeptR`). Both apply at concrete states (`rev_rel_applies`, `rev_local_nil_applies`);
* **the headline statements** `rev_spec` and `rev_call` (the first namespace): from the two
  contracts with `Mem.Wf` at the call (`llvm_from_native`, as `LLVM2Lean/Tests/Bench/B2/AddAll.lean`'s
  `add_all_rel`): a non-empty array as `IntArrW` gives the stored bytes, owned and read as `xs`, and
  the write guards; the frame is exact at the call, so the call writes only the array's range and
  keeps every block's record and the caller's stack (`St.WritesOnlyR`), and the array by its values
  is writable again (`triple_of_writer32R`); an empty one is kept with everything else
  (`St.KeptR.writesOnlyR`).

`rev_rel` asks the snapshot's global records equal to the caller's (`(globOf s.mem).blocks =
(globOf m₀).blocks`) and gives the array back by its values: a caller that allocated after taking
the snapshot (so only `GuardsKept m₀ s.mem` holds), or that needs the array's data bytes after the
call, needs a transfer of the values ownership along `GuardsKept` first (not provided).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B2 ProofKit.Perf
set_option experimental.vcgen true

llvm_labels CaseStudies.F2.ReverseInplace.revMod

namespace CaseStudies.Ported.F2.ReverseInplace

open CaseStudies.F2.ReverseInplace (revMod revMod.f0)
open CaseStudies.F2.ReverseInplace.revMod.f0

section
variable [Who]

/-- The array after `i` swaps: positions below `i` and from `|xs| - i` on hold the reversed
array, the middle the original. -/
def rv (xs : List (BitVec 32)) (i : Nat) : List (BitVec 32) :=
  xs.mapIdx fun k x => if k < i ∨ xs.length ≤ k + i then xs.reverse.getD k 0 else x

end

section
variable {w : Who}

@[simp] theorem length_rv (xs : List (BitVec 32)) (i : Nat) : (rv xs i).length = xs.length := by
  simp [rv]

theorem rv_get' (xs : List (BitVec 32)) (i k : Nat) (hk : k < xs.length) :
    (rv xs i)[k]'(by simpa using hk) =
      if k < i ∨ xs.length ≤ k + i then xs[xs.length - 1 - k] else xs[k] := by
  simp only [rv, List.getElem_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_reverse hk]
  split
  · have hk' : xs.length - 1 - k < xs.length := by omega
    simp [List.getElem?_eq_getElem hk']
  · simp

/-- An element not swapped yet. -/
theorem rv_get (xs : List (BitVec 32)) (i k : Nat) (hk : k < xs.length) (h1 : i ≤ k)
    (h2 : k + i < xs.length) : (rv xs i)[k]'(by simpa using hk) = xs[k] := by
  rw [rv_get' _ _ _ hk, ite_eq_right_iff.mpr (by omega)]

theorem rv_zero (xs : List (BitVec 32)) : rv xs 0 = xs := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv] at h1
  exact rv_get xs 0 k h1 (by omega) (by omega)

/-- One swap of `i` and `j = |xs| - 1 - i`. -/
theorem rv_step (xs : List (BitVec 32)) (i j : Nat) (hij : i < j) (hL : j + i + 1 = xs.length) :
    ((rv xs i).set i xs[j]).set j xs[i] = rv xs (i + 1) := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv, List.length_set] at h1
  simp only [List.getElem_set, rv_get' _ _ _ h1]
  by_cases hkj : j = k
  · subst hkj; simp; first | (congr 1; omega) | (split <;> first | omega | (congr 1; omega))
  · by_cases hki : i = k
    · subst hki; simp [hkj]; first | (congr 1; omega) | (split <;> first | omega | (congr 1; omega))
    · simp only [hkj, hki, ite_false]; split <;> split <;> first | rfl | omega

/-- When `i` meets `j`, the array is reversed. -/
theorem rv_done (xs : List (BitVec 32)) (i j : Nat) (hij : j ≤ i) (hL : j + i + 1 = xs.length) :
    rv xs i = xs.reverse := by
  apply List.ext_getElem (by simp); intro k h1 h2
  simp only [length_rv] at h1
  simp only [rv_get' _ _ _ h1, List.getElem_reverse]
  split
  · rfl
  · congr 1; omega

theorem reverse_short (xs : List (BitVec 32)) (h : xs.length ≤ 1) : xs.reverse = xs := by
  match xs, h with
  | [], _ => rfl
  | [_], _ => rfl

/-! Counters of the loop: `j - 1` (`add nsw i64 %j, -1`, written `j - 1#64` through
`add_m1_64`), its `and` with `2³² - 1`, and the `samesign ult` exit test. -/

theorem toInt_m1 : (18446744073709551615#64).toInt = -1 := by rfl

theorem saddOverflow_m1 (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    x.saddOverflow 18446744073709551615#64 = false := by
  have h1 : x.toInt = x.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  simp only [BitVec.saddOverflow, h1, toInt_m1]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor <;> omega

theorem and_mask32 (x : BitVec 64) (h : x.toNat < 2 ^ 32) : x &&& 4294967295#64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (4294967295#64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ofBool_ult_beq {x y : BitVec 64} :
    (BitVec.ofBool (x.ult y) == 1#1) = true ↔ x.toNat < y.toNat := by
  cases h : x.ult y <;> simp_all [BitVec.ult]

end

section
variable [Who]

/-- The measure: down along the blocks, and around the loop as the lower index `i` grows. -/
def μ (len : Nat) : Label × Env → Nat
  | (L.entry, _) => len + 3
  | (L.while_body_preheader, _) => len + 2
  | (L.while_body, ρ) => len + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

end

section
variable [Who]

abbrev revActs (s₀ : St) : List Act := (revMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

abbrev revArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (revActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (revActs s₀)).tags }

end

section
variable {w : Who}

theorem rev_rootVals (a : Ptr) (hb : a.blk ≠ 0) (n : BitVec 32) (s₀ : St) :
    rootVals {} revMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀ =
      [.ptr (.val (revArg a s₀)), .int 32 (.val n)] := by
  root_simp [hb, revActs]

end

end CaseStudies.Ported.F2.ReverseInplace

open Lean.Order Std.WP LLVM2Lean LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace CaseStudies.Own.Native.Ported.F2.ReverseInplace

open CaseStudies.F2.ReverseInplace (revMod revMod.f0)
open CaseStudies.Ported.F2.ReverseInplace BenchProofs.B2 ProofKit.Perf MProp

section
variable [Who]

/-- The cut map; labels: 0 `%entry`, 1 `%while.body.preheader`, 2 `%while.body`, 3 `%return`.
`%while.body` holds the phis `i` and `j` (slots 5, 6), with `i < j` and `i + j + 1 = |xs|`; the
array is `rv xs i`. Every block keeps `WriterInvG` inside the call of `reverse` (function `g`) from
`s₀`, through the received pointer `p`; the array is owned with its write guards read off the
snapshot `m₀` by its values (`ownReadsG`). -/
def cutL (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p), .int 32 (.val n)] ∧ WriterInvG g s₀ p s ∧
      ownReadsG m₀ 32 p Perm.full .write 4 xs r
  | (1, ρ), _, s, _, r => (∃ c, ρ = #[.ptr (.val p), .int 32 (.val n), c]) ∧ 1 < xs.length ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs r
  | (2, ρ), _, s, _, r => ∃ c v z i j, ρ = #[.ptr (.val p), .int 32 (.val n), c, v, z,
      .int 64 (.val i), .int 64 (.val j)] ∧ i.toNat < j.toNat ∧ j.toNat + i.toNat + 1 = xs.length ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 (rv xs i.toNat) r
  | (3, ρ), _, s, _, r => (∃ c, ρ = #[.ptr (.val p), .int 32 (.val n), c]) ∧
      WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs.reverse r
  | _, _, _, _, _ => False

/-- A block of `reverse` from the cut map at `(l, ρ)`: to the cut map at a jump, the measure
down, or to the return with the array reversed and the caller's stack and blocks kept. -/
abbrev BTL (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (n : BitVec 32) (l : Label) (ρ : Env) : Prop :=
  LTriple stL (fnBody {} mdl (Module.call {} mdl) g revMod.f0 (l, ρ)).run
    (cutL g s₀ m₀ p xs n (l, ρ))
    (fun r => match r with
      | .error j' => fun o s h r =>
        μ xs.length j' < μ xs.length (l, ρ) ∧ cutL g s₀ m₀ p xs n j' o s h r
      | .ok v => fun _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 xs.reverse r)
    (fun _ _ _ _ => False) DivPost.total

end

section
variable {w : Who}

/-- Room for element `i` of the loop, `i < j`. -/
theorem roomI {g : FnId} {s₀ : St} {m₀ : Mem} {p : Ptr} {xs : List (BitVec 32)} {s : St}
    {i j : BitVec 64} {acc : Mem.Access} (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 32 p 4 xs.length acc) (_hij : i.toNat < j.toNat)
    (hs : j.toNat + i.toNat + 1 = xs.length) : Room s.mem p (i.toNat * 4) :=
  h.room32 hK₀ hA (by omega)

/-- Room for element `j` of the loop. -/
theorem roomJ {g : FnId} {s₀ : St} {m₀ : Mem} {p : Ptr} {xs : List (BitVec 32)} {s : St}
    {i j : BitVec 64} {acc : Mem.Access} (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 32 p 4 xs.length acc) (_hij : i.toNat < j.toNat)
    (hs : j.toNat + i.toNat + 1 = xs.length) : Room s.mem p (j.toNat * 4) :=
  h.room32 hK₀ hA (by omega)

theorem rv_zero64 (xs : List (BitVec 32)) : rv xs (0#64).toNat = xs := rv_zero xs

/-- One round's two swaps, as the loop's loads and stores leave them. -/
theorem rv_swap (xs : List (BitVec 32)) (i j : Nat) (hij : i < j) (hL : j + i + 1 = xs.length) :
    ((rv xs i).set i ((rv xs i).getD j 0#32)).set j ((rv xs i).getD i 0#32) = rv xs (i + 1) := by
  have hi : i < (rv xs i).length := by simp; omega
  have hj : j < (rv xs i).length := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi,
    Option.getD_some]
  rw [rv_get xs i i (by omega) (by omega) (by omega),
    rv_get xs i j (by omega) (by omega) (by omega)]
  exact rv_step xs i j hij hL

/-- The loop's counters: `i + 1` and `j - 1` overflow nothing, and the exit test reads
`(j - 1) & (2³² - 1) = j - 1`, both below `2⁶³`. -/
theorem counters {xs : List (BitVec 32)} {i j : BitVec 64} (hij : i.toNat < j.toNat)
    (hs : j.toNat + i.toNat + 1 = xs.length) (hL : xs.length < 2 ^ 32) :
    (i.saddOverflow 1#64 || i.uaddOverflow 1#64) = false ∧
      j.saddOverflow 18446744073709551615#64 = false ∧ (i + 1#64).toNat = i.toNat + 1 ∧
      (j - 1#64).toNat = j.toNat - 1 ∧ (j - 1#64) &&& 4294967295#64 = j - 1#64 ∧
      (i + 1#64).msb = false ∧ (j - 1#64).msb = false := by
  have hj1 := toNat_sub_one j (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  refine ⟨by simp [saddOverflow_one64 i (by omega), uaddOverflow_one64 i (by omega)],
    saddOverflow_m1 j (by omega), hi1, hj1, and_mask32 _ (by omega),
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega),
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)⟩

/-- **The exit test** `(i + 1) <ᵤ (j - 1) & (2³² - 1)` (`samesign`): never poison, true exactly when
`i + 1 < j - 1`. -/
theorem exit_test {xs : List (BitVec 32)} {i j : BitVec 64} {p : PVal 1} (hij : i.toNat < j.toNat)
    (hs : j.toNat + i.toNat + 1 = xs.length) (hL : xs.length < 2 ^ 32)
    (h : ICmpPred.ult.eval true
      (PVal.poisonIf (i.saddOverflow 1#64 || i.uaddOverflow 1#64) (i + 1#64))
      (IBinOp.and.eval {} (PVal.poisonIf (j.saddOverflow 18446744073709551615#64) (j - 1#64))
        (PVal.val 4294967295#64)) = p) :
    p = PVal.val (BitVec.ofBool (decide (i.toNat + 1 < j.toNat - 1))) := by
  obtain ⟨hf, hfj, hi1, hj1, hand, hmi, hmj⟩ := counters hij hs hL
  simp only [hf, hfj, PVal.poisonIf_false, LLVM2Lean.IR.Logic.eval_and, hand,
    LLVM2Lean.IR.Logic.icmp_ult, hmi, hmj, bne_self_eq_false, Bool.and_false] at h
  rw [← h, BitVec.ult, hi1, hj1]

end

section Blocks
variable {w : Who} (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr)
  (xs : List (BitVec 32)) (n : BitVec 32)

theorem blk0 (hL : xs.length = n.toNat) (ρ : Env) : BTL mdl g s₀ m₀ p xs n 0 ρ := by
  llvm_lvcs [cutL, μ, List.length_reverse] using WriterInvG.top
  vcs_eq 2
  case while_body_preheader.inv => simp [BitVec.ult] at h_or_cond; omega
  case return_.frame =>
    intro r h
    rwa [reverse_short xs (by simp [BitVec.ult] at h_or_cond; omega)]

theorem blk1 (hL : xs.length = n.toNat) (ρ : Env) : BTL mdl g s₀ m₀ p xs n 1 ρ := by
  llvm_lvcs [cutL, μ, rv_zero64] using WriterInvG.top
  vcs_eq 0

/-- The loop body: two loads and two stores through `p`, each checked by the policy, the swap
(`rv_swap`), the exit test. -/
theorem blk2 (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hL : xs.length = n.toNat)
    (ρ : Env) : BTL mdl g s₀ m₀ p xs n 2 ρ := by
  have hL32 : xs.length < 2 ^ 32 := hL ▸ n.isLt
  have hK₀ : GuardsKept m₀ s₀.mem := GuardsKept.of_blocks hB₀
  llvm_lvcs [cutL, μ, length_rv, List.length_set, List.length_reverse]
    specs [ltripleL_checkInstEffect_pol (Φ := WriterInvG g s₀ p),
      ltripleL_loadInt32R (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀),
      ltripleL_storeInt32R (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)
        (WriterInvG.keep g s₀ p)]
    using WriterInvG.polR, WriterInvG.polW, roomI, roomJ, WriterInvG.top
  vcs_eq 8
  case ub => cases exit_test (i := i) (j := j) ‹_› ‹_› hL32 ub
  all_goals obtain ⟨hf, hfj, hi1, hj1, -, -, -⟩ := counters (i := i) (j := j) ‹_› ‹_› hL32
  all_goals have := PVal.val.inj (exit_test (i := i) (j := j) ‹_› ‹_› hL32 cmp1_eq)
  all_goals subst this
  all_goals simp only [LLVM2Lean.IR.Logic.ofBool_beq_one, decide_eq_true_eq] at h_cmp1
  case while_body.frame =>
    intro r h
    rw [hi1]
    simp only [Nat.mul_div_cancel _ (by decide : 0 < 4), i32D_int] at h
    rwa [rv_swap xs _ _ ‹_› ‹_›] at h
  case while_body.dec => simp [hf, hfj, hi1]; omega
  case while_body.inv => exact hf
  case while_body.inv_2 => exact hfj
  case while_body.inv_3 => omega
  case return_.frame =>
    intro r h
    simp only [Nat.mul_div_cancel _ (by decide : 0 < 4), i32D_int] at h
    rw [rv_swap xs _ _ ‹_› ‹_›] at h
    rwa [← rv_done xs (i.toNat + 1) (j.toNat - 1) (by omega) (by omega)]
  case return_.dec => simp; omega

theorem blk3 (ρ : Env) : BTL mdl g s₀ m₀ p xs n 3 ρ := by
  llvm_lvcs [cutL, μ] specs [ltripleL_popFrame_keptG s₀ (WriterInvG g s₀ p)
    (fun _ h => h.inG)] using WriterInvG.top
  vcs_eq 0

end Blocks

section
variable {w : Who}

/-- **`reverse`'s body inside the call from `s₀`**, under its own `memory(argmem: readwrite)`
activation, over the array owned in full by its values (its guards read off `m₀`, whose records
`s₀` has),
total: it returns, the array holds `xs.reverse`, and the caller gets its stack and blocks back
(`KeptG s₀`); no UB. -/
theorem rev_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks)
    (p : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g revMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val n)]))
      (fun _ s _ r => WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 xs.reverse r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutL g s₀ m₀ p xs n) (μ xs.length) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  have h : BTL mdl g s₀ m₀ p xs n l ρ := by
    match l with
    | 0 => exact blk0 mdl g s₀ m₀ p xs n hL ρ
    | 1 => exact blk1 mdl g s₀ m₀ p xs n hL ρ
    | 2 => exact blk2 mdl g s₀ m₀ p xs n hB₀ hL ρ
    | 3 => exact blk3 mdl g s₀ m₀ p xs n ρ
    | _ + 4 => exact LTriple.of_false fun _ _ _ _ h => h
  -- the postcondition's `match` read as `runBM_total`'s
  exact h.conseq (fun _ _ _ _ h => h) (fun r _ _ _ _ h => by cases r <;> exact h)
    (fun _ _ _ _ h => h)

/-- The entry, run from the caller state `s₀`: `%a` rooted (`revArg a s₀`), inside the call;
the activation's verdicts from `reverse`'s attributes (`WriterInvG.ofAttrs`). -/
theorem enter_inv (g : FnId) (a : Ptr) (n : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false ∧ s₀.CallerPasses a true)
    (hroot : rootsNeeded {} revMod.f0 {} [.ptr (.val a), .int 32 (.val n)] = true) :
    WriterInvG g s₀ (revArg a s₀)
      (enterR {} g revMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g revMod.f0 {} [.ptr (.val a), .int 32 (.val n)] s₀).2.mem.blocks =
      s₀.mem.blocks := by rw [enterR_mem]; rfl
  exact .ofAttrs he hm hc (acts := revActs s₀) (fun c hc => List.mem_cons_of_mem _ hc) rfl rfl
    (by decide) (by decide)

/-- **`reverse` reverses `a` in place, total, at default `-O1`, from any caller that lets the
reads and writes through `a` pass, over the array by its values**: in every module `mdl` that has
`reverse` as its function `g`, from a caller state `s₀` where `reverse` is not active
(`norecurse`) and whose activations let a read and a write through `a` pass (`StG.CallerPasses`;
`a` may carry roots), with `n = |xs|` (any `n`, `0` and `1` included) and the array owned in full by
its values `xs` with its write guards (`ownReadsG`: the bytes stored there, whatever they are, read
as `xs` off a snapshot `m₀` whose global records the caller's state has), the call returns, the
array holds `xs.reverse`, and the caller gets its stack and blocks' records back (`KeptG`); no run
has UB or diverges. Any other owned memory passes the call (the frame rule): the call writes only
the array. `CaseStudies.Ported.F2.ReverseInplace.rev_spec`'s claim, with the array owned. -/
theorem rev_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 xs.reverse r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (revArg a s₀)), .int 32 (.val n)] ∧
        (WriterInvG g s₀ (revArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 xs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val n)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (revArg a s₀)), .int 32 (.val n)] ∧
        WriterInvG g s₀ (revArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownReadsG m₀ 32 a Perm.full .write 4 xs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hB⟩ => ?_⟩
    subst hs
    have hR := (GuardsKept.of_blocks hB).room hA.1
    have hb : a.blk ≠ 0 := hR.1
    have hroot : rootsNeeded {} revMod.f0 {} [.ptr (.val a), .int 32 (.val n)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
        trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rev_rootVals a hb n s]
    · exact ⟨enter_inv g a n s hc hroot, hB⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hB₀ => ?_
    exact ((rev_body mdl g s₀ m₀ hB₀ (revArg a s₀) xs n hL).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-- **The precondition is the original's, the array owned by its values**: from a caller state
that meets `CaseStudies.Ported.F2.ReverseInplace.rev_spec`'s precondition (`IntArrW`: the
whole-state array, writable) and owns the array's bytes, read as `xs`, `rev_rel` applies, the guards
read off the caller's state (`ArrW.of_intArrW`). -/
theorem rev_rel_intArrW (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty)
    (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        IntArrW s.mem 32 4 4 a xs) ∧ ownReads s₀.mem 32 a Perm.full xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG s₀.mem 32 a Perm.full .write 4 xs.reverse r)
      (fun _ _ _ _ => False) DivPost.total :=
  (rev_rel mdl g hg a xs n hL tys s₀.mem s₀).pre
    fun _ _ _ _ ⟨⟨hs, hna, hc, hA⟩, hr⟩ =>
      ⟨⟨hs, hna, hc, hs ▸ rfl⟩, hs ▸ ArrW.of_intArrW hA, hr⟩

/-! ## The empty array -/

/-- The functional part of the cut map of an empty array, `p` the pointer the body receives: the
entry, and the exit `%entry` jumps to. -/
def envN (p : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val p), .int 32 (.val 0#32)] ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val p), .int 32 (.val 0#32), c] ∧ K
  | _, _ => False

/-- **`reverse`'s body on an empty array**, its pointer `p` whatever it is: it returns and gives
the caller its state (`St.KeptR s₀`); no UB. The cut map is the entry and the exit with the state
inside the call unchanged (`InCallKept`) and nothing owned: the loop's labels are not reached. -/
theorem rev_body_nil (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g revMod.f0) (0, #[.ptr (.val p), .int 32 (.val 0#32)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have htop : ∀ s, InCallKept g s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  refine (LTriple.runBM_total_of (cutOf (envN p) (InCallKept g s₀) emp) (μ 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutOf, envN, μ] using htop
  | 3 =>
    llvm_lvcgen [cutOf, envN, μ] specs [ltripleL_popFrame_kept s₀ (InCallKept g s₀) (fun _ h => h)]
      using htop
  | 1 => exact LTriple.of_cutOf_false fun _ h => h
  | 2 => exact LTriple.of_cutOf_false fun _ h => h
  | _ + 4 => exact LTriple.of_cutOf_false fun _ h => h

/-- **`reverse` on an empty array**, total correctness, at default `-O1`: in every module `mdl`
that has `reverse` as its function `g`, from a caller state `s₀` where `reverse` is not active and
the pointer's block exists (the entry's check; no element is accessed), owning nothing, the call
returns and gives the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or
diverges. -/
theorem rev_local_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (hx : xs = []) (n : BitVec 32) (hL : xs.length = n.toNat)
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
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (revMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : a.blk = 0
    · have hroot : rootsNeeded {} revMod.f0 {} [.ptr (.val a), .int 32 (.val 0#32)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨a, rfl⟩
    · have hroot : rootsNeeded {} revMod.f0 {} [.ptr (.val a), .int 32 (.val 0#32)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [rev_rootVals a hb _ s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨p, hρ⟩ => ?_
    subst hρ
    exact rev_body_nil mdl g s₀ p _

open BenchProofs.OwnTests.Concrete in
/-- **`rev_rel` applies at a concrete state**: `reverse` as function 0 of its module, on the
array `[5, 7]` owned by its values at `Concrete.a` with its guards in `Concrete.arrMem`, from
`Concrete.s₁` (no activation). -/
theorem rev_rel_applies :
    Applies (rev_rel (w := w) revMod 0 rfl a xs 2#32 rfl [] arrMem s₁) s₁ := by
  concrete_applies

end

/-! ## The original statements, from the native contracts

`rev_rel` (a non-empty array) and `rev_local_nil` give back `LLVM2Lean.Tests.CaseStudies.Ported.F2.ReverseInplace`'s
statements with `Mem.Wf` at the call, by `llvm_from_native`: a non-empty array as `IntArrW`
gives the stored bytes, owned and read as `xs`, and the write guards (`own_ownReadsG_of_intArrW`);
the frame is exact at the call, so the call writes only the array's range and keeps every block's
record and the caller's stack (`St.WritesOnlyR`), and the array by its values, with its write
guards, is writable again (`triple_of_writer32R`). An empty one is kept with everything else
(`St.KeptR.writesOnlyR`). -/

end CaseStudies.Own.Native.Ported.F2.ReverseInplace

namespace CaseStudies.Ported.F2.ReverseInplace

open CaseStudies.F2.ReverseInplace (revMod revMod.f0)
open CaseStudies.Own.Native.Ported.F2.ReverseInplace BenchProofs.B2

section
variable {w : Who}

/-- **`rev_spec`: `reverse` reverses `a` in place** (total correctness at `-O1`, relative to the
caller's state `s₀`): in every module `mdl` whose function `g` is this `reverse`, from any caller
state where `reverse` is not active (its `norecurse`) and whose activations let reads and writes
through `a` pass (`StG.CallerPasses`; `a` may carry roots), with `a` pointing to the writable `int`s
`xs`, `n = |xs|` (any `n`, `0` and `1` included), a well-formed memory and `a`'s bytes holding no
fragment of a pointer based on a parameter (`NoArgFrag`: an integer load of one reads an address a
live `captures` may keep private): the call leaves
`xs.reverse` in `a`, writes nothing outside `a`'s `|xs|` `int`s and keeps the caller's stack
(`St.WritesOnlyR`); no run has UB or diverges. From `rev_rel` (a non-empty array) and
`rev_local_nil`. -/
theorem rev_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset a xs) s₀ s ∧
      IntArrW s.mem 32 4 4 a xs.reverse; ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret .unit ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native rev_local_nil mdl g hg a xs hx n hL tys s₀
    subst hs hx
    refine (triple_post_mono T fun _ _ _ _ ⟨hr, hk⟩ =>
      ⟨hr, hk.writesOnlyR _, IntArrW.congr hA hk.blocks hk.contents⟩).le_wp o s h
      ⟨rfl, hna, IntArrOrNull.blk_isSome (Or.inl hA.1), hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧
          (s.CallerPasses a false ∧ s.CallerPasses a true) ∧ IntArrW s.mem 32 4 4 a xs ∧
          s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset a xs) s₀ s ∧
          IntArrW s.mem 32 4 4 a xs.reverse; ET⦄ := by
      llvm_from_native rev_rel mdl g hg a xs n hL tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs, hna, hc, hA, hW, hf⟩

/-- `rev_spec` at a call site (`spec_of_contract_writesR_total`). -/
theorem rev_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
          IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (AddAll.wset a xs) s s' →
          IntArrW s'.mem 32 4 4 a xs.reverse → Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4)))
    (fun s₀ => rev_spec mdl g hg a xs n hL tys s₀) Q EU

end

end CaseStudies.Ported.F2.ReverseInplace

namespace CaseStudies.Own.Native.Ported.F2.ReverseInplace

open CaseStudies.F2.ReverseInplace (revMod revMod.f0)
open CaseStudies.Ported.F2.ReverseInplace BenchProofs.B2

section
variable {w : Who}

/-- **The former readback over data bytes**, now a corollary of `rev_spec`: the same statement
with the array's bytes the data bytes of `xs`, not empty (hypotheses it no longer needs). -/
theorem rev_spec_of_native (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty)
    (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 32 4 4 a xs ∧
      (0 < xs.length ∧ storedBytes s.mem a (xs.length * 4) = intBytes 32 xs) ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset a xs) s₀ s ∧
      IntArrW s.mem 32 4 4 a xs.reverse; ET⦄ :=
  ⟨fun o s h ⟨hs, hna, hc, hA, ⟨_, hD⟩, hW⟩ =>
    (rev_spec mdl g hg a xs n hL tys s₀).le_wp o s h
      ⟨hs, hna, hc, hA, hW, by rw [hD]; exact NoArgFrag.intBytes 32 xs⟩⟩

/-- **The former call-site readback over data bytes**, a corollary of `rev_call`. -/
theorem rev_call_of_native (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some revMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n : BitVec 32) (hL : xs.length = n.toNat) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
          IntArrW s.mem 32 4 4 a xs ∧
          (0 < xs.length ∧ storedBytes s.mem a (xs.length * 4) = intBytes 32 xs) ∧ s.mem.Wf) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (AddAll.wset a xs) s s' →
          IntArrW s'.mem 32 4 4 a xs.reverse → Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  ⟨fun o s h hp => by
    rw [meet_apply_3] at hp
    obtain ⟨⟨hna, hc, hA, ⟨_, hD⟩, hW⟩, hk⟩ := hp
    exact (rev_call mdl g hg a xs n hL tys Q EU).le_wp o s h (by
      rw [meet_apply_3]
      exact ⟨⟨hna, hc, hA, hW, by rw [hD]; exact NoArgFrag.intBytes 32 xs⟩, hk⟩)⟩

open BenchProofs.OwnTests in
/-- The concrete state's array (`LLVM2Lean/Tests/Bench/OwnTests/Concrete.lean`'s `[5, 7]`, data bytes)
meets the re-derived statements' facts on the memory: writable as loads see it (`intArrW_of_own`),
its bytes the data bytes of a non-empty list, `Mem.Wf`. -/
theorem concrete_pre :
    IntArrW Concrete.s₁.mem 32 4 4 Concrete.a Concrete.xs ∧
      (0 < Concrete.xs.length ∧
        storedBytes Concrete.s₁.mem Concrete.a (Concrete.xs.length * 4) = intBytes 32 Concrete.xs) ∧
      Concrete.s₁.mem.Wf :=
  ⟨intArrW_of_own (wd := 32) (by decide) Concrete.wf_arrMem Concrete.own_arr
      (intsOK_iff_arrW.2 Concrete.arrW) (readsInts_intBytes (by decide) _ _ _ (by decide)),
    ⟨by decide, by decide +kernel⟩, Concrete.wf_arrMem⟩

open BenchProofs.OwnTests in
/-- The re-derived `rev_spec` at the concrete state: `reverse_inplace(a, 2)` writes only the
array, which holds `[7, 5]`. -/
example :
    wp (Module.call {} revMod ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32)], [], {}⟩ :
        M Ret)
      (fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (AddAll.wset Concrete.a Concrete.xs)
        Concrete.s₁ s ∧ IntArrW s.mem 32 4 4 Concrete.a Concrete.xs.reverse) ET
      Orc.zero Concrete.s₁ [] :=
  (rev_spec revMod 0 rfl Concrete.a Concrete.xs 2#32 rfl [] Concrete.s₁).le_wp Orc.zero
    Concrete.s₁ [] ⟨rfl, List.not_mem_nil, ⟨.of_untaggedFree rfl Concrete.ids rfl false,
      .of_untaggedFree rfl Concrete.ids rfl true⟩, concrete_pre.1, concrete_pre.2.2,
      by rw [concrete_pre.2.1.2]; exact NoArgFrag.intBytes 32 _⟩

open BenchProofs.OwnTests in
/-- The re-derived `rev_call` at the concrete state, for a caller that continues from any state
the call leaves. -/
example :
    wp (Module.call {} revMod ⟨.fn 0, [.ptr (.val Concrete.a), .int 32 (.val 2#32)], [], {}⟩ :
        M Ret) (fun _ _ _ _ => True) ET Orc.zero Concrete.s₁ [] :=
  (rev_call revMod 0 rfl Concrete.a Concrete.xs 2#32 rfl [] (fun _ _ _ _ => True)
    (fun _ _ _ => False)).le_wp Orc.zero Concrete.s₁ [] (by
      rw [meet_apply_3]
      exact ⟨⟨List.not_mem_nil, ⟨.of_untaggedFree rfl Concrete.ids rfl false,
        .of_untaggedFree rfl Concrete.ids rfl true⟩, concrete_pre.1, concrete_pre.2.2,
        by rw [concrete_pre.2.1.2]; exact NoArgFrag.intBytes 32 _⟩, fun _ _ _ _ => trivial⟩)

open BenchProofs.OwnTests.Concrete in
/-- **`rev_local_nil` applies at a concrete state**: `reverse(a, 0)` on `[]` from `Concrete.s₁`,
owning nothing. -/
theorem rev_local_nil_applies :
    Applies (rev_local_nil (w := w) revMod 0 rfl a [] rfl 0#32 rfl [] s₁) s₁ :=
  fun _ _ => ⟨wf_arrMem, own_mono (fun _ h => ⟨⟨rfl, nofun, rfl⟩, h⟩) (own_emp _)⟩

end

end CaseStudies.Own.Native.Ported.F2.ReverseInplace

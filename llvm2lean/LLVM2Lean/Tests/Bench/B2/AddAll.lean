import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Spec.Modifies
import LLVM2Lean.IR.Own.AttrContract
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.Writers
import Std.Tactic.Do

/-!
# B2 `add_all`: add `k` to every element of an `int` array, in place

```c
void add_all(int *a, int n, int k) {
  for (int i = 0; i < n; i++) a[i] += k;
}
```

Clang's default `-O1` (`bench/b2/ll/add_all.O1.ll`; `-O2` without vectorisation, `add_all.O2nv.ll`,
gives the same body; default `-O2` vectorises it): the loop of `sum` with a `store` back through the
same `getelementptr`; `%a` is `nofree captures(none)`, the function `nofree norecurse nosync
nounwind memory(argmem: readwrite)`.

**The native contract** (`add_all_local`): a local triple through `stL`, with no whole-state proof
underneath, the body proved in body mode (`LTriple.runBM_body` over the cut map `cutA`, each block
walked by `llvm_bwalk`). The entry (`ltripleL_enterFn`) roots `%a` (`addArg a s₀`) and pushes an
activation that restricts accesses to the argument's memory, so each load's and store's effect
check is the access policy's request, by the body form of its local specification
(`body_checkInstEffect_pol`), which the activation and the caller's let pass with the policy state
unchanged (`WriterInvG.polR`, `WriterInvG.polW`: `polPass_of_passesPtr`); the `ret` pops the frame
(`body_popFrame_keptG`). The array is owned in full by its values (`ownReadsG m₀ 32 a Perm.full
.write 4 xs`: the bytes stored there, whatever they are, read as `xs`, with every element's write
guard, off a snapshot `m₀` whose global records the caller's state keeps), and the loop's loads and
stores go through it (`body_loadInt32R`, `body_storeInt32R`). The call returns, the array holds
`xs.map (· + k)`, and the caller gets its stack and blocks' records back (`KeptG`); any other owned
memory passes the call (the frame rule). An empty array has its own contract, owning nothing
(`add_all_local_nil`: the caller's stack, blocks and bytes kept, `St.KeptR`); its body
(`add_all_body_nil`) is walked by `llvm_lvcgen` over `cutOf`, not in body mode.
`add_all_local_again` frames the caller's facts across the call (`ltripleL_frame_keptG`).

**The original statements** (`add_all_rel`, its call-site form `add_all_rel_call`, the
unattributed caller's `add_all_rel_spec` and `add_all_call`, `add_all_spec` from the environment):
from the two contracts, with `Mem.Wf` at the call. A non-empty array as `IntArrW` gives the stored
bytes, owned and read as `xs`, and the write guards (`own_ownReadsG_of_intArrW`); the frame is exact
at the call, so the call writes only the array's range and keeps every block's record and the
caller's stack (`St.WritesOnlyR`), and the array by its values, with its write guards, is writable
again (`triple_of_writer32R`). An empty one is kept with everything else (`St.KeptR.writesOnlyR`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

namespace BenchProofs.B2.AddAll

open MProp MemModel

ll_def addMod "; ModuleID = 'add_all.c'
source_filename = \"add_all.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable
define dso_local void @add_all(ptr nofree noundef captures(none) %a, i32 noundef %n, i32 noundef %k) local_unnamed_addr #0 {
entry:
  %cmp3 = icmp sgt i32 %n, 0
  br i1 %cmp3, label %for.body.preheader, label %for.cond.cleanup

for.body.preheader:                               ; preds = %entry
  %wide.trip.count = zext nneg i32 %n to i64
  br label %for.body

for.cond.cleanup:                                 ; preds = %for.body, %entry
  ret void

for.body:                                         ; preds = %for.body.preheader, %for.body
  %indvars.iv = phi i64 [ 0, %for.body.preheader ], [ %indvars.iv.next, %for.body ]
  %arrayidx = getelementptr inbounds nuw [4 x i8], ptr %a, i64 %indvars.iv
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  %add = add nsw i32 %0, %k
  store i32 %add, ptr %arrayidx, align 4, !tbaa !9
  %indvars.iv.next = add nuw nsw i64 %indvars.iv, 1
  %exitcond.not = icmp eq i64 %indvars.iv.next, %wide.trip.count
  br i1 %exitcond.not, label %for.cond.cleanup, label %for.body, !llvm.loop !10
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"Homebrew clang version 23.1.3\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = !{!6, !6, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- The array after `i` iterations: the first `i` elements incremented. -/
def upd (xs : List (BitVec 32)) (k : BitVec 32) (i : Nat) : List (BitVec 32) :=
  xs.mapIdx fun j x => if j < i then x + k else x

end

section
variable {w : Who}

@[simp] theorem length_upd (xs : List (BitVec 32)) (k : BitVec 32) (i : Nat) :
    (upd xs k i).length = xs.length := by simp [upd]

theorem upd_getElem (xs : List (BitVec 32)) (k : BitVec 32) (i : Nat) (h : i < (upd xs k i).length) :
    (upd xs k i)[i] = xs[i]'(by simpa using h) := by
  simp [upd]

theorem upd_set (xs : List (BitVec 32)) (k : BitVec 32) (i : Nat) (h : i < xs.length) :
    (upd xs k i).set i (xs[i] + k) = upd xs k (i + 1) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, upd, List.getElem_mapIdx]
  split
  · subst_vars; simp
  · rename_i hj; split <;> split <;> first | rfl | omega

theorem upd_length (xs : List (BitVec 32)) (k : BitVec 32) :
    upd xs k xs.length = xs.map (· + k) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [upd, List.getElem_mapIdx, List.getElem_map]
  simp only [length_upd] at h1
  simp [h1]

theorem upd_zero (xs : List (BitVec 32)) (k : BitVec 32) : upd xs k 0 = xs := by
  apply List.ext_getElem (by simp); intro j _ _; simp [upd]

end

section
variable [Who]

/-- **What `add_all` writes**: the `|xs|` `int`s at `a`. -/
def wset (a : Ptr) (xs : List (BitVec 32)) : WSet := [(a.blk, a.off.toNat, xs.length * 4)]

def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, _) => L + 2
  | (2, ρ) => L + 1 - Val.natD (ρ.getD 5 .unit)
  | _ => 0

end

/-! ## The native contract -/

attribute [local lvcgen_measure] μ

section
variable [Who]

/-- The functional part of the cut map of an empty array, `p` the pointer the body receives: the
entry, and the exit `%entry` jumps to. -/
def envN (p : Ptr) (k : BitVec 32) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val k)] ∧ K
  | (3, ρ), K => ∃ c, ρ = #[.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val k), c] ∧ K
  | _, _ => False

/-- The activations `bindRoots` prunes the argument's roots over, entering `add_all` from `s₀`. -/
abbrev addActs (s₀ : St) : List Act := (addMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `add_all`'s body receives for the caller's `a`: its roots pruned, under the new root
`arg s₀.nextAct 0 none` (`captures(none)`). -/
abbrev addArg (a : Ptr) (s₀ : St) : Ptr :=
  { a.pruneRoots (addActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (a.pruneRoots (addActs s₀)).tags }

end

section
variable {w : Who}

/-- Room to element `i` inside the loop, the array `upd xs k j` (its guards' length `xs`'s). -/
theorem room_upd {g : FnId} {s₀ : St} {p : Ptr} {s : St} {m₀ : Mem} {q : Ptr} {al : Nat}
    {acc : Mem.Access} {xs : List (BitVec 32)} {k : BitVec 32} {j : Nat} {i : BitVec 64}
    (h : WriterInvG g s₀ p s) (hK₀ : GuardsKept m₀ s₀.mem)
    (hA : IntsOK m₀ 32 q al (upd xs k j).length acc) (hi : i.toNat < xs.length) :
    Room s.mem q (i.toNat * 4) :=
  h.room32 hK₀ hA (by simpa using hi)

/-! ## The body in body mode

One frame `R`, the body's state `Body stL R [ownReadsG … ys] (WriterInvG g s₀ p) s`, the array's
values `ys` per label (the cut map `cutA`, its atom list depends on the loop's index); each block
stated from its entry in `cutA` (the environment free), opened by `llvm_bwalk` (or `llvm_bentry`)
into the body's state over a literal environment and walked. -/

section
variable [Who]

/-- The cut map in body mode at the frame `R`: the literal environment and the body's state over
the array by its values off the snapshot `m₀` (`xs` before the loop, `upd xs k i` in it,
`xs.map (· + k)` at the exit); labels (`addMod.labels_f0`): 0 `%entry`, 1 `%for.body.preheader`,
2 `%for.body`, 3 `%for.cond.cleanup`. -/
def cutA (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32)) (n k : BitVec 32)
    (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[.ptr (.val p), .int 32 (.val n), .int 32 (.val k)] ∧
      Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (WriterInvG g s₀ p) s
  | (1, ρ), _, s, _ => (∃ c, ρ = #[.ptr (.val p), .int 32 (.val n), .int 32 (.val k), c]) ∧
      0 < xs.length ∧ Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (WriterInvG g s₀ p) s
  | (2, ρ), _, s, _ => ∃ c i, ρ = #[.ptr (.val p), .int 32 (.val n), .int 32 (.val k), c,
      .int 64 (.val (n.setWidth 64)), .int 64 (.val i)] ∧ i.toNat < xs.length ∧
      Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 (upd xs k i.toNat)] (WriterInvG g s₀ p) s
  | (3, ρ), _, s, _ => ∃ c, ρ = #[.ptr (.val p), .int 32 (.val n), .int 32 (.val k), c] ∧
      Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 (xs.map (· + k))] (WriterInvG g s₀ p) s
  | _, _, _, _ => False

/-- **`add_all`'s block `l` in body mode** from its entry in the cut map `cutA` (the environment `ρ`
free; `llvm_bwalk` or `llvm_bentry` opens it into the body's state over a literal environment): to
the return (the array holding `xs.map (· + k)`, the caller its stack and blocks) or a jump into
`cutA` with the measure down. -/
abbrev BBA (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (n k : BitVec 32) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃cutA g s₀ m₀ p xs n k R (l, ρ)⦄
    fnBody {} mdl (Module.call {} mdl) g addMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ KeptG s₀ s) ∧ ownReadsG m₀ 32 p Perm.full .write 4 (xs.map (· + k)) r)
      (stL.get s);
    (fun j' => ⌜μ xs.length j' < μ xs.length (l, ρ)⌝ ⊓ cutA g s₀ m₀ p xs n k R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}
variable (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
  (n k : BitVec 32) (R : LProp)

theorem blk0A (hL : xs.length = n.toNat) (hn : n.msb = false) (ρ : Env) :
    BBA mdl g s₀ m₀ p xs n k R 0 ρ := by
  have hnt : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (toNat_lt_of_msb n hn)
  llvm_bwalk
  all_goals rename_i hb hc
  all_goals simp only [BitVec.slt, hnt, decide_eq_true_eq] at hc
  case vc1 => simp [μ]
  case vc3 => simp [μ]
  case vc2 =>
    simp only [cutA, Logic.icmp_sgt, Bool.false_and, PVal.poisonIf_false]
    exact ⟨⟨_, by env_eq⟩, by simp at hc; omega, hb⟩
  case vc4 =>
    have hz : xs = [] := List.eq_nil_of_length_eq_zero (by simp at hc; omega)
    subst hz
    simp only [cutA]
    exact ⟨_, by env_eq, hb⟩

theorem blk1A (hn : n.msb = false) (ρ : Env) : BBA mdl g s₀ m₀ p xs n k R 1 ρ := by
  llvm_bentry
  rename_i h0
  llvm_bwalk
  all_goals rename_i hb
  case vc1 => simp [μ, Env.jump]
  case vc2 =>
    simp only [cutA, Logic.cast_zext, hn, Bool.and_false, PVal.poisonIf_false]
    refine ⟨c, 0#64, by env_eq, by simpa using h0, ?_⟩
    rw [show (0#64).toNat = 0 from rfl, upd_zero]; exact hb

theorem blk2A (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false) (ρ : Env) :
    BBA mdl g s₀ m₀ p xs n k R 2 ρ := by
  llvm_bentry
  rename_i hiL
  have hL31 : xs.length < 2 ^ 31 := by have := toNat_lt_of_msb n hn; omega
  have hs1 := saddOverflow_one64 i (by omega)
  have hu1 := uaddOverflow_one64 i (by omega)
  have hi1 := toNat_add_one64 i (by omega)
  have hn64 : (n.setWidth 64).toNat = n.toNat := by simp; omega
  have h44 : i.toNat * 4 / 4 = i.toNat := by omega
  have hul : (upd xs k i.toNat).length = xs.length := by simp
  have hchk := fun ρ ins Q EU => LTriple.bodySpec0 (L := stL)
    (body_checkInstEffect_pol (w := w) ρ ins (WriterInvG g s₀ p) DivPost.total) R
    [ownReadsG m₀ 32 p Perm.full .write 4 (upd xs k i.toNat)] Q EU
  have hld := fun Q EU => LTriple.bodySpecAtLit (L := stL)
    (body_loadInt32R (π := Perm.full) (acc := .write) (WriterInvG g s₀ p)
      (fun _ h => h.inG.blocks.trans hB₀) (upd xs k i.toNat) (i.toNat * 4) (by omega) (by omega)
      DivPost.total) R [ownReadsG m₀ 32 p Perm.full .write 4 (upd xs k i.toNat)]
    [ownReadsG m₀ 32 p Perm.full .write 4 (upd xs k i.toNat)] [] [] rfl rfl Q EU
  have hst := fun v hv Q EU => LTriple.bodySpecAtLit (L := stL)
    (body_storeInt32R (WriterInvG g s₀ p) (fun _ h => h.inG.blocks.trans hB₀)
      (WriterInvG.keep g s₀ p) (upd xs k i.toNat) (i.toNat * 4) v (by omega) (by omega) hv
      DivPost.total) R [ownReadsG m₀ 32 p Perm.full .write 4 (upd xs k i.toNat)]
    [ownReadsG m₀ 32 p Perm.full .write 4 ((upd xs k i.toNat).set (i.toNat * 4 / 4) (i32D v))]
    [] [] rfl rfl Q EU
  try simp only [BitVec.ofNat_eq_ofNat] at hs1 hu1
  have hK₀ : GuardsKept m₀ s₀.mem := .of_blocks hB₀
  have hy : (upd xs k i.toNat)[i.toNat]? = some xs[i.toNat] := by
    rw [List.getElem?_eq_getElem (by simpa using hiL), upd_getElem]
  have hov' : xs[i.toNat].saddOverflow k = false := hov _ (List.getElem_mem hiL)
  have hlist : (upd xs k i.toNat).set (i.toNat * 4 / 4) (i32D (Val.int 32
      (PVal.poisonIf (((upd xs k i.toNat).getD (i.toNat * 4 / 4) 0#32).saddOverflow k)
        ((upd xs k i.toNat).getD (i.toNat * 4 / 4) 0#32 + k)))) = upd xs k (i.toNat + 1) := by
    rw [h44, List.getD_eq_getElem?_getD, hy]
    simp only [Option.getD_some, hov', PVal.poisonIf_false, i32D]
    exact upd_set xs k _ hiL
  llvm_bwalk [hchk, hld, hst] using hs1, hu1
  case vc1 =>
    rename_i hb; rw [Logic.allocSize_arr4_i8]
    exact room_upd hb.facts hK₀ (hb.head_fact fun _ h => h.1) hiL
  case vc2 => rename_i hb; exact ⟨_, rfl, hb.facts.polR _ _⟩
  case vc3 => rename_i hb; exact ⟨_, rfl, hb.facts.polW _ _⟩
  case vc8 => rw [h44, List.getD_eq_getElem?_getD, hy]; simp [hov', i32D]
  all_goals rename_i hb' hc
  all_goals simp only [beq_iff_eq, ← BitVec.toNat_inj, hi1, hn64] at hc
  case vc4 => simp [μ]; omega
  case vc6 => simp [μ, Env.jump, hi1]; omega
  case vc5 =>
    have hx : i.toNat + 1 = xs.length := by omega
    rw [hlist, hx, upd_length] at hb'
    simp only [cutA]
    exact ⟨c, by env_eq, hb'⟩
  case vc7 =>
    rw [hlist] at hb'
    simp only [cutA]
    refine ⟨c, i + 1#64, by env_eq, by omega, ?_⟩
    rw [hi1]; exact hb'

theorem blk3A (ρ : Env) : BBA mdl g s₀ m₀ p xs n k R 3 ρ := by
  llvm_bwalk [LTriple.bodySpec0 (L := stL) (body_popFrame_keptG (w := w) s₀ (WriterInvG g s₀ p)
    (fun _ h => h.inG) DivPost.total) R [ownReadsG m₀ 32 p Perm.full .write 4 (xs.map (· + k))]]
  rename_i hb
  exact hb.toPost1 rfl

end

/-- **`add_all`'s body inside the call from `s₀`**, under its own `memory(argmem: readwrite)`
activation, over the array by its values owned in full with its write guards (off a snapshot `m₀`
whose global records `s₀` keeps), total: it returns, the array holds `xs.map (· + k)`, and the
caller gets its stack and blocks back (`KeptG s₀`); no UB. -/
theorem add_all_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks)
    (p : Ptr) (xs : List (BitVec 32)) (n k : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false) :
    LTriple stL (runBM (fnBody {} mdl (Module.call {} mdl) g addMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val n), .int 32 (.val k)]))
      (fun _ s _ r => WriterInvG g s₀ p s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R => cutA g s₀ m₀ p xs n k R) (μ xs.length) _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ?_
  match l with
  | 0 => exact blk0A (hL := hL) (hn := hn) ..
  | 1 => exact blk1A (hn := hn) ..
  | 2 => exact blk2A (hB₀ := hB₀) (hL := hL) (hn := hn) (hov := hov) ..
  | 3 => exact blk3A ..
  | _ + 4 => exact ⟨fun _ _ _ h => h.elim⟩

theorem add_all_rootVals (a : Ptr) (hb : a.blk ≠ 0) (n k : BitVec 32) (s₀ : St) :
    rootVals {} addMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)] s₀ =
      [.ptr (.val (addArg a s₀)), .int 32 (.val n), .int 32 (.val k)] := by
  root_simp [hb, addActs]

/-- The entry, run from the caller state `s₀`: `%a` rooted (`addArg a s₀`), inside the call;
the activation's verdicts from `add_all`'s attributes (`WriterInvG.ofAttrs`). -/
theorem enter_inv (g : FnId) (a : Ptr) (n k : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses a false ∧ s₀.CallerPasses a true)
    (hroot : rootsNeeded {} addMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)] =
      true) :
    WriterInvG g s₀ (addArg a s₀)
      (enterR {} g addMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)] s₀).2 := by
  have he := EnteredR.enter (f := g) s₀ hroot
  have hm : (enterR {} g addMod.f0 {} [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)]
      s₀).2.mem.blocks = s₀.mem.blocks := by rw [enterR_mem]; rfl
  exact .ofAttrs he hm hc (acts := addActs s₀) (fun c hc => List.mem_cons_of_mem _ hc) rfl rfl
    (by decide) (by decide)

/-- **`add_all`, total correctness, at default `-O1`, from any caller that lets the reads and
writes through `a` pass, over the array by its values** (`%a` is `nofree captures(none)`, the
function `nofree norecurse nosync nounwind memory(argmem: readwrite)`): in every module `mdl` that
has `add_all` as its function `g`, from a caller state `s₀` where `add_all` is not active
(`norecurse`) and whose activations let a read and a write through `a` pass (`StG.CallerPasses`;
`a` may carry roots), with `n = |xs|`, no `x + k` overflowing, and the array owned in full by its
values `xs` with its write guards (`ownReadsG`: the bytes stored there, whatever they are, read as
`xs` off a snapshot `m₀` whose global records the caller's state has), the call returns, the array
holds `xs.map (· + k)`, and the caller gets its stack and blocks' records back (`KeptG`); no run
has UB or diverges. Any other owned memory passes the call (the frame rule): the call writes only
the array. -/
theorem add_all_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n k : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (addArg a s₀)), .int 32 (.val n), .int 32 (.val k)] ∧
        (WriterInvG g s₀ (addArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 xs r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (addArg a s₀)), .int 32 (.val n), .int 32 (.val k)] ∧
        WriterInvG g s₀ (addArg a s₀) s ∧ (globOf s₀.mem).blocks = (globOf m₀).blocks)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownReadsG m₀ 32 a Perm.full .write 4 xs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hB⟩ => ?_⟩
    subst hs
    have hR := (GuardsKept.of_blocks hB).room hA.1
    have hb : a.blk ≠ 0 := hR.1
    have hroot : rootsNeeded {} addMod.f0 {}
        [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)] = true := by root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl)
          (.cons (Or.inl rfl) (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [add_all_rootVals a hb n k s]
    · exact ⟨enter_inv g a n k s hc hroot, hB⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hB₀ => ?_
    exact ((add_all_body mdl g s₀ m₀ hB₀ (addArg a s₀) xs n k hL hn hov).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot _ _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back _ _ _ _ _), hr.2⟩

/-! ## The empty array -/

/-- **`add_all`'s body on an empty array**, its pointer `p` whatever it is: it returns and gives
the caller its state (`St.KeptR s₀`); no UB. The cut map is the entry and the exit with the state
inside the call unchanged (`InCallKept`) and nothing owned: the loop's labels are not reached. -/
theorem add_all_body_nil (mdl : Module) (g : FnId) (s₀ : St) (p : Ptr) (k : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g addMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val k)]))
      (fun _ s _ r => InCallKept g s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have htop : ∀ s, InCallKept g s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  refine (LTriple.runBM_total_of (cutOf (envN p k) (InCallKept g s₀) emp) (μ 0) _
    (fun ⟨l, ρ⟩ => ?_) _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutOf, envN] using htop
  | 3 =>
    llvm_lvcgen [cutOf, envN] specs [ltripleL_popFrame_kept s₀ (InCallKept g s₀) (fun _ h => h)]
      using htop
  | 1 => exact LTriple.of_cutOf_false fun _ h => h
  | 2 => exact LTriple.of_cutOf_false fun _ h => h
  | _ + 4 => exact LTriple.of_cutOf_false fun _ h => h

/-- **`add_all` on an empty array**, total correctness, at default `-O1`: in every module `mdl`
that has `add_all` as its function `g`, from a caller state `s₀` where `add_all` is not active and
the pointer's block exists (the entry's check; `a` null or not, with or without roots: no element
is accessed), owning nothing, the call returns and gives the caller its stack, blocks and bytes
(`St.KeptR`); no run has UB or diverges. -/
theorem add_all_local_nil (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (hx : xs = []) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (tys : List Ty) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  subst hx
  obtain rfl : n = 0#32 := by apply BitVec.eq_of_toNat_eq; simp at hL ⊢; omega
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      (∃ p, ρ = #[.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val k)]) ∧ InCallKept g s₀ s ∧
        emp r)
    ((ltripleL_enterFn {} mdl g [.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val k)] {}
      (Ψ := fun ρ _ s _ => (∃ p, ρ = #[.ptr (.val p), .int 32 (.val 0#32), .int 32 (.val k)]) ∧
        InCallKept g s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hp⟩ => ?_⟩
    subst hs
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.cons (Or.inl rfl)
          (.nil _ _))),
        trivial, ?_, InCallR.enter _ _ _ _ _ s,
        by rw [enterR_mem]; exact enterSt_topFrameEmpty {} g (addMod.f0.attrs.meet {}) s,
        by rw [enterR_mem]; rfl,
        by rw [enterR_mem]; rfl⟩
    by_cases hb : a.blk = 0
    · have hroot : rootsNeeded {} addMod.f0 {}
          [.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val k)] = false := by
        root_simp [hb]
      rw [enterR_of_unrooted s hroot]
      exact ⟨a, rfl⟩
    · have hroot : rootsNeeded {} addMod.f0 {}
          [.ptr (.val a), .int 32 (.val 0#32), .int 32 (.val k)] = true := by
        root_simp [hb]
      rw [enterR_of_rooted s hroot]
      simp only [add_all_rootVals a hb _ _ s]
      exact ⟨_, rfl⟩
  · refine LTriple.pure_pre fun ⟨p, hρ⟩ => ?_
    subst hρ
    exact add_all_body_nil mdl g s₀ p k _

/-! ## The native contract's corollaries -/

/-- **`add_all` from an unattributed caller** (`add_all_local` with
`StG.CallerPasses.of_untaggedFree`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_all_local_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0)
    (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        s.addrs.errno = none) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (add_all_local mdl g hg a xs n k hL hn hov tys m₀ s₀).pre
    fun _ _ _ _ ⟨⟨hs, hna, ⟨hu, hids, hen⟩, hB⟩, hr⟩ =>
    ⟨⟨hs, hna, ⟨.of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen),
      .of_untaggedFree hu hids ha true (StG.errnoAt_of_none hen)⟩, hB⟩, hr⟩

/-- **`add_all` from the environment, over owned memory**: in the module of `add_all` alone, from
a state where it is not active, whose activations restrict no unbased access and whose ids are
fresh, on the array `xs` owned in full by its values at `a` (no root) with its write guards in that
state, `n = |xs|` and no `x + k` overflowing, the call leaves `xs.map (· + k)` in the array; no run
has UB or diverges. The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_all_local_env (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (tys : List Ty) :
    LTriple stL
      (Module.call {} addMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => (0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none)) ∧
        ownReadsG s.mem 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => v = .ret .unit ∧ ownReads s.mem 32 a Perm.full (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (LTriple.exists (A := St) fun s₀ =>
    (add_all_local_spec addMod 0 addMod.get_f0 a ha xs n k hL hn hov tys s₀.mem s₀).post
      fun _ _ _ _ _ ⟨⟨hv, hk⟩, hr⟩ => ⟨hv, ownReads_congr hk.blocks hr.2⟩).pre
    fun _ s _ _ ⟨hP, hr⟩ => ⟨s, ⟨rfl, hP.1, hP.2, rfl⟩, hr⟩

/-- **The caller's facts across `add_all`'s activation** (`ltripleL_frame_keptG`, the call rule
that frames the policy state): what `add_all_local` asks of its caller (not active, its
activations' verdicts on `a`, the snapshot's global records) holds again after the call, so the
caller may call it again. -/
theorem add_all_local_again (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0)
    (a : Ptr) (xs : List (BitVec 32)) (n k : BitVec 32) (hL : xs.length = n.toNat)
    (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false) (tys : List Ty)
    (m₀ : Mem) :
    LTriple stL
      (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      (fun _ s _ r => (g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 32 a Perm.full .write 4 xs r)
      (fun v _ s _ r => (v = .ret .unit ∧ (g ∉ s.active ∧
        (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks)) ∧
        ownReadsG m₀ 32 a Perm.full .write 4 (xs.map (· + k)) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (ltripleL_frame_keptG (fun s₀ => add_all_local mdl g hg a xs n k hL hn hov tys m₀ s₀)
    (Φ := fun s => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      (globOf s.mem).blocks = (globOf m₀).blocks)
    (fun _ _ ⟨hna, hc, hB⟩ hk =>
      ⟨hk.active ▸ hna, ⟨keptGStable_callerPasses a false _ _ hc.1 hk,
        keptGStable_callerPasses a true _ _ hc.2 hk⟩, hk.blocks.trans hB⟩)).pre
    fun _ _ _ _ ⟨hP, hr⟩ => ⟨⟨hP, hP⟩, hr⟩

/-! ## The original statements, from the native contracts -/

/-- **`add_all`, total correctness, relative to its caller, from any caller that lets the reads
and writes through `a` pass** (default `-O1`: `%a` is `nofree captures(none)`, the function `nofree
norecurse nosync nounwind memory(argmem: readwrite)`): in every module `mdl` that has `add_all` as
its function `g`, from any caller state `s₀` where `add_all` is not active (its `norecurse`) and
whose activations let a read and a write through `a` pass (`StG.CallerPasses a false`,
`StG.CallerPasses a true`: an unattributed caller with an untagged `a`; an `-O1` caller passing its
own parameter's pointer, `StG.CallerPasses.ofEntered`), with `a` (it may carry roots) pointing to the
writable `int`s `xs`, `n = |xs|`, no `x + k` overflowing, and a well-formed memory: the call leaves
`xs.map (· + k)` in `a` and **writes nothing else**: the caller's memory is `s₀`'s but for `a`'s
`|xs|` `int`s, its stack kept (`St.WritesOnlyR (wset a xs)`); no run has UB or diverges. From
`add_all_local` (a non-empty array, `triple_of_writer32R`) and `add_all_local_nil`. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem add_all_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n k : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset a xs) s₀ s ∧
      IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ := by
  refine ⟨fun o s h ⟨hs, hna, hc, hA, hW, hf⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.mem.meta? a.blk).isSome = true ∧ s.mem.Wf⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret .unit ∧ St.KeptR s₀ s; ET⦄ := by
      llvm_from_native add_all_local_nil mdl g hg a xs hx n k hL tys s₀
    subst hs hx
    refine (triple_post_mono T fun _ _ _ _ ⟨hr, hk⟩ =>
      ⟨hr, hk.writesOnlyR _, IntArrW.congr hA hk.blocks hk.contents⟩).le_wp o s h
      ⟨rfl, hna, IntArrOrNull.blk_isSome (Or.inl hA.1), hW⟩
  · have T : ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧
          (s.CallerPasses a false ∧ s.CallerPasses a true) ∧ IntArrW s.mem 32 4 4 a xs ∧
          s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
        Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩
        ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset a xs) s₀ s ∧
          IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ := by
      llvm_from_native add_all_local mdl g hg a xs n k hL hn hov tys s₀.mem s₀ using hpos
    exact T.le_wp o s h ⟨hs, hna, hc, hA, hW, hf⟩

/-- **`add_all` at a call site, from any caller that lets the reads and writes through `a` pass**
(`spec_of_contract_writesR_total`): a caller that meets `add_all_rel`'s precondition continues from
every state that writes only `a`'s `int`s from its own, keeps its stack, and holds `xs.map (· + k)`
there. -/
theorem add_all_rel_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0) (a : Ptr)
    (xs : List (BitVec 32)) (n k : BitVec 32) (hL : xs.length = n.toNat) (hn : n.msb = false)
    (hov : ∀ x ∈ xs, x.saddOverflow k = false) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
          IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (wset a xs) s s' →
          IntArrW s'.mem 32 4 4 a (xs.map (· + k)) → Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.CallerPasses a false ∧ s.CallerPasses a true) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4)))
    (fun s₀ => add_all_rel mdl g hg a xs n k hL hn hov tys s₀) Q EU

/-- **`add_all` from an unattributed caller** (`add_all_rel` with
`StG.CallerPasses.of_untaggedFree`): from any caller state `s₀` where `add_all` is not active, whose
activations restrict no access based on none of their parameters (`StG.untaggedFree`) and whose
activation ids are fresh (`StG.IdsBelow`), with `a` carrying no root.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_all_rel_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0)
    (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
      s.addrs.errno = none) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (wset a xs) s₀ s ∧
      IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ :=
  ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hen⟩, hA⟩ =>
    (add_all_rel mdl g hg a xs n k hL hn hov tys s₀).le_wp o s h
      ⟨hs, hna, ⟨.of_untaggedFree hu hids ha false (StG.errnoAt_of_none hen),
        .of_untaggedFree hu hids ha true (StG.errnoAt_of_none hen)⟩, hA⟩⟩

/-- **`add_all` at a call site, from an unattributed caller** (`spec_of_contract_writesR_total`
over `add_all_rel_spec`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_all_call (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some addMod.f0)
    (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple (Module.call {} mdl ⟨.fn g, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩)
      ((fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
          IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))) ⊓
        fun o s _ => ∀ s' h', St.WritesOnlyR (wset a xs) s s' →
          IntArrW s'.mem 32 4 4 a (xs.map (· + k)) → Q (.ret .unit) o s' h')
      Q (EU, DivPost.total) :=
  spec_of_contract_writesR_total
    (P := fun _ s _ => g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4)))
    (fun s₀ => add_all_rel_spec mdl g hg a ha xs n k hL hn hov tys s₀) Q EU

/-- **`add_all`, total correctness, from the environment**: in the module of `add_all` alone,
from a state where it is not active, whose activations restrict no unbased access and whose ids are
fresh, on a writable array `a` of the `int`s `xs` (no root) in a well-formed memory, with
`n = |xs|` and `x + k` overflowing for no element, the call leaves `xs.map (· + k)` in `a`; no run
has UB or diverges. A corollary of `add_all_rel_spec`.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem add_all_spec (a : Ptr) (ha : a.tags = []) (xs : List (BitVec 32)) (n k : BitVec 32)
    (hL : xs.length = n.toNat) (hn : n.msb = false) (hov : ∀ x ∈ xs, x.saddOverflow k = false)
    (tys : List Ty) :
    ⦃fun _ s _ => 0 ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ s.addrs.errno = none) ∧
      IntArrW s.mem 32 4 4 a xs ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem a (xs.length * 4))⦄
      Module.call {} addMod ⟨.fn 0, [.ptr (.val a), .int 32 (.val n), .int 32 (.val k)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ IntArrW s.mem 32 4 4 a (xs.map (· + k)); ET⦄ :=
  ⟨fun o s h hp => (triple_post_mono (add_all_rel_spec addMod 0 addMod.get_f0 a ha xs n k hL hn
    hov tys s) (fun _ _ _ _ hq => ⟨hq.1, hq.2.2⟩)).le_wp o s h ⟨rfl, hp⟩⟩

end

end BenchProofs.B2.AddAll

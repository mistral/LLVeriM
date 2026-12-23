import VersoManual
import LLVM2Lean
import LLVM2Lean.Kit

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Worked examples" =>
%%%
tag := "examples"
%%%

The first page proved a function of one block, with no loop, no memory and no call of another
defined function ({ref "how-to-verify"}[How to verify a program with LLVM2Lean]). Its route has
four steps: state a contract on the call of the function; walk the body over the memory the
function owns; enter the call; and read the result as a statement about the whole state
({ref "how-to-verify-the-proof"}[The proof]).

This chapter carries four proofs to the end: the contracts of `gcd` with its `main` and of
`str_len`, the undefined behaviour of a run of `spin_cpp_nt`, and the absence of barrier divergence
in every launch of the GPU kernel `swap`. The first three items extend that route, the last two
take other routes:

- a loop adds an assertion at chosen blocks and a number that decreases from block to block;
- a call inside a body uses the callee's contract instead of its body;
- memory adds the cells a function owns, and an entry that gives a pointer argument a root;
- a proof that a program has undefined behaviour, here a property of the run that the detector
  finds, needs one run, so it goes by evaluation;
- a property of every schedule of a GPU launch follows from facts decided on the kernel's code.

The programs come from the package's benchmark programs, C functions as `clang -O1` compiles them
(`bench/b2/`), and from its validation cards, small programs with the verdict each optimisation
level should give (`bench/cases/`; {ref "fidelity-the-validation-cards"}[The validation cards]). The
package proves them in its libraries `BenchProofs` and `CaseStudies`, as a user would. The GPU
kernel of the last section is one of the package's tests of launches, in its library `Tests`. This
page copies the proofs rather than importing them, since a page shows only its own blocks. The
manual's build elaborates every block, the hidden helpers included, so a proof that stops working
fails the build; a guard after each section fixes the axioms its theorems rest on, so a `sorry`
fails it too.

*Running example.* Euclid's algorithm, `gcd`, with a `main` that calls it three times, is the
program of the first two sections: "A loop" proves `gcd`, and "A call" proves `main` from `gcd`'s
contract. Each tool a section uses is explained in another chapter, linked at its first use.

```lean -show
namespace Examples

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own

/-- The natural number an integer value holds (`0` for anything else). -/
def Val.natD : Val → Nat
  | .int _ (.val x) => x.toNat
  | _ => 0

@[simp] theorem Val.natD_int (w : Nat) (x : BitVec w) :
    Val.natD (.int w (.val x)) = x.toNat := rfl

/-- Close an environment equation `Env.jump ρ k vs = #[…]` whose right side has existential
witnesses still to choose: compute the jump, then unify componentwise. -/
macro "env_eq" : tactic =>
  `(tactic| (simp only [Env.jump]; simp; try (and_intros <;> rfl)))
```

# A loop
%%%
tag := "examples-a-loop"
%%%

A loop is proved by naming the blocks where the proof stops and stating what holds at the start of
each, a _cut map_, and by giving a number, the _measure_, that decreases at every jump from block to
block, so at each round of the loop. Each block is then walked once, and a rule of FVM's assembles
the blocks' results into one for the whole body. The cut makes the walk possible: on a back edge a
walk would never stop. The measure gives termination, which the contract claims; without it the
result would hold only of the runs that end.

`gcd` is Euclid's algorithm on `unsigned`, and `main` calls it on three pairs and returns the sum,
33 (`bench/cases/pilot/src/gcd.c`):

```
__attribute__((noinline)) unsigned gcd(unsigned a, unsigned b) {
  while (b != 0) {
    unsigned t = a % b;
    a = b;
    b = t;
  }
  return a;
}

int main(void) {
  unsigned r = gcd(1071u, 462u); /* 21 */
  r += gcd(0u, 5u);              /* 5: the loop runs once, 0 % 5 = 0 */
  r += gcd(7u, 0u);              /* 7: the loop does not run */
  return (int)r;                 /* exit code 33 */
}
```

At `-O1`, clang 23.1.6 compiles `gcd` to three blocks (`bench/cases/pilot/ll/gcd.O1.ll`):

```
define dso_local i32 @gcd(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %cmp.not4 = icmp eq i32 %b, 0
  br i1 %cmp.not4, label %while.end, label %while.body

while.body:
  %a.addr.06 = phi i32 [ %b.addr.05, %while.body ], [ %a, %entry ]
  %b.addr.05 = phi i32 [ %rem, %while.body ], [ %b, %entry ]
  %rem = urem i32 %a.addr.06, %b.addr.05
  %cmp.not = icmp eq i32 %rem, 0
  br i1 %cmp.not, label %while.end, label %while.body, !llvm.loop !9

while.end:
  %a.addr.0.lcssa = phi i32 [ %a, %entry ], [ %b.addr.05, %while.body ]
  ret i32 %a.addr.0.lcssa
}
```

The compiler has rotated the loop: the test `b != 0` sits in `%entry`, before the first round, and
again at the end of `%while.body`, on the remainder that becomes the next `b`. At the start of each
round the phis `%a.addr.06` and `%b.addr.05` hold `a` and `b`. The back edge's `!llvm.loop` metadata
marks the loop `mustprogress`, which the contract's proof of termination makes moot.

The module is read into Lean in code not shown, by the package's `ll_def` with the text of
`gcd.O1.ll` as a string literal, as in the package's own proof, not a file as on the first page:
`gcdMod` is the module, `gcdMod.f0` is `gcd` and `gcdMod.f1` is `main`. The command
`llvm_labels gcdMod` then names each block by its source label, `L.entry`, `L.while_body` and
`L.while_end` for `gcd`'s, constants equal to the numbers 0, 1 and 2 by which the semantics labels
the blocks, so that a cut map can be keyed on the names
({ref "kits-named-verification-conditions"}[Named verification conditions]).

```lean -show
namespace Gcd

ll_def gcdMod "; ModuleID = 'src/gcd.c'
source_filename = \"src/gcd.c\"
target datalayout = \
  \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @gcd(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %cmp.not4 = icmp eq i32 %b, 0
  br i1 %cmp.not4, label %while.end, label %while.body

while.body:                                       ; preds = %entry, %while.body
  %a.addr.06 = phi i32 [ %b.addr.05, %while.body ], [ %a, %entry ]
  %b.addr.05 = phi i32 [ %rem, %while.body ], [ %b, %entry ]
  %rem = urem i32 %a.addr.06, %b.addr.05
  %cmp.not = icmp eq i32 %rem, 0
  br i1 %cmp.not, label %while.end, label %while.body, !llvm.loop !9

while.end:                                        ; preds = %while.body, %entry
  %a.addr.0.lcssa = phi i32 [ %a, %entry ], [ %b.addr.05, %while.body ]
  ret i32 %a.addr.0.lcssa
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @gcd(i32 noundef 1071, i32 noundef 462)
  %call1 = tail call i32 @gcd(i32 noundef 0, i32 noundef 5)
  %add = add i32 %call1, %call
  %call2 = tail call i32 @gcd(i32 noundef 7, i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable \
  \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable \
  \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.6 (https://github.com/llvm/llvm-project \
  5b10d2d74929eae78912771222c9855af97496f4)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = distinct !{!9, !10, !11}
!10 = !{!\"llvm.loop.mustprogress\"}
!11 = !{!\"llvm.loop.unroll.disable\"}
"

llvm_labels gcdMod

open Examples.Gcd.gcdMod.f0

section
variable [Who]

/-- The arguments of a call of `gcd`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The mathematical result, at width 32. -/
def gcdBV (a b : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Nat.gcd a.toNat b.toNat)

/-- The postcondition: the result `gcd a b`, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (gcdBV a b))) ∧ St.Kept s₀ s
end
```

*The contract.* The statement has the first page's shape
({ref "how-to-verify-stating-the-contract"}[Stating the contract]). In any module `mdl` whose
function `g` is this `gcd`, from a caller state `s₀` where `gcd` is not active and whose memory is
well formed, a call with two defined `i32` arguments returns `Nat.gcd a b` at 32 bits and keeps the
caller's state.

`[Who]` is the running thread, which a step of the semantics may read; the theorems bind it, so they
hold for any thread. An assertion reads the oracle, the state and the history of events
(`fun _ s _`). {name LLVM2Lean.IR.ET}`ET` allows no outcome other than a return, so the call
reaches no undefined behaviour and never answers `unsupported`, the outcome of a run that reaches
what the semantics does not model
({ref "coverage-where-the-semantics-answers-unsupported"}[Where the semantics answers
`unsupported`]); and it asks total correctness, so no run diverges
({ref "program-logic-function-contracts"}[Function contracts]).

Code not shown defines `args a b`, the argument list, `gcdBV a b`, the result as a bit vector, and
`Post`, the postcondition: the call returns `gcdBV a b`, and
{name LLVM2Lean.IR.St.Kept}`St.Kept s₀ s` holds. It says that the caller's blocks and their
contents, its memory frames, its activations' records, its active functions, root flag and stack
usage are unchanged ({ref "program-logic-function-contracts"}[Function contracts]). `gcd` must not
be active because clang marked it `norecurse`, and the semantics makes a call that closes a cycle
through such a function undefined.

```lean
/-- `gcd`'s contract, as the function `g` of a module `mdl`, called from `s₀`. -/
abbrev Contract [Who] (mdl : Module) (g : FnId) (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    Prop :=
  ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
    Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩
  ⦃Post a b s₀; ET⦄
```

*The cut map and the measure.* `cut` is keyed on the source labels
({ref "kits-named-verification-conditions"}[Named verification conditions]). An assertion takes
the cut point, a label with the basic block's value environment `ρ`, then the oracle, the state, the
history and `rs`, the memory the proof owns there.

`ρ` is laid out as {ref "program-logic-function-contracts"}[Function contracts] says, and each
instruction appends its result. `%entry` starts with the arguments `a` and `b`, and ends with
`%cmp.not4` appended. `%while.body`, which `%entry` dominates, starts with five values: `a`, `b`,
`c` for `%cmp.not4`, which the proof never needs, then its phis `%a.addr.06` and `%b.addr.05` as `x`
and `y`. `%while.end` starts with `a`, `b`, `c` and its phi.

At `%while.body` the assertion asks `y ≠ 0` and `gcd x y = gcd a b`, the loop's invariant; at
`%while.end` the phi holds the result. Every assertion also says that the state is inside the call
from `s₀` (`InCall`), that `gcd`'s memory frame holds no block
(`TopFrameEmpty`; {ref "memory-frame-ownership-in-one-record"}[Memory frames]), and that the proof
owns no memory (`MProp.emp`), since `gcd` touches none. The measure `μ` is `y + 1` at `%while.body`,
so that it can decrease to 0 on the exit to `%while.end`, and at the entry a number greater than any
such value.

```lean
section
variable [Who]

/-- The cut map: what holds at the entry, at `%while.body` and at `%while.end`. -/
def cut (a b : BitVec 32) (s₀ : St) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (L.entry, ρ), _, s, _, rs => ρ = (args a b).toArray ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp rs
  | (L.while_body, ρ), _, s, _, rs => (∃ c x y, ρ = #[.int 32 (.val a), .int 32 (.val b), c,
      .int 32 (.val x), .int 32 (.val y)] ∧ y ≠ 0 ∧
      Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧
      MProp.emp rs
  | (L.while_end, ρ), _, s, _, rs => (∃ c, ρ = #[.int 32 (.val a), .int 32 (.val b), c,
      .int 32 (.val (gcdBV a b))]) ∧ (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs
  | _, _, _, _, _ => False

/-- The measure: at `%while.body`, the divisor `y` plus one. -/
def μ : Label × Env → Nat
  | (L.entry, _) => 2 ^ 32 + 1
  | (L.while_body, ρ) => Val.natD (ρ.getD 4 .unit) + 1
  | _ => 0

end
```

*The block triple.* `BT` is the statement each block lemma proves. It is a _local triple_, FVM's
triple over the part of the memory a program owns, which holds beside any assertion on the rest
({ref "memory-layer-the-local-triple" (remote := "fvm")}[FVM's manual, "The local triple"];
{ref "ownership-local-triples"}[Local triples]). It runs the block at label `l` from the value
environment `ρ`, through `stL`, the lens that shows the LLVM state to FVM's logic. From inside the
call, the block either returns with the postcondition or jumps to a block of the cut map, whose
assertion must then hold with a smaller measure (`blockPost`); errors are excluded (`False`) and the
triple is total. Another loop copies it with its own cut map, measure and postcondition.

```lean
section
variable [Who]

/-- A block's local triple: from inside the call, the postcondition at a return, the cut map with a
smaller measure at a jump (`blockPost`). -/
abbrev BT (mdl : Module) (g : FnId) (a b : BitVec 32) (s₀ : St) (l : Label) (ρ : Env)
    (call : CallTarget → M Ret) : Prop :=
  LTriple stL (fnBody {} mdl call g gcdMod.f0 (l, ρ)).run
    (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
    (blockPost (cut a b s₀) μ (fun v o s hi rs => Post a b s₀ v o s hi ∧ MProp.emp rs) (l, ρ))
    (fun _ _ _ _ => False) DivPost.total

end
```

*The loop block.* The two lemmas are arithmetic on bit vectors, the gcd when the remainder is zero
and Euclid's step. `blk_while_body` proves `%while.body` from its invariant, by one walk.

`llvm_lvcs` walks the block ({ref "ownership-the-walk"}[The walk]) and leaves, as named goals, the
obligations it cannot close ({ref "kits-named-verification-conditions"}[Named verification
conditions]); `vcs_eq 4` checks that four are left. The block has two exits, and each asks two
things: `.inv`, the target's assertion, and `.dec`, the smaller measure. The names give the target
by its source label: `while_body` is the back edge to `%while.body`, and `while_end` the exit to
`%while.end`. The hypotheses of the walk's case splits are named after the block's branch
condition, `%cmp.not`: `h_cmp_not`, `h_cmp_not_2`, in the order met.

*The divisor.* `urem` is undefined when its divisor is zero (LangRef `c46feed`, "'urem'
Instruction"), so the walk first splits on the divisor. The zero case contradicts `hy : y ≠ 0`, from
the invariant, and is closed; the other gives `h_cmp_not`, that `y` is not zero. Without `hy`, the
walk leaves a fifth goal, the zero divisor's. So `y ≠ 0` does two jobs: the loop's condition, and
the `urem`'s definedness. The branch on the remainder gives `h_cmp_not_2`.

On the exit, `while_end.inv` asks that the result is `gcd a b`, which `gcd_of_umod_zero` gives from
the zero remainder, `h_cmp_not_2`; `while_end.dec` holds since the measure is 0 at `%while.end`. On
the back edge, `while_body.inv` asks that the gcd is kept, Euclid's step, and `while_body.dec` that
the remainder is smaller than the divisor.

```lean
section
variable {w : Who}

/-- `gcd x y` where `x % y = 0` is `y`. -/
theorem gcd_of_umod_zero (x y : BitVec 32) (h : x.umod y = 0#32) :
    Nat.gcd x.toNat y.toNat = y.toNat := by
  have hm : x.toNat % y.toNat = 0 := by
    have := congrArg BitVec.toNat h; simpa [BitVec.toNat_umod] using this
  exact Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero hm)

/-- Euclid's step on the bits. -/
theorem gcd_step (x y : BitVec 32) :
    Nat.gcd y.toNat (x.umod y).toNat = Nat.gcd x.toNat y.toNat := by
  have h : (x.umod y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
  rw [h, Nat.gcd_comm y.toNat, ← Nat.gcd_rec, Nat.gcd_comm]

/-- `%while.body`, from its invariant: Euclid's step, then `%while.end` or `%while.body`. -/
theorem blk_while_body (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32) (c : Val)
    (x y : BitVec 32) (hy : y ≠ 0) (hg : Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat)
    (call : CallTarget → M Ret) :
    BT mdl g a b s₀ L.while_body
      #[.int 32 (.val a), .int 32 (.val b), c, .int 32 (.val x), .int 32 (.val y)] call := by
  llvm_lvcs [cut, blockPost]
  vcs_eq 4
  case while_end.dec => simp [μ]
  case while_end.inv =>
    rw [gcdBV, ← hg, gcd_of_umod_zero x y (by simpa using h_cmp_not_2)]; simp
  case while_body.dec =>
    have : (x.umod y).toNat = x.toNat % y.toNat := BitVec.toNat_umod
    have := Nat.mod_lt x.toNat (Nat.pos_of_ne_zero (by simpa [← BitVec.toNat_inj] using hy))
    simp [μ, Val.natD]; omega
  case while_body.inv => rw [gcd_step, hg]
```

*The body.* `gcd_body` assembles the three blocks with FVM's rule for a control-flow graph,
{name FVM.Memory.LTriple.runBM_total}`LTriple.runBM_total`, which takes a cut map, a measure and a
block triple per label, and gives a total triple for the run from the entry
({ref "memory-layer-loops-graphs-and-recursion" (remote := "fvm")}[FVM's manual, "Loops, graphs and
recursion"]). The `.pre` after it turns the entry's assertion into the body's precondition, the
entry's environment being the argument array (`rfl`). The proof has one case per label:

- `%entry` is walked in place and leaves three goals: on the jump to `%while.end` when `b = 0`,
  that the result `a` is `gcd a 0` and the measure's decrease; on the jump to `%while.body`, the
  measure's decrease, the walk closing the invariant's first instance itself.
- `%while.body`'s assertion is an existential over `c`, `x` and `y`. `LTriple.exists` takes them as
  variables, `LTriple.pure_pre` moves the pure facts out of the precondition, and `blk_while_body`
  applies once `ρ` is rewritten (`hρ ▸`); its postcondition is the rule's up to a case split on
  the result (`.post`).
- `%while.end` pops `gcd`'s memory frame and returns. The pop's specification for a call entered
  without roots, `ltripleL_popFrame_keptU`, turns the facts about the state inside the call into
  `St.Kept s₀`; `str_len`, entered with a root, uses `ltripleL_popFrame_kept`
  ({ref "ownership-calls-in-a-body"}[Calls in a body] lists the pop rules).
- Any other label's assertion is `False`.

```lean
/-- `gcd`'s body, from inside the call from `s₀`: it returns `gcd a b` and gives the caller its
state back. -/
theorem gcd_body (s₀ : St) (mdl : Module) (g : FnId) (a b : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g gcdMod.f0) (L.entry, (args a b).toArray))
      (fun _ s _ rs => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      (fun v o s hi rs => Post a b s₀ v o s hi ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cut a b s₀) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | L.entry =>
    llvm_lvcs [cut, args]
    vcs_eq 3
    case while_end.dec => simp [μ]
    case while_end.inv =>
      simp only [beq_iff_eq] at h_cmp_not4; subst h_cmp_not4
      simp [gcdBV]
    case while_body.dec => simp [μ, Val.natD]; omega
  | L.while_body =>
    refine (LTriple.exists (A := Val × BitVec 32 × BitVec 32)
      (P := fun ⟨c, x, y⟩ _ s _ rs => (ρ = #[.int 32 (.val a), .int 32 (.val b), c,
        .int 32 (.val x), .int 32 (.val y)] ∧ y ≠ 0 ∧
        Nat.gcd x.toNat y.toNat = Nat.gcd a.toNat b.toNat) ∧
        (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ MProp.emp rs)
      fun ⟨c, x, y⟩ => LTriple.pure_pre fun ⟨hρ, hy, hg⟩ => hρ ▸
        (blk_while_body s₀ mdl g a b c x y hy hg call).post
          fun v _ _ _ _ h => by cases v <;> exact h).pre
      fun _ _ _ _ ⟨⟨c, x, y, h⟩, hs⟩ => ⟨⟨c, x, y⟩, h, hs⟩
  | L.while_end =>
    llvm_lvcs [cut] specs [ltripleL_popFrame_keptU s₀ (fun s => InCall s₀ s ∧
      TopFrameEmpty s.mem) (fun _ h => h)]
    vcs_eq 0
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h
```

*The entry.* `gcd_kept` turns the body's triple into the call's, a local triple over owned memory:
the _native contract_ ({ref "ownership-local-triples"}[Local triples]). It is the first page's entry
step, by the general rule `ltripleL_call_of_body`, as in the package's proof, where the first page
used its case for an entry that roots nothing, `ltripleL_call_unrooted`
({ref "ownership-calls-in-a-body"}[Calls in a body] says which entry rule fits when). It is given:

- `hg`, that function `g` is `gcd`, and `rfl`, the entry's checks on the text, decided by
  evaluation;
- `A`, the caller's precondition, and the caller's side of the entry: no `norecurse` cycle
  (`NorecOK.of_not_mem`, from `g ∉ s.active`), each integer argument's entry check
  (`Or.inl rfl`), and room for the call's stack charge (`trivial`, with no stack budget);
- the body's triple from the state the entry makes, which `enterR_of_unrooted` computes, since no
  argument of `gcd` needs a root (the first page's second `rfl`).

```lean
/-- `gcd`'s call over owned memory, from its body by the entry rule. -/
theorem gcd_kept (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args a b, tys, {}⟩ : M Ret)
      (fun _ s _ rs => (s = s₀ ∧ g ∉ s.active) ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val (gcdBV a b))) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) hg rfl (A := fun s => s = s₀ ∧ g ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2,
      .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (gcd_body s₁ mdl g a b _).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, he⟩
```

*The contract.* `llvm_from_native` lifts the native contract to the contract on the whole state, a
_whole-state statement_ ({ref "ownership-back-to-whole-state-statements"}[Back to whole-state
statements]). The guard below fixes the axioms `gcd_spec` rests on, Lean's three; the guards of the
other theorems are not shown.

```lean
/-- **`gcd`'s contract, for every `a` and `b`.** -/
theorem gcd_spec (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some gcdMod.f0)
    (a b : BitVec 32) (tys : List Ty) (s₀ : St) : Contract mdl g a b tys s₀ := by
  unfold Contract
  llvm_from_native (gcd_kept mdl g hg a b tys s₀)

end
```

```lean
/--
info: 'Examples.Gcd.gcd_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gcd_spec
```

```lean -show
/--
info: 'Examples.Gcd.gcd_of_umod_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms gcd_of_umod_zero

/--
info: 'Examples.Gcd.gcd_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms gcd_step

/--
info: 'Examples.Gcd.blk_while_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms blk_while_body

/--
info: 'Examples.Gcd.gcd_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gcd_body
```

# A call
%%%
tag := "examples-a-call"
%%%

A caller uses its callee's contract at the call site; it does not walk the callee's body again.
Walking it would repeat the callee's proof at every call, and would not end for a recursive
function. The contract must also say what the call keeps of the caller's state: the caller's facts
hold before the call, and a contract silent about the rest of the state would lose them at the
first call ({ref "program-logic-what-a-call-keeps"}[What a call keeps]).

The contract a caller uses is the native one, `gcd_kept`, since the caller's proof is itself a walk
over owned memory; the whole-state statement `gcd_spec` is the one a user reads and cites. Only the
latter asks `s.mem.Wf` ({ref "ownership-back-to-whole-state-statements"}[Back to whole-state
statements] says why).

`main` is one block: three calls of `gcd` on constants, two `add`s, and the return of the sum.

```
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @gcd(i32 noundef 1071, i32 noundef 462)
  %call1 = tail call i32 @gcd(i32 noundef 0, i32 noundef 5)
  %add = add i32 %call1, %call
  %call2 = tail call i32 @gcd(i32 noundef 7, i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
}
```

*What the basic block keeps.* `Inv` holds of the state between `main`'s calls: its memory frame
holds no block, the state is inside the call from `s₀`, and `gcd`, function 0, is not active, which
`gcd`'s contract asks.

```lean
section
variable [Who]

/-- What `main`'s block keeps between its calls. -/
structure Inv (s₀ s : St) : Prop where
  /-- `main`'s memory frame holds no block. -/
  top : TopFrameEmpty s.mem
  /-- In the call from `s₀`. -/
  inc : InCall s₀ s
  /-- `gcd` is not active. -/
  na : 0 ∉ s.active

end
```

The cut map of `main` has one entry, for the block's start: no value in scope, since `main` takes
no argument, and `Inv`. Its label is the number 0, as in the package's proof, rather than a name
from `llvm_labels`; the measure is constant, since the block has no back edge.

```lean
section
variable [Who]

/-- The cut map of `main`: its one block, from its entry. -/
def cutM (s₀ : St) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, rs => ρ = #[] ∧ Inv s₀ s ∧ MProp.emp rs
  | _, _, _, _, _ => False

end
```

```lean -show
section
variable {w : Who}

theorem Inv.kept {s₀ s s' : St} (h : Inv s₀ s) (hk : St.Kept s s') : Inv s₀ s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.top
  exact ⟨⟨fr, frs, hk.frames.trans hf, he⟩, h.inc.kept hk, by rw [hk.active]; exact h.na⟩
```

`gcd_keep` is `gcd`'s native contract in the form a call site uses, by
{name LLVM2Lean.IR.Own.ltripleL_call_keep}`ltripleL_call_keep`: from a state where `Inv` holds,
with any assertion `G` beside the empty memory `gcd` owns, the call returns `gcd a b`, `Inv` still
holds, and `G` is untouched. The rule asks for two facts. `Inv` gives the contract's precondition,
`gcd` not active; and `St.Kept` preserves `Inv` (`Inv.kept`, not shown), since a state the call
gives back has the caller's memory frames, blocks and active functions.

```lean
open MProp in
/-- `gcd`'s contract at a call inside `main`'s block, `main`'s facts kept. -/
theorem gcd_keep (s₀ : St) {a b : BitVec 32} {tys : List Ty}
    (G : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) :
    LTriple stL (Module.call {} gcdMod ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], tys, {}⟩)
      (fun _ s _ r => Inv s₀ s ∧ (MProp.emp ∗ G) r)
      (fun v _ s _ r => v = .ret (.int 32 (.val (gcdBV a b))) ∧ Inv s₀ s ∧ (MProp.emp ∗ G) r)
      QE DivPost.total :=
  ltripleL_call_keep (fun _ h => h.na) (fun _ _ h hk => h.kept hk)
    (gcd_kept gcdMod 0 rfl a b tys) G QE
```

*The block.* `main_body` walks `main`'s block with `llvm_lvcgen`, the walk that `llvm_lvcs` wraps,
which tags its goals by block number but names no hypothesis; nothing is left here to need either.
It is given the specifications to use at the calls, `gcd_keep`, and at the return, the memory
frame's pop, and, after `using`, a lemma that gives the walk a fact it asks of the state: `Inv.top`,
that `main`'s memory frame holds no block. `vcs_eq 0` checks that nothing is left, not even a goal
about the sum.

```lean
/-- `main`'s body: three calls by `gcd`'s contract, then `33` returned. -/
theorem main_body (s₀ : St) :
    LTriple stL (runBM (fnBody {} gcdMod (Module.call {} gcdMod) 1 gcdMod.f1) (0, #[]))
      (fun _ s _ rs => Inv s₀ s ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutM s₀) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨ht, he⟩ => ⟨rfl, ht, he⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutM] specs [gcd_keep s₀, ltripleL_popFrame_keptU s₀ (Inv s₀)
      (fun _ h => ⟨h.inc, h.top⟩)] using Inv.top
    vcs_eq 0
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h
```

```lean -show
theorem main_kept (s₀ : St) :
    LTriple stL (Module.call {} gcdMod ⟨.fn 1, [], [], {}⟩ : M Ret)
      (fun _ s _ rs => (s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active) ∧ MProp.emp rs)
      (fun v _ s _ rs => (v = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s) ∧ MProp.emp rs)
      (fun _ _ _ _ => False) DivPost.total :=
  ltripleL_call_of_body (cfg := {}) (f := 1) rfl rfl
    (A := fun s => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active)
    (fun _ hs => ⟨NorecOK.of_not_mem hs.2.1, .nil _ _, trivial⟩)
    fun s₁ ⟨hs₁, _, h0⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (main_body s₁).pre fun _ _ _ _ ⟨hs, he⟩ =>
        ⟨hs ▸ ⟨enterSt_topFrameEmpty .., InCall.enter .., by simpa [enterSt] using h0⟩, he⟩
```

*From the contract to safety.* `main_kept`, not shown, enters `main` as `gcd_kept` enters `gcd`, and
`main_spec` is its whole-state statement. `main_safe` is the claim that the package's interpreter
tests run by run: the call of `main` is safe, {name LLVM2Lean.IR.SafeCall}`SafeCall`, at every
_oracle_, whatever the semantics' choices answer ({ref "semantics-oracles"}[Oracles];
{ref "progress-the-safety-claims"}[The safety claims]). Here it is proved, from any state with
nothing active and a well-formed memory.

`SafeCall` also asks that the run keeps the promises of the module's alias metadata, its table
`gcdMod.aa`; this table makes none, so `.of_strip` reduces the claim to safety at the default
configuration. `safeCallAt_of_wp_total` reduces that to a total weakest precondition at each oracle
`o`. `main_spec` gives it at the start state (`le_wp`, with the thread `w`), and `Memory.wp_mono`
weakens the postcondition to `True`, since safety asks nothing of the result.

```lean
/-- **`main` returns 33**, from any state where neither `main` nor `gcd` is active. -/
theorem main_spec (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 1 ∉ s.active ∧ 0 ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} gcdMod ⟨.fn 1, [], [], {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 33#32)) ∧ St.Kept s₀ s; ET⦄ := by
  llvm_from_native (main_kept s₀)

/-- **`main` is safe** from a state with nothing active and a well-formed memory. -/
theorem main_safe (s₀ : St) (hs : s₀.active = []) (hw : s₀.mem.Wf) :
    SafeCall gcdMod gcdMod.aa ⟨.fn 1, [], [], {}⟩ s₀ := by
  refine .of_strip (by rfl) ?_
  apply safeCallAt_of_wp_total
  intro o
  have := (main_spec (w := w) s₀).le_wp o s₀ [] ⟨rfl, by simp [hs], by simp [hs], hw⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

end
```

*A caller that passes memory.* When the callee takes a pointer, the caller has more to give. It
passes the cells the callee owns through the call, keeps its other memory beside it, and shows that
its own activations let the callee's accesses pass, `StG.CallerPasses`
({ref "program-logic-function-contracts"}[Function contracts]). B2's `twice` does so for `sum`: its
block is walked with `sum`'s native contract at the call, the array it owns passed through the call
({ref "ownership-calls-in-a-body"}[Calls in a body]).

*Recursion.* A recursive function uses its own contract in the same way, by a Lean induction on a
measure of its arguments whose hypothesis is the contract `ltripleL_call_keep` takes at the
recursive call: `fact_rec` on its argument, under a stack budget
({ref "progress-stack-budgets"}[Stack budgets]), and `ackermann` on its two arguments in
lexicographic order ({ref "ownership-recursion-and-loop-invariants"}[Recursion and loop
invariants]).

```lean -show
/--
info: 'Examples.Gcd.gcd_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gcd_keep

/--
info: 'Examples.Gcd.main_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_body

/--
info: 'Examples.Gcd.main_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_spec

/--
info: 'Examples.Gcd.main_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_safe

end Gcd
```

# An array in memory
%%%
tag := "examples-an-array-in-memory"
%%%

A function that reads memory through a pointer argument is proved over the cells it owns: its
precondition hands it the array, with a permission to read, and each load reads a byte its assertion
holds. The semantics checks every access against the live activations, whose attributes restrict
what they may access ({ref "attributes-pointer-parameters-that-own-memory"}[Pointer parameters that
own memory]), so each load must pass that check
({ref "ownership-the-effect-check-over-owned-memory"}[The effect check over owned memory]).

`str_len` is B2's shortest proof, a C `strlen`:

```
unsigned long str_len(const char *s) {
  unsigned long n = 0;
  while (s[n] != 0) n++;
  return n;
}
```

It is compiled with `clang -O1 -fno-builtin`. Without `-fno-builtin`, `-O1` recognises the loop
and replaces it with a call of the C library's `strlen`, which the semantics gives as a built-in,
and there would be no loop left to verify ({ref "library-built-in-c-library-functions"}[Built-in C
library functions]). Clang 23.1.3 gives (`bench/b2/ll/str_len.O1.ll`):

```
define dso_local i64 @str_len(ptr nofree noundef readonly captures(none) %s) local_unnamed_addr #0 {
entry:
  br label %while.cond

while.cond:
  %n.0 = phi i64 [ 0, %entry ], [ %inc, %while.cond ]
  %arrayidx = getelementptr inbounds nuw i8, ptr %s, i64 %n.0
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !9
  %cmp.not = icmp eq i8 %0, 0
  %inc = add i64 %n.0, 1
  br i1 %cmp.not, label %while.end, label %while.cond, !llvm.loop !10

while.end:
  ret i64 %n.0
}
```

Clang infers that `%s` is only read and not captured, and that the function reads memory only
through its pointer arguments, `memory(argmem: read)`. Code not shown reads the module as `lenMod`.

```lean -show
namespace StrLen

open MProp

ll_def lenMod "; ModuleID = 'str_len.c'
source_filename = \"str_len.c\"
target datalayout = \
  \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree norecurse nosync nounwind memory(argmem: read) uwtable
define dso_local i64 @str_len(ptr nofree noundef readonly captures(none) %s) local_unnamed_addr #0 {
entry:
  br label %while.cond

while.cond:                                       ; preds = %while.cond, %entry
  %n.0 = phi i64 [ 0, %entry ], [ %inc, %while.cond ]
  %arrayidx = getelementptr inbounds nuw i8, ptr %s, i64 %n.0
  %0 = load i8, ptr %arrayidx, align 1, !tbaa !9
  %cmp.not = icmp eq i8 %0, 0
  %inc = add i64 %n.0, 1
  br i1 %cmp.not, label %while.end, label %while.cond, !llvm.loop !10

while.end:                                        ; preds = %while.cond
  ret i64 %n.0
}

attributes #0 = { nofree norecurse nosync nounwind memory(argmem: read) uwtable \
  \"min-legal-vector-width\"=\"0\" \"no-builtins\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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
!9 = !{!7, !7, i64 0}
!10 = distinct !{!10, !11, !12}
!11 = !{!\"llvm.loop.mustprogress\"}
!12 = !{!\"llvm.loop.unroll.disable\"}
"

section
variable [Who]

/-- The string's bytes with the terminator. -/
abbrev Str (xs : List (BitVec 8)) : List (BitVec 8) := xs ++ [0#8]

/-- The activations the entry prunes the argument's roots over: the new one above the caller's. -/
abbrev acts (s₀ : St) : List Act := (lenMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- `%s` inside the call entered from `s₀`: the caller's `p`, its roots pruned, under the root of
parameter 0 of the new activation. -/
abbrev ar (s₀ : St) (p : Ptr) : Ptr :=
  { p.pruneRoots (acts s₀) with tags := .arg s₀.nextAct 0 .none :: (p.pruneRoots (acts s₀)).tags }

/-- The postcondition: the length, the string, the caller's stack, blocks and contents. -/
abbrev Post (s₀ : St) (p : Ptr) (xs : List (BitVec 8)) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
    IntArr s.mem 8 1 1 p (Str xs) ∧ St.KeptR s₀ s

end
```

*The contract.* `p` points to a string: the bytes `xs` followed by a zero, as loads read them,
`IntArr s.mem 8 1 1 p (Str xs)`, that is elements of 8 bits, one byte apart, each loadable at
alignment 1. From a caller state where `str_len` is not active (it is `norecurse`, as `gcd` is),
whose memory is well formed, whose string bytes hold no fragment of a pointer based on a parameter
({name LLVM2Lean.IR.Own.NoArgFrag}`NoArgFrag`, which every specification over an integer array
carries: {ref "ownership-back-to-whole-state-statements"}[Back to whole-state statements]), and
whose activations let a read through `p` pass, the call returns the length; the string is unchanged,
and the caller gets its state back, `St.KeptR`.

Besides `St.KeptR`, one part is new: {name LLVM2Lean.IR.StG.CallerPasses}`StG.CallerPasses p false`,
the caller's side: a caller running under its own attributes, a `noalias` parameter or a `memory`
restriction, may forbid the access, and this says that it lets a read through `p` pass (`true` would
ask for writes too). Both are defined in {ref "program-logic-function-contracts"}[Function
contracts]. The contract is stated for the module `lenMod`, which holds only `str_len`: the
package's entry lemmas for it are proved on that module's literal, where `gcd`'s take any module
with a hypothesis that its function `g` is `gcd`.

```lean
/-- `str_len`'s contract, in the module `lenMod`, called from `s₀` on the string `p`. -/
abbrev Contract [Who] (p : Ptr) (xs : List (BitVec 8)) (tys : List Ty) (s₀ : St) : Prop :=
  ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧ IntArr s.mem 8 1 1 p (Str xs) ∧
    s.mem.Wf ∧ Own.NoArgFrag (Own.storedBytes s.mem p (Str xs).length)⦄
    Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
  ⦃Post s₀ p xs; ET⦄
```

*The pointer inside the call.* Inside the call, `%s` is not quite the caller's pointer. The entry
gives it a _root_, a tag naming what it is based on, here parameter 0 of the new activation, in
front of the roots the caller's pointer carried
({ref "pointers-roots-what-a-pointer-is-based-on"}[Roots: what a pointer is based on]).
`ar s₀ p`, not shown, is that pointer.

*What every basic block keeps.* `InvR` has three parts: the state is inside the call with the
caller's stack, blocks and bytes unchanged (`InCallKept`); reads through `%s` pass the activations
(`ArgPassR`); and the bytes `bs` stored at `%s` read as the string (`ReadsI8`). Bytes and string
differ when a stored byte is a fragment of a pointer, which a load of `i8` reads as an address byte.

*The owned bytes.* At every label `cutR` owns the bytes, `ownArrG m₀ (ar s₀ p) π .read bs`: the
stored bytes at a permission `π`, any share that allows reading, with their read guards
({ref "ownership-owned-arrays"}[Owned arrays]). A guard is the global half of the access check, a
fact about the memory block, that it is visible, the range within its bounds and aligned, which
ownership does not give. The guards are stated at a snapshot
`m₀` of the memory, and `GuardsKept` says that later states keep them.

*The value environment and the measure.* At the entry, `ρ` holds the rooted pointer; at the
loop `%while.cond`, label 1, the pointer and the phi `%n.0`, an index `i ≤ |xs|`; at `%while.end`,
label 2, all that `%while.cond` sees at its end: the pointer, the index, now `|xs|`, then `g`, `x`,
`c` and `d` for `%arrayidx`, `%0`, `%cmp.not` and `%inc`. The measure counts the bytes left to
read.

```lean
section
variable [Who]

/-- What every block keeps inside the call from `s₀`. -/
structure InvR (s₀ : St) (p : Ptr) (bs : List Byte) (xs : List (BitVec 8)) (s : St) : Prop where
  inK : InCallKept 0 s₀ s
  pass : ArgPassR 0 false (ar s₀ p) s
  bytes : ReadsI8 (globOf s.mem) (ar s₀ p) bs (Str xs)

/-- The cut map inside the call. -/
def cutR (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 8)) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvR s₀ p bs xs s ∧
      ownArrG m₀ (ar s₀ p) π .read bs r
  | (1, ρ), _, s, _, r => (∃ i : BitVec 64, ρ = #[.ptr (.val (ar s₀ p)), .int 64 (.val i)] ∧
      i.toNat ≤ xs.length) ∧ InvR s₀ p bs xs s ∧ ownArrG m₀ (ar s₀ p) π .read bs r
  | (2, ρ), _, s, _, r => (∃ g x c d, ρ = #[.ptr (.val (ar s₀ p)),
      .int 64 (.val (BitVec.ofNat 64 xs.length)), g, x, c, d]) ∧ InvR s₀ p bs xs s ∧
      ownArrG m₀ (ar s₀ p) π .read bs r
  | _, _, _, _, _ => False

/-- The measure: at the loop, the bytes left to read. -/
def μ (L : Nat) : Label × Env → Nat
  | (0, _) => L + 3
  | (1, ρ) => L + 2 - Val.natD (ρ.getD 1 .unit)
  | _ => 0

end
```

```lean -show
section
variable {w : Who}

theorem rootVals_eq (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} lenMod.f0 {} [.ptr (.val p)] s₀ = [.ptr (.val (ar s₀ p))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep, acts]

/-- The byte at `i` is the terminator exactly at `|xs|`. -/
theorem str_zero (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) (i : Nat)
    (hi : i < (Str xs).length) : (Str xs)[i] = 0#8 ↔ i = xs.length := by
  constructor
  · intro h
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · rw [List.getElem_append_left hlt] at h; exact absurd h (hnz _ (List.getElem_mem hlt))
    · simp at hi; omega
  · rintro rfl; simp

/-- The loaded byte is the terminator exactly at `|xs|`. -/
theorem zero_at (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8) {i : BitVec 64}
    (hi : i.toNat ≤ xs.length) (h : ((Str xs).getD (i.toNat * 1) 0#8 == 0#8) = true) :
    i = BitVec.ofNat 64 xs.length := by
  have hi' : i.toNat < (Str xs).length := by
    simp only [Examples.StrLen.Str, List.length_append, List.length_singleton]; omega
  rw [Nat.mul_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    beq_iff_eq, str_zero xs hnz _ hi'] at h
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem InvR.kept {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s) : GuardsKept s₀.mem s.mem :=
  .of_blocks (by simp only [globOf, h.inK.blocks])

/-- Room to byte `i ≤ |xs|` of the string (`getelementptr`), from its guards. -/
theorem InvR.room' {s₀ : St} {m₀ : Mem} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)}
    {s : St} {acc : Mem.Access} {i : BitVec 64} (h : InvR s₀ p bs xs s)
    (hK₀ : GuardsKept m₀ s₀.mem) (hA : IntsOK m₀ 8 (ar s₀ p) 1 bs.length acc)
    (hi : i.toNat ≤ xs.length) : Room s.mem (ar s₀ p) (i.toNat * (Ty.int 8).allocSize) :=
  (hK₀.trans h.kept).room (hA.room (by
    rw [LLVM2Lean.IR.Logic.allocSize_i8, h.bytes.1, show (Ty.int 8).storeSize = 1 from rfl]
    simp only [StrLen.Str, List.length_append, List.length_singleton]; omega))

theorem InvR.reads {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s)
    (k : Nat) : PolRead s ((ar s₀ p).add k) (Ty.int 8).storeSize :=
  polRead_of_passesPtr _ (h.pass.passesPtr rfl rfl)

theorem InvR.top {s₀ : St} {p : Ptr} {bs : List Byte} {xs : List (BitVec 8)} {s : St}
    (h : InvR s₀ p bs xs s) :
    TopFrameEmpty s.mem := h.inK.frame
```

*The body.* The proof has `gcd_body`'s form: `LTriple.runBM_total` with `cutR` and `μ`, and one
case per label. The loop, label 1, is where memory enters. Its load takes two specifications in
turn: the effect check's, `ltripleL_checkInstEffect_load_policed`, and
{name LLVM2Lean.IR.Own.ltripleL_loadInt8G_ownArr}`ltripleL_loadInt8G_ownArr`, which reads the byte
at index `i` from the owned bytes. After `using` come lemmas, not shown, that give
the walk the facts it asks of the state: `InvR.reads`, that the activations let the read pass;
`InvR.room'`, that the memory block extends to the index, for the `getelementptr`; `InvR.top`, that
the memory frame holds no block.

The walk, `llvm_lvcgen` as in the package's proof, leaves its goals in the order it meets the
branch's edges: the measure's decrease on the exit to `%while.end`, the value environment there, and
the decrease on the back edge. The value-environment goal is where the loaded byte is zero:
`zero_at`, not shown, concludes that the index is `|xs|`, since no byte of `xs` is zero, and
`env_eq`, a tactic not shown, computes the jump's value environment and matches it. The decreases
close by `omega`; the back edge's needs `i + 1` not to wrap at 64 bits, which the bound on `|xs|`
gives.

```lean
/-- `str_len`'s body inside the call from `s₀`, over the string's stored bytes `bs` owned at
`π`: it returns `|xs|`, gives the bytes back and the caller its state. -/
theorem str_len_body_rooted (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (π : Perm) (bs : List Byte) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} lenMod call 0 lenMod.f0) (0, #[.ptr (.val (ar s₀ p))]))
      (fun _ s _ r => InvR s₀ p bs xs s ∧ ownArrG m₀ (ar s₀ p) π .read bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArrG m₀ (ar s₀ p) π .read bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutR s₀ m₀ p π bs xs) (μ xs.length) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutR] using InvR.top
    vcs_eq 1
    simp [μ, Env.jump]
  | 1 =>
    llvm_lvcgen [cutR, Val.ptr.injEq, PPtr.val.injEq, exists_eq_left']
      specs [ltripleL_checkInstEffect_load_policed (Φ := InvR s₀ p bs xs),
        ltripleL_loadInt8G_ownArr (π := π) (InvR s₀ p bs xs) (fun _ h => hK₀.trans h.kept)
          (fun _ h => h.bytes)]
      using InvR.room', InvR.reads, InvR.top
    vcs_eq 3
    · simp [μ]; omega
    · have hw := zero_at xs hnz (by assumption) (by assumption)
      subst hw
      env_eq
    · simp [μ, Env.jump]; omega
  | 2 =>
    llvm_lvcgen [cutR] specs [ltripleL_popFrame_kept s₀ (InvR s₀ p bs xs) (fun _ h => h.inK)]
      using InvR.top
  | _ + 3 => exact LTriple.of_false fun _ _ _ _ h => h
```

*The entry.* `str_len_call_bytes`, not shown, is the call's native contract over the stored bytes,
by `ltripleL_call_fn` with `ltripleL_enterFn`, the entry rule that starts the body from an invariant
of the proof's choosing, here `InvR` ({ref "ownership-calls-in-a-body"}[Calls in a body]). A pointer
argument outside the null block gets a root when something will consult it: a parameter attribute
such as `readonly`, `nofree` or `captures(none)`, or a function `memory(...)` that tells argument
memory apart, as `memory(argmem: read)` does. An integer never does, which is why `gcd`'s entry
rooted nothing. The proof checks with `root_simp`, from `p`'s block not being the null block, that
`%s` needs one, and the body starts with `%s` equal to `ar s₀ p`. `enter_invR`, not shown, shows
that the entered state meets `InvR`: the new activation lets pass the reads the caller lets pass,
since `memory(argmem: read)` allows reads through its argument.

```lean -show
/-- The entry, run from the caller state `s₀`: `%s` rooted (`ar s₀ p`), inside the call. -/
theorem enter_invR (p : Ptr) (bs : List Byte) (xs : List (BitVec 8)) (s₀ : St)
    (hc : s₀.CallerPasses p false)
    (hR : ReadsI8 (globOf s₀.mem) p bs (Str xs)) (hb : p.blk ≠ 0)
    (hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true) :
    InvR s₀ p bs xs (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct :
      (enterR {} 0 lenMod.f0 {} [.ptr (.val p)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    ArgPassR.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl (by root_simp [hb]),
    hR.congr (by simp only [globOf, hm])⟩

/-- `str_len` over the string's stored bytes, owned at `π`: the call, entered with a root. -/
theorem str_len_call_bytes (p : Ptr) (π : Perm) (bs : List Byte) (xs : List (BitVec 8))
    (hnz : ∀ x ∈ xs, x ≠ 0#8) (hL : xs.length < 2 ^ 62) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} lenMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p false ∧ GuardsKept m₀ s.mem ∧
        ReadsI8 (globOf s.mem) p bs (Str xs)) ∧ ownArrG m₀ p π .read bs r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (BitVec.ofNat 64 xs.length))) ∧
        St.KeptR s₀ s) ∧ ownArrG m₀ p π .read bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn lenMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (ar s₀ p))] ∧ (InvR s₀ p bs xs s ∧ GuardsKept m₀ s₀.mem) ∧
        ownArrG m₀ p π .read bs r)
    ((ltripleL_enterFn {} lenMod 0 [.ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (ar s₀ p))] ∧ InvR s₀ p bs xs s ∧
        GuardsKept m₀ s₀.mem)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownArrG m₀ p π .read bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : p.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} lenMod.f0 {} [.ptr (.val p)] = true := by root_simp [hb]
    refine (Spec.enterFnR lenMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [rootVals_eq p hb s]
    · exact ⟨enter_invR p bs xs s hc hR hb hroot, hK⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hK₀ => ?_
    exact ((str_len_body_rooted s₀ m₀ hK₀ p π bs xs hnz hL _).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ => ⟨hI, hr.1.retag_one rfl rfl, hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hr.1.retag_one rfl rfl, hr.2⟩
```

*The contract.* `llvm_from_native` lifts the native contract to the whole-state statement. `IntArr`,
the string as loads see it, gives the stored bytes, their guards and the full permission,
`Perm.full`, which the caller holds of its own memory
({ref "ownership-back-to-whole-state-statements"}[Back to whole-state statements]); the `using`
clause hands the tactic one fact, that the string with its terminator is not empty. The theorem adds
two hypotheses on the string: no byte of `xs` is zero, and its length is less than `2 ^ 62`.

```lean
/-- **`str_len`'s contract, for every string without a zero byte.** -/
theorem str_len_rel (p : Ptr) (xs : List (BitVec 8)) (hnz : ∀ x ∈ xs, x ≠ 0#8)
    (hL : xs.length < 2 ^ 62) (tys : List Ty) (s₀ : St) : Contract p xs tys s₀ := by
  unfold Contract
  llvm_from_native fun bs => str_len_call_bytes p Perm.full bs xs hnz hL tys s₀.mem s₀
    using (by simp [StrLen.Str] : 0 < (Str xs).length)

end
```

Memory added four things to `gcd`'s route: an owned resource in every assertion, two specifications
at each load, a precondition on the caller's activations, and an entry that roots the pointer.

```lean -show
/--
info: 'Examples.StrLen.str_len_body_rooted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms str_len_body_rooted

/--
info: 'Examples.StrLen.str_len_rel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms str_len_rel

end StrLen
```

# A mustprogress proof
%%%
tag := "examples-a-mustprogress-proof"
%%%

To show that a program has undefined behaviour, one run suffices, so the proof is an evaluation: the
tactic `llvm_eval` runs the semantics from a concrete state and checks in the kernel what the run
reaches ({ref "kits-llvmkit"}[LLVMKit]). The undefined behaviour here is a violation of
`mustprogress`. A function that carries it may not loop forever without an observable effect, and
LLVM may delete a loop that would (LangRef `c46feed`, "Function Attributes", `mustprogress`, and
"'llvm.loop.mustprogress' Metadata"). The semantics counts such a run as UB, a property of the run
rather than an outcome, so a program whose run does so is unsafe; the refinement relation still
rejects the deletion ({ref "refinement-what-a-refinement-preserves"}[What a refinement preserves];
{ref "attributes-mustprogress-and-willreturn"}[`mustprogress` and `willreturn`];
{ref "readings-mustprogress"}[`mustprogress`]).

`spin_cpp_nt` is a validation card's C++ program (`bench/cases/f5/src/spin_cpp_nt.cpp`):

```
extern "C" int putchar(int);
__attribute__((noinline)) unsigned spin(unsigned k) {
  putchar('0' + (int)k);
  while (k != 0) {
    k ^= 2u;
  }
  return k;
}
int main(int argc, char **) { return (int)spin((unsigned)argc); }
```

With `argc = 1`, `k` alternates between 1 and 3: when `putchar` returns, `spin` prints `1`, then
loops forever without an event. Clang marks C++ functions `mustprogress`, after C++'s
forward-progress rule (ISO/IEC 14882:2020, `[intro.progress]`). The card's `-O0` text, from
clang 23.1.6 with `-O0 -disable-O0-optnone` and then `mem2reg`, keeps the loop and marks it too:

```
while.cond:
  %k.addr.0 = phi i32 [ %k, %entry ], [ %xor, %while.body ]
  %cmp = icmp ne i32 %k.addr.0, 0
  br i1 %cmp, label %while.body, label %while.end

while.body:
  %xor = xor i32 %k.addr.0, 2
  br label %while.cond, !llvm.loop !5

!5 = distinct !{!5, !6}
!6 = !{!"llvm.loop.mustprogress"}
```

At `-O1` the loop is gone: `spin` prints and returns 0, the value `k` has on the loop's only exit,
and the card expects that run to print `1` and return 0.

```
define dso_local noundef i32 @_Z4spinj(i32 noundef %k) local_unnamed_addr #0 {
entry:
  %add = add nsw i32 %k, 48
  %call = tail call i32 @putchar(i32 noundef %add)
  ret i32 0
}
```

```lean -show
namespace Spin

ll_def nt "; ModuleID = 'll/spin_cpp_nt.O0raw.ll'
source_filename = \"src/spin_cpp_nt.cpp\"
target datalayout = \
  \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z4spinj(i32 noundef %k) #0 {
entry:
  %add = add nsw i32 48, %k
  %call = call i32 @putchar(i32 noundef %add)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %k.addr.0 = phi i32 [ %k, %entry ], [ %xor, %while.body ]
  %cmp = icmp ne i32 %k.addr.0, 0
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %xor = xor i32 %k.addr.0, 2
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  ret i32 %k.addr.0
}

declare i32 @putchar(i32 noundef) #1

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main(i32 noundef %argc, ptr noundef %0) #2 {
entry:
  %call = call noundef i32 @_Z4spinj(i32 noundef %argc)
  ret i32 %call
}

attributes #0 = { mustprogress noinline nounwind uwtable \"frame-pointer\"=\"all\" \
  \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress noinline norecurse nounwind uwtable \"frame-pointer\"=\"all\" \
  \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \
  \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \
  \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.6 (https://github.com/llvm/llvm-project \
  5b10d2d74929eae78912771222c9855af97496f4)\"}
!5 = distinct !{!5, !6}
!6 = !{!\"llvm.loop.mustprogress\"}
"
```

The hidden block reads the `-O0` text as `nt`. Its function 0 is `spin`, under its mangled name,
and carries `mustprogress`:

```lean
#guard nt.funcs[0]!.name == "_Z4spinj"
#guard nt.funcs[0]!.attrs.mustprogress
```

*The start.* The run starts from a concrete call in a concrete state: `main(1, argv)` as the
reference interpreter makes it ({ref "fidelity-llubi-as-the-reference-oracle"}[The reference
oracle]), with `argv` a pointer into block 5, which `main` never reads. `s0` has six memory blocks
of size zero (`.null`), empty contents, nothing active, and its root flag, `tagged`, unset. The
local instance fixes the running thread to the main thread.

```lean
/-- The runs are the main thread's. -/
local instance : Who := Who.main

/-- The call of `main` (function `f`): `argc = 1`, `argv` a pointer into block 5. -/
abbrev mainCall (f : FnId) (off : BitVec 64) : CallTarget :=
  { code := .fn f, args := [.int 32 (.val 1), .ptr (.val ⟨5, off, []⟩)], argTys := [.int 32, .ptr] }

/-- The start state: six blocks of null metadata, empty contents, nothing active. -/
def s0 : St :=
  { mem := { blocks := #[.null, .null, .null, .null, .null, .null], contents := ∅, frames := [],
             used := 0, peak := 0, mark := 0 },
    ticks := {}, addrs := {}, eh := [], active := [], acts := [], atexit := {}, nextAct := 1,
    tagged := false, envHeld := [] }

/-- The call of `main(1, argv)` from `s0`. -/
abbrev x0 : MCfg := (.call (mainCall 1 0) [], s0)
```

*The violation.* `spin_cpp_nt_mp_ub` says that the run from `x0` at the zero oracle violates
`mustprogress`, {name LLVM2Lean.IR.MPViol}`MPViol`, under either reading `rd`. LangRef excuses a
`mustprogress` function's silence while it waits on a callee not marked `mustprogress` that never
returns; the two readings differ on whether only the direct callee excuses it or any deeper one
({ref "progress-activations-that-owe-progress"}[Activations that owe progress]). `spin`'s loop calls
nothing, so neither reading excuses it. A blocked `putchar` call would: `putchar` is not
`willreturn`, so an environment answer may block it for ever
({ref "refinement-time-travel"}[Time travel]). At the zero oracle it returns.

`llvm_eval (fuel := 64)` runs the semantics' driver for 64 steps, by which point the run is in
`spin`'s loop, then the progress detector from where it stopped. The detector finds the loop head
again after silent steps that never leave `spin`'s activation, which owes progress
({ref "progress-the-detector"}[The detector];
{ref "trace-layer-finding-a-silent-cycle" (remote := "fvm")}[FVM's manual, "Finding a silent
cycle"]). The kernel checks both computations, and a theorem of the package turns the detector's
finding into the violation. With too little fuel the detector
finds nothing and the tactic fails. The second theorem is a second evaluation: `main` is not safe
from `s0`, whatever the alias table.

```lean
/-- **The run of `main(1, argv)` violates `mustprogress`**, under both readings of the
exceptions, at the zero oracle, from `s0`. -/
theorem spin_cpp_nt_mp_ub (rd : Excuse) : MPViol {} nt Orc.zero rd x0 := by
  llvm_eval (fuel := 64)

/-- So `main` is not safe from `s0`, at every alias table. -/
theorem spin_cpp_nt_not_safe {T : AATable} : ¬ SafeCall nt T (mainCall 1 0) s0 := by
  llvm_eval (fuel := 64)
```

The opposite claim, that `gcd` has none, is about every run, which an evaluation cannot cover.

*A loop that may diverge.* The C version of the program, `spin_c`, spins on `while (1)`. C has no
forward-progress rule for functions, and lets an implementation assume that a loop terminates only
when its controlling expression is not a constant (ISO/IEC 9899:2018, 6.8.5p6), so clang marks
neither `spin` nor its loop, and the run that never ends is defined. The package proves that it
diverges and that it violates no `mustprogress`, of a function or of a loop, under both readings
(`spin_c_no_mp_viol`). That proof computes the run by evaluation, six silent steps to `putchar`, its
step, then two silent steps to a block that steps to itself, and turns it into the divergence and
the absence of a function's violation with lemmas of the case studies' progress kit; no loop owes
progress, since no latch carries the marking. `llvm_eval` could not do it: it proves only that a run
reaches something.

```lean -show
/--
info: 'Examples.Spin.spin_cpp_nt_mp_ub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spin_cpp_nt_mp_ub

/--
info: 'Examples.Spin.spin_cpp_nt_not_safe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spin_cpp_nt_not_safe

end Spin
```

# A concurrent program
%%%
tag := "examples-a-concurrent-program"
%%%

A GPU kernel runs as many threads at once, and a barrier makes the threads of a thread group wait
for each other. A barrier that some threads reach at a different call, or a different number of
times, is undefined ({ref "threads-barriers"}[Barriers]). Enumerating schedules covers only those
tried, and a walk of one thread cannot see the others.

The proof here walks no thread at all. Each arrival at a barrier carries a _key_, the dynamic
instance of the barrier call it waits at: for each frame on the thread's stack, its place in the
code and the iteration count of each loop around it
({ref "gpu-kit-the-arrival-key" (remote := "fvm")}[FVM's manual, "The arrival key"]). Three facts
decided on the kernel's code give every arrival the same key: the kernel calls only intrinsics, so
the stack has one frame; it has one barrier call, so one place; and no loop contains that call, so
no count varies. A theorem about launches turns one key into the absence of barrier divergence,
under every schedule.

*The kernel.* `swap` is written in LLVM IR for the `nvptx64` target: each of two threads `t`
stores `t + 1` in the shared array `@s` at `t`, waits at the barrier, then copies its neighbour's
value to `out[t]`. `nv`, hidden, adds the target's data layout and triple.

```lean -show
namespace Swap

open FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races FVM.GpuKit
  LLVM2Lean.Frontend

/-- The header of a module for the GPU target. -/
def nvHeader : String :=
  "target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"\n\
   target triple = \"nvptx64-nvidia-cuda\"\n"

/-- A module for the GPU target: the header, then `body`. -/
def nv (body : String) : String := nvHeader ++ body
```

```lean
def swapSrc : String := nv "
@s = internal addrspace(3) global [2 x i32] undef, align 4

define ptx_kernel void @swap(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %t1 = add i32 %t, 1
  %ti = zext i32 %t to i64
  %sp = getelementptr inbounds [4 x i8], ptr addrspace(3) @s, i64 %ti
  store i32 %t1, ptr addrspace(3) %sp, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %n = and i32 %t1, 1
  %ni = zext i32 %n to i64
  %np = getelementptr inbounds [4 x i8], ptr addrspace(3) @s, i64 %ni
  %v = load i32, ptr addrspace(3) %np, align 4
  %op = getelementptr inbounds [4 x i8], ptr %out, i64 %ti
  store i32 %v, ptr %op, align 4
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #0
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x()

attributes #0 = { convergent nocallback nounwind }
"
```

`ll_def` reads only x86-64 Linux modules, so the kernel enters Lean as a module term, `swapMod`,
written in the hidden block below. Deciding facts on the front end's output would run the parser in
Lean's kernel, which `ll_def` avoids by running it when the file is elaborated. A guard checks that
the term is the module the front end's GPU mode elaborates from `swapSrc`
({ref "threads-gpu-kernels-in-the-front-end"}[GPU kernels in the front end]), so the theorems are
about the text above.

```lean -show
/-- Elaborate in the GPU mode. -/
def elabGpu (s : String) : Except String IR.Module := do
  elaborateWith { gpu := true } (← parseModule s)

/-- `call i32 @llvm.nvvm.read.ptx.sreg.tid.x()`. -/
def tidCall : Call :=
  { callee := .intrinsic (.gpu (.sreg .tid .x)), fty := { params := [], ret := .int 32 },
    args := [] }

/-- The barrier call of `swap`, `convergent` as the declaration's attributes make it. -/
def swapBar : Call :=
  { callee := .intrinsic (.gpu .barrierSync), fty := { params := [.int 32], ret := .void },
    args := [{ ty := .int 32, val := .const (.int 32 0) }], attrs := { convergent := true } }

/-- `swap`'s entry block. -/
def swapInsts : List Inst :=
  [.call tidCall,
   .bin .add {} 32 (.loc 1) (.const (.int 32 1)),
   .cast .zext {} (.int 32) (.int 64) (.loc 1),
   .gep { inbounds := true } (.arr 4 (.int 8)) (.const (.global 0 3)) [(64, .loc 3)] 3,
   .store (.int 32) (.loc 2) (.loc 4) 4 false none { via := 3 },
   .call swapBar,
   .bin .and {} 32 (.loc 2) (.const (.int 32 1)),
   .cast .zext {} (.int 32) (.int 64) (.loc 7),
   .gep { inbounds := true } (.arr 4 (.int 8)) (.const (.global 0 3)) [(64, .loc 8)] 3,
   .load (.int 32) (.loc 9) 4 false {} none { via := 3 },
   .gep { inbounds := true } (.arr 4 (.int 8)) (.loc 0) [(64, .loc 3)] 0,
   .store (.int 32) (.loc 10) (.loc 11) 4 false none { via := 0 }]

/-- `@s = internal addrspace(3) global [2 x i32] undef, align 4`. -/
def swapS : Global :=
  { name := "s", ty := .arr 2 (.int 32), isConst := false, init := some (.undef (.arr 2 (.int 32))),
    align := some 4, unnamedAddr := false, odr := false, space := 3, kind := .plain }

/-- `swap`'s one block. -/
def swapBlk : IR.Block :=
  { idom := none, inherit := 0, params := [.ptr 0], insts := swapInsts, term := .ret none }

/-- `define ptx_kernel void @swap(ptr %out)`. -/
def swapFn : Func :=
  { name := "swap", ty := { params := [.ptr 0], ret := .void }, paramAttrs := [{}], cc := some 71,
    blocks := #[swapBlk] }

/-- The `swap` kernel as a module term. -/
def swapMod : IR.Module :=
  { globals := #[swapS], funcs := #[swapFn], target := .nvptx, kernels := [{ fn := 0 }],
    localGlobals := [0] }

/-- `swapMod` is the module the front end's GPU mode elaborates from `swapSrc`. -/
def swapModIsSrc : Bool :=
  match elabGpu swapSrc with
  | .ok m => (repr m).pretty 100000 == (repr swapMod).pretty 100000
  | .error _ => false

#guard swapModIsSrc
```

*The criterion.* The three facts are computations on the module term, decided by `decide`.
`swapMod_key` combines the last two by `barKey_of_site`: whatever the iteration counts, every
arrival carries the key `flatKey [[0, 0, 0, 5]]`, one frame's place: a tag for a defined
function's frame, then function 0, block 0, instruction 5, and no loop.

```lean
/-- `swap` calls only intrinsics. -/
theorem swapMod_leafCalls : swapMod.leafCalls = true := by decide

/-- `swap` has one barrier call, instruction `5` of block `0` of function `0`. -/
theorem swapMod_sites : ∀ x ∈ swapMod.barrierSites, x = (0, 0, 5) := by decide

/-- No loop contains `swap`'s block. -/
theorem swapMod_noLoop : ((swapMod.funcs[0]?.map (·.loopsAround 0)).getD []) = [] := by decide

/-- Every barrier call of `swap` has one key, its site's, whatever the iteration counts. -/
theorem swapMod_key (f : FnFrame) (g : BarBook) (c : Call)
    (h : barrierAt? swapMod (.exec (.fn f) []) = some (f, [], c)) :
    barKey swapMod g f [] = flatKey [[0, 0, 0, 5]] :=
  barKey_of_site swapMod_sites swapMod_noLoop f g c h
```

*The launch.* {name LLVM2Lean.IR.launch_no_diverge_leaf}`launch_no_diverge_leaf` takes a kernel
that calls only intrinsics and whose barrier calls all have one key, and concludes that no state
`k₁` that a launch of it reaches has a thread fail with barrier divergence
({ref "threads-a-launch"}[A launch]). It rests on FVM's theorem that uniform arrivals exclude
divergence ({ref "gpu-kit-what-it-guarantees" (remote := "fvm")}[FVM's manual, "What it
guarantees"]). The theorem holds for every semantics configuration `cfg`; for every pool oracle
`po`, which fixes the launch's parameters, the schedule and each thread's choices; and for any
arguments, start state and shared heap.

```lean
/-- **No launch of `swap` diverges at its barrier**: no state that a launch reaches, for any launch
parameters, under any schedule, over any shared heap, has a thread fail with barrier divergence. -/
theorem swap_no_diverge {H : Type} [LShared H] [HeapMem H] (cfg : SemCfg) (po : POrc)
    (args : MG (Regioned H) (List Val)) (s : StG (Regioned H))
    {l l' : List (Ev Event (LShared.Ev (Regioned H)))} {k₁ k₂ : Cfg _ _ _ _ _} {i b : Tid}
    (hr : Reach (launchProg cfg swapMod 0) po (launchInit args s) l k₁) :
    ¬ MoveFault (launchProg cfg swapMod 0) po k₁ i l' (.bar b .diverge) k₂ :=
  launch_no_diverge_leaf cfg 0 po args s swapMod_leafCalls swapMod_key hr
```

*What it leaves out.* The theorem excludes divergence; it says nothing of what `out` holds. The
package's test runs the launch under a set of schedules and checks `out = [2, 1]` each time, which
is a test, not a proof. The criterion leaves out a kernel with two barrier calls, with its barrier
call in a loop, or with a call of a defined function.

*CPU threads.* The case studies of POSIX threads prove less of the module. A message-passing program
under release and acquire atomics has its forbidden outcome excluded on execution graphs, with the
link from the module's runs to its graphs not proved. A proof of race freedom of a module's runs
rests on two stated hypotheses: that its sequentially consistent executions are race free, and that
a race-free program behaves sequentially consistently. The proof only composes them, so the whole
claim rests on them ({ref "limits-unproved-obligations"}[Unproved obligations];
{ref "memory-model-safety-of-a-threaded-run"}[Safety of a threaded run]). The chain from a proof
of the sequential program to the safety claim takes two more links across threads, that no run
violates a parameter's clause across threads and that no localized run has a read GlobalOpt's
localization might answer differently. Both are proved for Peterson's lock, a spinlock,
`create_join` and a write-only race
({ref "threads-proving-the-cross-thread-links-of-a-module"}[Proving the cross-thread links of a
module]).

```lean -show
/--
info: 'Examples.Swap.swapMod_leafCalls' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms swapMod_leafCalls

/--
info: 'Examples.Swap.swapMod_sites' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms swapMod_sites

/--
info: 'Examples.Swap.swapMod_noLoop' does not depend on any axioms
-/
#guard_msgs in
#print axioms swapMod_noLoop

/--
info: 'Examples.Swap.swapMod_key' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms swapMod_key

/--
info: 'Examples.Swap.swap_no_diverge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms swap_no_diverge

end Swap
end Examples
```

# The bench proofs and the case studies
%%%
tag := "examples-the-bench-proofs-and-the-case-studies"
%%%

Most of the package's other proofs about the benchmark programs and the validation cards fall into
the structures of this chapter; some targets are blocked. Each card records its program's expected
verdicts and, when it has a proof target, the theorem meant to prove or refute them
({ref "fidelity-the-validation-cards"}[The validation cards]). For most native contracts a test
shows that its precondition holds at a concrete state, so that the contract is not vacuous
({ref "memory-layer-a-triple-that-applies" (remote := "fvm")}[FVM's manual, "A triple that
applies"]). The status says what a proof gives:

- _proved_: the property, for every run the theorem covers;
- _refuted_: a run with undefined behaviour or a wrong result;
- _proved under stated hypotheses_: a theorem whose premises carry part of the claim;
- _blocked_: a target this table names, its proof waiting on a construct the semantics does not
  model, a missing rule or an unproved link.

:::table +header
*
  * structure
  * programs
  * status
*
  * a loop, calls
  * `gcd` and its `main` (this chapter)
  * proved
*
  * integer functions with a bug
  * nine cases from eight open-source bug fixes (`bench/b1/`)
  * fixed versions proved, buggy versions refuted; some proofs use `bv_decide`
*
  * arrays and lists at `-O1`
  * B2's `sum`, `add_all`, `find`, `str_len`, `copy`, `bin_search` (also at `-O2`), `arr_max`,
    `arr_max_double`, `list_len`
  * proved
*
  * callers, a whole program
  * B2's `twice` over `sum`, `add_then_sum`, `copy_then_sums`, and `main`, whose run returns 10
  * proved
*
  * recursion
  * `fact_rec` within a stack budget, `ackermann`'s termination
  * proved
*
  * undefined behaviour by evaluation
  * `midpoint_naive`, `sdiv_min`, `abs_int`, `spin_cpp_nt`, `fastmath_nnan`
  * refuted
*
  * no undefined behaviour
  * `midpoint`, `checked_mul`; for `spin_c`, divergence and no `mustprogress` violation
  * proved
*
  * floating point
  * `float_to_int`, `nan_compare`, `newton_sqrt`
  * proved
*
  * arrays in place
  * `matmul_2d`'s accessor `at`, `reverse_inplace`
  * proved
*
  * a ring buffer
  * `ring_buffer`'s `ring_push` and `ring_pop`
  * proved only from a caller's state without an `errno` object, which no call from its program's
    `main` has: the program declares `malloc` and `printf`, so the start link adds the object
*
  * CPU threads
  * the F7, F8 and F9 cards
  * proved under stated hypotheses or on execution graphs, F8's allowed load-buffering outcome
    included; some refuted; some of F7's blocked. The safety theorems of Peterson's lock, the
    spinlock, `create_join` and the write-only race say nothing of their programs: each joins the id
    that a `pthread_create` whose result it does not test leaves, which a failing call leaves
    unspecified, and a join of an id that is no thread's is UB
*
  * a GPU kernel
  * `swap` (this chapter)
  * no barrier divergence, proved; its output tested, not proved
*
  * blocked targets
  * `memmove_overlap`'s safety with its alias metadata (`SafeCall`; `shift_safe`, the claim without
    it, is proved), `spin_atomic_wait`, `varargs_sum`, `restrict_alias`,
    `bitfield_init`, `fastmath_nofpclass`, the message-passing program `mp`
    (`bench/cases/pilot/`), and the F7 programs that use thread functions the semantics does not
    model
  * blocked
:::


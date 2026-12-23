import SvComp.Canonical
import LLVM2Lean.IR.Spec.Run

namespace SvComp.Tests.Adapter
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

svcomp_def loopModule "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  br label %loop
loop:
  br label %loop
}"

svcomp_def immediateError "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @reach_error()
define i32 @main() {
  call void @reach_error()
  ret i32 0
}"

svcomp_def definedError "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define void @reach_error() {
  br label %again
again:
  br label %again
}
define i32 @main() {
  call void @reach_error()
  ret i32 0
}"

svcomp_def indirectError "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define void @reach_error() { unreachable }
define i32 @main() {
  %p = select i1 true, ptr @reach_error, ptr @reach_error
  call void %p()
  ret i32 0
}"

svcomp_def helper "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @__VERIFIER_nondet_int() { ret i32 9 }
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %bad = icmp ne i32 %x, 9
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  unreachable
ok:
  ret i32 0
}
declare void @reach_error()"

svcomp_def nondet "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_int()
declare void @reach_error()
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %bad = icmp eq i32 %x, -1
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  unreachable
ok:
  ret i32 0
}"

svcomp_def nullLoad "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %x = load i32, ptr null
  ret i32 %x
}"

svcomp_def invalidFree "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @free(ptr)
define i32 @main() {
  %p = alloca i32
  call void @free(ptr %p)
  ret i32 0
}"

svcomp_def nullFree "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @free(ptr)
define i32 @main() { call void @free(ptr null)
  ret i32 0
}"

svcomp_def heap "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare ptr @malloc(i64)
define i32 @main() { %p = call ptr @malloc(i64 4)
  ret i32 0
}"

svcomp_def arithmeticUB "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define i32 @main() {
  %x = add nsw i32 2147483647, 1
  %b = icmp eq i32 %x, 0
  br i1 %b, label %a, label %a
a:
  ret i32 0
}"

#guard match admitModule {} loopModule with | .ok 0 => true | _ => false
#guard check {} loopModule Orc.zero 20 == .unknown "fuel exhausted"
#guard check {} immediateError Orc.zero 20 == .violation "unreach-call" entryFailure
#guard check {} definedError Orc.zero 20 == .violation "unreach-call" entryFailure
#guard check {} indirectError Orc.zero 20 == .violation "unreach-call" entryFailure
#guard check {} helper Orc.zero 40 == .runCompleted
#guard check {} nondet Orc.zero 40 == .runCompleted
#guard check {} nondet { Orc.zero with env := fun _ => 2^32 - 1 } 40 ==
  .violation "unreach-call" entryFailure
#guard check memConfig nullLoad Orc.zero 20 == .violation "valid-deref" "null pointer dereference"
#guard check memConfig invalidFree Orc.zero 20 ==
  .violation "valid-free" "free of memory not allocated by this allocator family"
#guard check memConfig nullFree Orc.zero 20 == .runCompleted
#guard match admitModule memConfig heap with | .error _ => true | _ => false
#guard match check memConfig arithmeticUB Orc.zero 20 with | .unknown _ => true | _ => false

/-! ### Run tests for every UB text in `memorySubproperty`

Each text in `memorySubproperty` is exercised through `LLVM2Lean` directly so a rewording in a
later `llvm2lean` release fails the build rather than silently turning into `unknown`. The eleven
cases reachable in the admitted stack-only fragment run end to end through `check memConfig`; the
five cases that cannot be reached through an admitted stack-only call (`free` of a poison pointer,
which `Libc.prelude` intercepts as `"poison argument to a library function"`, a freed heap block,
or a nonexistent block id) exercise `Mem.free`/`Mem.load` fed into `endResult memConfig`. -/

svcomp_def freePoison "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare void @free(ptr)
define i32 @main() {
  call void @free(ptr poison)
  ret i32 0
}"

svcomp_def freeNonStart "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare void @free(ptr)
define i32 @main() {
  %p = alloca [2 x i8]
  %q = getelementptr i8, ptr %p, i64 1
  call void @free(ptr %q)
  ret i32 0
}"

svcomp_def oobLoad "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %p = alloca i32
  %q = getelementptr i8, ptr %p, i64 4
  %x = load i32, ptr %q
  ret i32 %x
}"

svcomp_def deadStackStore "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define ptr @dangling() {
  %a = alloca i32
  ret ptr %a
}
define i32 @main() {
  %p = call ptr @dangling()
  store i32 1, ptr %p
  ret i32 0
}"

svcomp_def storeReadOnly "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@c = constant i32 0
define i32 @main() {
  store i32 1, ptr @c
  ret i32 0
}"

svcomp_def misalignedLoad "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %a = alloca [8 x i8], align 8
  %p = getelementptr i8, ptr %a, i64 1
  %x = load i32, ptr %p, align 4
  ret i32 %x
}"

svcomp_def poisonLoad "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %x = load i32, ptr poison
  ret i32 %x
}"

svcomp_def libcDeadRead "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @memcpy(ptr, ptr, i64)
define ptr @dangling() {
  %a = alloca i32
  store i32 7, ptr %a
  ret ptr %a
}
define i32 @main() {
  %dst = alloca i32
  %src = call ptr @dangling()
  %r = call ptr @memcpy(ptr %dst, ptr %src, i64 4)
  ret i32 0
}"

svcomp_def cstrDeadRead "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i64 @strlen(ptr)
define ptr @dangling() {
  %a = alloca [2 x i8]
  store i8 0, ptr %a
  ret ptr %a
}
define i32 @main() {
  %p = call ptr @dangling()
  %n = call i64 @strlen(ptr %p)
  ret i32 0
}"

svcomp_def libcZeroInvalid "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @memcpy(ptr, ptr, i64)
define i32 @main() {
  %dst = alloca i32
  %src = alloca i32
  %oob = getelementptr i8, ptr %src, i64 8
  %r = call ptr @memcpy(ptr %dst, ptr %oob, i64 0)
  ret i32 0
}"

#guard check memConfig freePoison Orc.zero 20 ==
  .unknown "IR UB without C memory-property bridge: poison argument to a library function"
#guard check memConfig freeNonStart Orc.zero 20 ==
  .violation "valid-free" "free of a pointer that is not the start of its block"
#guard check memConfig oobLoad Orc.zero 20 ==
  .violation "valid-deref" "out-of-bounds access"
#guard check memConfig deadStackStore Orc.zero 40 ==
  .violation "valid-deref" "store to a stack object outside its lifetime"
#guard check memConfig storeReadOnly Orc.zero 20 ==
  .violation "valid-deref" "store to read-only memory"
#guard check memConfig misalignedLoad Orc.zero 20 ==
  .violation "valid-deref" "misaligned access"
#guard check memConfig poisonLoad Orc.zero 20 ==
  .violation "valid-deref" "memory access through a poison pointer"
#guard check memConfig libcDeadRead Orc.zero 40 ==
  .violation "valid-deref" "library call: the object's lifetime has ended (C17 6.2.4p2)"
#guard check memConfig cstrDeadRead Orc.zero 40 ==
  .violation "valid-deref" "C string: the object's lifetime has ended (C17 6.2.4p2)"
#guard check memConfig libcZeroInvalid Orc.zero 40 ==
  .violation "valid-deref"
    "library call: a pointer that is not valid, with a length of 0 (C17 7.24.1p2 with 7.1.4)"

/-- Feed a memory operation's `Except Outcome` error through `endResult memConfig`. -/
private def memEndResult {α : Type} (r : Except Outcome α) : Result :=
  match r with
  | .error e => endResult memConfig (.error e, St.init)
  | .ok _ => .runCompleted

/-- A memory with one freed `malloc` block at block id `1`. -/
private def freedHeapMem : Option (Ptr × Mem) :=
  match Mem.empty.malloc .malloc 4 16 true 0 with
  | .ok (p, m) =>
    match m.free .malloc (.val p) with
    | .ok m' => some (p, m')
    | .error _ => none
  | .error _ => none

#guard memEndResult (Mem.empty.free .malloc .poison) ==
  .violation "valid-free" "free of a poison pointer"
#guard memEndResult (Mem.empty.free .malloc (.val { blk := 99, off := 0 })) ==
  .violation "valid-free" "free of a block that does not exist"
#guard memEndResult (Mem.empty.load (.int 32) (.val { blk := 99, off := 0 }) 4) ==
  .violation "valid-deref" "access to a block that does not exist"
#guard match freedHeapMem with
  | some (p, m) => memEndResult (m.free .malloc (.val p)) == .violation "valid-free" "double free"
  | none => false
#guard match freedHeapMem with
  | some (p, m) =>
    memEndResult (m.load (.int 32) (.val p) 4) == .violation "valid-deref" "use after free"
  | none => false
#guard nondetDecl { name := "__VERIFIER_nondet_int", ty := { params := [], ret := .int 64 } } == false
#guard nondetDecl { name := "__VERIFIER_nondet_pointer", ty := { params := [], ret := .ptr } } == false
/-- A `__VERIFIER_nondet_char` declaration with return attributes `r`. -/
def nondetChar (r : ParamAttrs) : Decl :=
  { name := "__VERIFIER_nondet_char", ty := { params := [], ret := .int 8 }, retAttrs := r }

/-- Clang's output for a declaration without a prototype, `int __VERIFIER_nondet_int();`. -/
def nondetIntVarargs (params : List Ty) : Decl :=
  { name := "__VERIFIER_nondet_int", ty := { params, ret := .int 32, varargs := true } }

#guard nondetDecl (nondetIntVarargs [])
-- The x86-64 extension attributes on `char`/`short` results.
#guard nondetDecl (nondetChar { abi := { signext := true } })
#guard nondetDecl (nondetChar { noundef := true, abi := { zeroext := true } })
-- Still rejected: a declared parameter, both extensions at once, an ABI attribute other than
-- the extensions, a `range` that would narrow the result.
#guard !nondetDecl (nondetIntVarargs [.int 32])
#guard !nondetDecl (nondetChar { abi := { signext := true, zeroext := true } })
#guard !nondetDecl (nondetChar { abi := { inreg := true } })
#guard !nondetDecl (nondetChar { range := some (0, 10), abi := { signext := true } })
#guard memorySubproperty "return value violates noundef: null pointer dereference" == none
#guard memorySubproperty "br on poison" == none

/-- The external declaration's result is defined bits, and consumes exactly one environment
choice while preserving the memory. -/
example (o : Orc) (s : St) :
    ((sem {} { decls := #[{
      name := "__VERIFIER_nondet_int"
      ty := { params := [], ret := .int 32 } }] }).fstep
      (.env { decl := 0, args := [] })).run o s =
      .ret [] (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (o.env s.ticks.env))))))),
        HasTicks.bump s .env) := by
  rfl

/-- Initialization is total at every oracle; the witness does not rely on concrete addresses. -/
private theorem loopSetup (o : Orc) :
    ∃ es c s, (setup loopModule 0).run o St.init = .ret es (.ok c, s) ∧
      c.code = .fn 0 := by
  have hinit : TST (fun _ => True) (IR.initModule loopModule) (fun _ _ => True) :=
    TST.initModule_of_globals rfl rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      (fun _ _ _ => trivial)
  have ht : TST (fun _ => True) (setup loopModule 0) (fun c _ => c.code = .fn 0) :=
    hinit.bind fun _ => TST.pure _ (fun _ _ => rfl)
  rcases ht with ⟨ht⟩
  have hw := ht o St.init [] trivial
  rw [SemM.wp_eq] at hw
  cases hr : (setup loopModule 0).run o St.init with
  | div stream => rw [hr] at hw; simp at hw
  | ret es p =>
    rw [hr] at hw
    rcases p with ⟨r, s⟩
    cases r with
    | error e => simp at hw
    | ok c => exact ⟨es, c, s, rfl, hw⟩

/-- A genuine complete initialization/prefix certificate: a target at whole-program entry is
reached even though its body never returns. -/
example : ReachableError loopModule "main" := by
  obtain ⟨es, c, s, hs, hc⟩ := loopSetup Orc.zero
  refine ⟨0, Orc.zero, c, s, es, [], (.call c rootStack, s), ?_, hs, .refl _, ?_⟩
  · cbv
  · simp [atTarget, targetCall, codeName, hc, loopModule]

/-- Counterexample soundness also covers a call-entry configuration before its first step. -/
example (s : St) :
    ∃ t y, TStep.Star (SemM.machineStep (sem { target := "reach_error" } immediateError) Orc.zero)
      (.call { code := .decl 0, args := [] } rootStack, s) t y ∧
      atTarget immediateError "reach_error" y = true :=
  checkFrom_reachable immediateError "reach_error" Orc.zero 0 _ (by rfl)

svcomp_def nondetMask "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_int()
define i32 @main() {
  %x = call i32 @__VERIFIER_nondet_int()
  %y = and i32 %x, 255
  %ok = icmp ult i32 %y, 256
  br i1 %ok, label %good, label %bad
bad:
  ret i32 1
good:
  ret i32 0
}"

example : nondetWidthOf nondetMask 0 = some 32 := rfl
example : nondetWidthOf nondetMask 1 = none := rfl
-- `Spec.beginCall_nondet` takes only the verifier's nondet declarations: not `reach_error`, not a
-- nondet name at the wrong type.
#guard nondetCallOK nondetMask 0 { params := [], ret := .int 32 } {}
#guard !nondetCallOK immediateError 0 { params := [], ret := .void } {}
#guard !nondetCallOK nondetMask 0 { params := [], ret := .int 64 } {}

namespace NondetMask
open Lean.Order Std.WP FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

/-! ### A nondet call, proved over owned memory

`main` of `nondetMask` in body mode (`llvm_bwalk`): the call of `__VERIFIER_nondet_int` goes
through `Spec.beginCall_nondet` (its static checks `nondetCallOK`, `Code.returnsTwice` by `rfl`)
and `Spec.call_nondet_wp` (the result `BitVec.ofNat 32 k` for an environment answer `k`, taken by
`body_chooseEnv`), the result's checks and the resumption by the walk's table; the exits pop the
frame (`body_popFrame_keptU`). The body (`LTriple.runBM_body`), the call
(`ltripleL_main_of_body`) and the canonical target (`bigStepSafe_of_ltripleL`) follow. -/

/-- The measure: the entry above the two exits. -/
def μ : Label × Env → Nat
  | (0, _) => 1
  | _ => 0

section
variable [Who]

/-- The cut map: the body's state with no atom, inside the call from `s₀`, at the entry (no
argument) and at either exit. -/
def cut (s₀ : St) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[] ∧ Body stL R [] (InBody s₀) s
  | (1, _), _, s, _ | (2, _), _, s, _ => Body stL R [] (InBody s₀) s
  | _, _, _, _ => False

/-- A block of `main` in body mode, at the frame `R`: it returns, the caller's state back, or jumps
into the cut map with the measure down; no error. -/
abbrev BB (s₀ : St) (R : LProp) (l : Label) (ρ : Env) : Prop :=
  ⦃fun _ s _ => Body stL R [] (InBody s₀) s⦄
    fnBody semCfg nondetMask (call {} nondetMask) 0 nondetMask.f0 (l, ρ)
  ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (True ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
    (fun j' => ⌜μ j' < μ (l, ρ)⌝ ⊓ cut s₀ R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.partial))⦄

end

section
variable {w : Who} (s₀ : St) (R : LProp)

/-- The entry: the nondet call (`Spec.call_nondet_wp` and its answer, `body_chooseEnv`), the mask,
the test, the branch. -/
theorem blk0 : BB s₀ R 0 #[] := by
  llvm_bwalk [Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv (InBody s₀) (fun _ h => h.bump _) DivPost.partial) R []]
    using nondet_late (m := nondetMask) (d := 0) rfl
  all_goals first | rfl | (simp [μ]; done) | (rename_i hb _; exact hb)

/-- An exit: `ret`, the frame popped (`body_popFrame_keptU`). -/
theorem blkRet (l : Label) (ρ : Env) (hl : l = 1 ∨ l = 2) : BB s₀ R l ρ := by
  rcases hl with rfl | rfl <;>
  · llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InBody s₀) (fun _ h => h)
      DivPost.partial) R []]
    rename_i hb; exact hb.toPost trivial

end

/-- **`main`'s body inside the call from `s₀`**, in body mode (`LTriple.runBM_body`): it returns
and gives the caller its state back; no error. -/
theorem nondetMask_body {w : Who} (s₀ : St) :
    LTriple stL (runBM (fnBody semCfg nondetMask (call {} nondetMask) 0 nondetMask.f0) (0, #[]))
      (fun _ s _ r => InBody s₀ s ∧ sepList [] r)
      (fun _ _ s _ r => (True ∧ St.Kept s₀ s) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.partial := by
  refine LTriple.runBM_body (cut s₀) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (blk0 s₀ R).le_wp o s hi hb
  | 1, hb => exact (blkRet s₀ R 1 ρ (.inl rfl)).le_wp o s hi hb
  | 2, hb => exact (blkRet s₀ R 2 ρ (.inr rfl)).le_wp o s hi hb

/-- **`nondetMask` never reaches `reach_error`**: the mask keeps the nondet answer below 256, and
the program has no call of the target at all; read off the native contract of `main`
(`bigStepSafe_of_ltripleL`). -/
theorem nondetMask_safe : CanonicalProperty {} nondetMask :=
  canonicalProperty_of_bigStep (cfg := {}) (main := 0)
    (bigStepSafe_of_ltripleL (I := fun s => s.active = [])
      (admit_of_toOption (by decide +kernel))
      ((TST.initModule_of_globals rfl rfl (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)).pre
        fun s hs => by subst hs; rfl)
      (ltripleL_main_of_body (cfg := {}) rfl nondetMask.get_f0 rfl rfl rfl
        (fun _ hs => by simp [hs])
        fun s₀ _ => (nondetMask_body s₀).conseq
          (fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ inBody_enter .., hr⟩)
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)))

end NondetMask

-- Clang's `-O0` output for `char c = __VERIFIER_nondet_char();` and
-- `int x = __VERIFIER_nondet_int();` without prototypes: a `signext` result, and a variadic
-- declaration called through its variadic type.
svcomp_def nondetClang "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare signext i8 @__VERIFIER_nondet_char()
declare i32 @__VERIFIER_nondet_int(...)
declare void @reach_error()
define i32 @main() {
  %c = call signext i8 @__VERIFIER_nondet_char()
  %x = call i32 (...) @__VERIFIER_nondet_int()
  %bad = icmp eq i32 %x, 7
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  ret i32 1
ok:
  ret i32 0
}"

#guard match admitModule { target := "reach_error" } nondetClang with | .ok 0 => true | _ => false
#guard check { target := "reach_error" } nondetClang Orc.zero 20 == .runCompleted
#guard check { target := "reach_error" } nondetClang
  { Orc.zero with env := fun i => if i = 1 then 7 else 0 } 20 ==
    .violation "unreach-call" entryFailure
example : nondetWidthOf nondetClang 0 = some 8 := rfl
example : nondetWidthOf nondetClang 1 = some 32 := rfl

end SvComp.Tests.Adapter

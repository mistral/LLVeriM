import SvComp.Canonical
import SvComp.Externals
import LLVM2Lean.IR.Spec.Run

/-!
# Tests of the admitted externals with arguments and the further nondet aliases

Each external is admitted from Clang's form of its declaration and runs through the checker
(`SvComp.check`): `llvm.stacksave`/`llvm.stackrestore`, the `__VERIFIER_nondet_*` integer aliases
of the SV-COMP conventions (`u8`, `u32`, `size_t`, `loff_t`, `uint128`), `memcmp` and
`__VERIFIER_nondet_memory`. Declarations of another shape, and the non-integer nondet functions,
stay out. The body walk (`llvm_bwalk`) then takes a call of `__VERIFIER_nondet_memory` and of
`memcmp` over owned memory, through their local triples (`ltripleL_call_nondetMemory`,
`ltripleL_call_memcmp`, `SvComp/Externals.lean`).
-/

namespace SvComp.Tests.Externals
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

svcomp_def stackSave "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare i32 @__VERIFIER_nondet_int()
define i32 @main() {
  %n = call i32 @__VERIFIER_nondet_int()
  %c = and i32 %n, 7
  %w = zext i32 %c to i64
  %s = call ptr @llvm.stacksave.p0()
  %a = alloca i32, i64 %w
  store i32 1, ptr %a
  call void @llvm.stackrestore.p0(ptr %s)
  ret i32 0
}"

-- A VLA's `stacksave`/`stackrestore`: admitted for both properties, and the run frees the VLA
-- without a heap block (`n & 7 = 0` makes the store out of bounds: a memory violation).
#guard match admitModule {} stackSave with | .ok _ => true | _ => false
#guard check {} stackSave { Orc.zero with env := fun _ => 3 } 40 == .runCompleted
#guard check memConfig stackSave { Orc.zero with env := fun _ => 3 } 40 == .runCompleted
#guard check memConfig stackSave Orc.zero 40 == .violation "valid-deref" "out-of-bounds access"

svcomp_def aliases "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @__VERIFIER_nondet_u32(...)
declare i64 @__VERIFIER_nondet_size_t()
declare i64 @__VERIFIER_nondet_loff_t()
declare zeroext i8 @__VERIFIER_nondet_u8()
declare i128 @__VERIFIER_nondet_uint128(...)
declare void @reach_error()
define i32 @main() {
  %a = call i32 (...) @__VERIFIER_nondet_u32()
  %b = call i64 @__VERIFIER_nondet_size_t()
  %c = call i64 @__VERIFIER_nondet_loff_t()
  %d = call zeroext i8 @__VERIFIER_nondet_u8()
  %e = call i128 (...) @__VERIFIER_nondet_uint128()
  %bad = icmp eq i128 %e, 5
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  ret i32 1
ok:
  ret i32 0
}"

-- The widths are LP64's; the fifth answer is the `uint128`.
example : nondetWidthOf aliases 0 = some 32 := rfl
example : nondetWidthOf aliases 1 = some 64 := rfl
example : nondetWidthOf aliases 2 = some 64 := rfl
example : nondetWidthOf aliases 3 = some 8 := rfl
example : nondetWidthOf aliases 4 = some 128 := rfl
#guard check {} aliases Orc.zero 40 == .runCompleted
#guard check {} aliases { Orc.zero with env := fun i => if i = 4 then 5 else 0 } 40 ==
  .violation "unreach-call" entryFailure
-- The non-integer nondet functions are not admitted.
#guard !nondetDecl { name := "__VERIFIER_nondet_float", ty := { params := [], ret := .fp .float } }
#guard !nondetDecl { name := "__VERIFIER_nondet_pointer", ty := { params := [], ret := .ptr } }
#guard !nondetDecl { name := "__VERIFIER_nondet_u32", ty := { params := [], ret := .int 64 } }

svcomp_def compare "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef)
declare i8 @__VERIFIER_nondet_char()
declare void @reach_error()
define i32 @main() {
  %a = alloca [2 x i8]
  %b = alloca [2 x i8]
  %x = call i8 @__VERIFIER_nondet_char()
  store i8 %x, ptr %a
  store i8 7, ptr %b
  %a1 = getelementptr i8, ptr %a, i64 1
  %b1 = getelementptr i8, ptr %b, i64 1
  store i8 0, ptr %a1
  store i8 0, ptr %b1
  %r = call i32 @memcmp(ptr %a, ptr %b, i64 2)
  %eq = icmp eq i32 %r, 0
  %ne = icmp ne i8 %x, 7
  %bad = and i1 %eq, %ne
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  ret i32 1
ok:
  ret i32 0
}"

-- `memcmp` returns `0` exactly for equal bytes: no oracle reaches the error.
#guard match admitModule {} compare with | .ok _ => true | _ => false
#guard (List.range 12).all fun k =>
  check {} compare { Orc.zero with env := fun i => if i = 0 then k else 2 * k + 1 } 60 ==
    .runCompleted

svcomp_def compareUninit "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef)
define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  store i32 1, ptr %a
  %r = call i32 @memcmp(ptr %a, ptr %b, i64 4)
  ret i32 0
}"

-- An uninitialised byte is UB, not a C memory violation; past the object is a violation.
#guard match check memConfig compareUninit Orc.zero 40 with | .unknown _ => true | _ => false

svcomp_def compareOob "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef)
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  %r = call i32 @memcmp(ptr %a, ptr %a, i64 5)
  ret i32 0
}"

#guard check memConfig compareOob Orc.zero 40 == .violation "valid-deref" "out-of-bounds access"

-- `memcmp` checks both objects whole before comparing, so a short object is UB even when the
-- first byte already differs.
svcomp_def compareShortDiff "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef)
define i32 @main() {
  %a = alloca i32
  %b = alloca i8
  store i32 1, ptr %a
  store i8 2, ptr %b
  %r = call i32 @memcmp(ptr %a, ptr %b, i64 4)
  ret i32 0
}"

#guard check memConfig compareShortDiff Orc.zero 40 ==
  .violation "valid-deref" "out-of-bounds access"

svcomp_def fill "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__VERIFIER_nondet_memory(ptr noundef, i64 noundef)
declare void @reach_error()
define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  call void @__VERIFIER_nondet_memory(ptr noundef %a, i64 noundef 4)
  %x = load i32, ptr %a
  %bad = icmp eq i32 %x, 772
  br i1 %bad, label %err, label %ok
err:
  call void @reach_error()
  ret i32 1
ok:
  ret i32 0
}"

-- The four bytes are the environment's answers, little endian: `4, 3, 0, 0` is `772`.
#guard match admitModule {} fill with | .ok _ => true | _ => false
#guard check {} fill Orc.zero 40 == .runCompleted
#guard check {} fill { Orc.zero with env := fun i => [4, 3, 0, 0].getD i 0 } 40 ==
  .violation "unreach-call" entryFailure

svcomp_def fillPtr "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__VERIFIER_nondet_memory(ptr noundef, i64 noundef)
define i32 @main() {
  %x = alloca i32
  %a = alloca ptr
  store ptr %x, ptr %a
  call void @__VERIFIER_nondet_memory(ptr noundef %a, i64 noundef 8)
  %p = load ptr, ptr %a
  %v = load i32, ptr %p
  ret i32 0
}"

-- A pointer read from the bytes `__VERIFIER_nondet_memory` wrote has no provenance, even where a
-- pointer was. At address 0 (all answers `0`) its dereference is a null dereference; at a nonzero
-- aligned address the object it is based on is not tracked, so the checker gives no verdict.
#guard check memConfig fillPtr Orc.zero 40 == .violation "valid-deref" "null pointer dereference"
#guard check memConfig fillPtr { Orc.zero with env := fun i => if i = 1 then 16 else 0 } 40 ==
  .unknown ("memory access through a pointer without provenance (inttoptr): " ++
    "the object it is based on is not tracked")

svcomp_def fillOob "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__VERIFIER_nondet_memory(ptr noundef, i64 noundef)
@g = constant i32 0
define i32 @main() {
  %a = alloca i32
  call void @__VERIFIER_nondet_memory(ptr noundef %a, i64 noundef 5)
  ret i32 0
}"

#guard check memConfig fillOob Orc.zero 40 == .violation "valid-deref" "out-of-bounds access"

svcomp_def fillConst "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__VERIFIER_nondet_memory(ptr noundef, i64 noundef)
@g = constant i32 0
define i32 @main() {
  call void @__VERIFIER_nondet_memory(ptr noundef @g, i64 noundef 4)
  ret i32 0
}"

#guard check memConfig fillConst Orc.zero 40 == .violation "valid-deref" "store to read-only memory"

/-- A `__VERIFIER_nondet_memory` declaration of type `void(ptr, i<w>)` with function attributes
`a` and parameter attributes `ps`. -/
def fillDecl (w : Nat) (a : FnAttrs := {}) (ps : List ParamAttrs := []) : Decl :=
  { name := nondetMemoryName, ty := { params := [.ptr, .int w], ret := .void }, attrs := a,
    paramAttrs := ps }

/-- `memory(none)`. -/
def memNone : MemEffects :=
  { argmem := .none, inaccessiblemem := .none, errnomem := .none, other := .none }

-- Clang's declaration is admitted; a `memory(...)` claim or another size type is not.
#guard nondetMemoryDecl (fillDecl 64 (ps := [{ noundef := true }, { noundef := true }]))
#guard !nondetMemoryDecl (fillDecl 64 { mem := memNone })
#guard !nondetMemoryDecl (fillDecl 32)
#guard !nondetMemoryDecl (fillDecl 64 (ps := [{ nonnull := true }]))

/-! ## The calls in body mode -/

svcomp_def fillBody "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare void @__VERIFIER_nondet_memory(ptr noundef, i64 noundef)
define void @f(ptr noundef %p) {
  call void @__VERIFIER_nondet_memory(ptr noundef %p, i64 noundef 4)
  ret void
}
define i32 @main() {
  ret i32 0
}"

svcomp_def compareBody "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
declare i32 @memcmp(ptr noundef, ptr noundef, i64 noundef)
define i32 @f(ptr noundef %p, ptr noundef %q) {
  %r = call i32 @memcmp(ptr noundef %p, ptr noundef %q, i64 noundef 4)
  ret i32 %r
}
define i32 @main() {
  ret i32 0
}"

example : nondetMemoryOf fillBody 0 = true := rfl
example : memcmpOf compareBody 0 = true := rfl

namespace Walks
open Lean.Order Std.WP FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

/-! ### `__VERIFIER_nondet_memory(p, 4)`

`f` of `fillBody` in body mode: the call goes through `ltripleL_call_nondetMemory`
(`LTriple.bodySpecCallAtLit`, `body_call_keepE`), the four cells at `p`, owned whatever they hold,
coming back holding four bytes the environment chose; the caller's facts cross the call by
`KeptGT`; the `ret` pops the frame (`body_popFrame_keptG`). -/

/-- The facts of `f`'s body inside its call from `s₀`: the caller's records kept, the fast path,
the four bytes at `p` writable. -/
def FΦ (s₀ : St) (p : Ptr) (s : St) : Prop :=
  InCallG 0 s₀ s ∧ s.accessFree = true ∧ AccessOK (globOf s.mem) p 4 1 .write

theorem FΦ.keptGT {s₀ : St} {p : Ptr} {s s' : St} (h : FΦ s₀ p s) (hk : KeptGT s s') :
    FΦ s₀ p s' :=
  ⟨h.1.keptG hk.1, hk.accessFree h.2.1, hk.accessOK h.2.2⟩

section
variable [Who]

/-- The cut map: the entry only, the four cells owned whatever they hold. -/
abbrev cutF (s₀ : St) (p : Ptr) (f : BlockId × Nat → Option Byte) (R : LProp) :
    Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p)]) ∧ Body stL R [ownOut p 4 f] (FΦ s₀ p) s

end

section
variable {w : Who}

/-- **`f`'s block in body mode**, at the frame `R`. -/
theorem fillBlk (s₀ : St) (p : Ptr) (f : BlockId × Nat → Option Byte) (R : LProp) :
    ⦃fun _ s _ => Body stL R [ownOut p 4 f] (FΦ s₀ p) s⦄
      fnBody semCfg fillBody (call {} fillBody) 0 fillBody.f0 (0, #[.ptr (.val p)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret .unit ∧ KeptG s₀ s) ∧ ownNondet p 4 r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p)])⌝ ⊓ cutF s₀ p f R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := FΦ s₀ p) (fun _ h => h.2)
      (fun _ _ h hk => h.keptGT hk)
      (fun s₀' => ltripleL_call_nondetMemory (cfg := {}) (m := fillBody) (d := 0) rfl p 4
        (by decide) (by decide) rfl f s₀'))
      R [ownOut p 4 f] [ownNondet p 4] [] [] rfl rfl _ (fun _ _ _ _ => False)
      (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (FΦ s₀ p) (fun _ h => h.1) DivPost.total) R
      [ownNondet p 4]]
    using (fun vs => decl_late (m := fillBody) (d := 0) vs rfl), siteAttrs_empty
  all_goals rename_i hb
  case vc1 => exact ptrArgsOK_of_meta (AccessOK.meta_isSome hb.facts.2.2)
  case vc2 => exact hb.toPost1 rfl

/-- **`f`'s body inside its call from `s₀`**: the four cells at `p` come back holding four bytes
the environment chose; the caller keeps its stack and its blocks' records (`KeptG`); no UB, no
divergence. -/
theorem fill_body (s₀ : St) (p : Ptr) (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody semCfg fillBody (call {} fillBody) 0 fillBody.f0)
        (0, #[.ptr (.val p)]))
      (fun _ s _ r => FΦ s₀ p s ∧ ownOut p 4 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ ownNondet p 4 r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutF s₀ p f) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (fillBlk s₀ p f R).le_wp o s hi hb

/-- **The call of `f`**, total: from a caller state `s₀` whose active functions are the module's,
on the fast path, with the four bytes at `p` writable and owned whatever they hold, the call
returns, the four cells hold four bytes the environment chose (`ownNondet`), and the caller keeps
its stack and its blocks' records (`KeptG`); no UB, no divergence. Any other owned memory passes
the call. -/
theorem fill_call (p : Ptr) (f : BlockId × Nat → Option Byte) (tys : List Ty) (s₀ : St) :
    LTriple stL (call {} fillBody ⟨.fn 0, [.ptr (.val p)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ activeOK fillBody s ∧ s.accessFree = true ∧
          AccessOK (globOf s.mem) p 4 1 .write) ∧ ownOut p 4 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ ownNondet p 4 r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_of_body (cfg := {}) rfl fillBody.get_f0 rfl rfl
    (fun s ⟨_, ha, _, hG⟩ => ⟨NorecOK.of_module rfl ha, .cons (ArgOK.forEntry_ptr rfl rfl
      (PtrArgOK.of_meta (AccessOK.meta_isSome hG) rfl rfl rfl rfl)) (.nil _ _), trivial⟩)
    fun s₁ ⟨hs₁, _, hf, hG⟩ => ?_
  subst hs₁
  have hroot : rootsNeeded semCfg fillBody.f0 {} [.ptr (.val p)] = false := by root_simp
  have hi := InCallR.enter semCfg 0 fillBody.f0 {} [.ptr (.val p)] s₁
  rw [enterR_of_unrooted s₁ hroot] at hi ⊢
  have hm : (enterSt semCfg 0 (fillBody.f0.attrs.meet {}) s₁).mem.blocks = s₁.mem.blocks := rfl
  have hΦ : FΦ s₁ p (enterSt semCfg 0 (fillBody.f0.attrs.meet {}) s₁) := by
    refine ⟨InCallKept.inCallG ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩, ?_, ?_⟩
    · simp only [StG.accessFree, Bool.and_eq_true] at hf ⊢
      refine ⟨hf.1, ⟨hf.2.1.1, ?_⟩, ?_⟩
      · simp only [enterSt, StG.setMem, StG.setActs, List.all_cons, hf.2.1.2, Bool.and_true]; rfl
      · simp only [enterSt, StG.setMem, StG.setActs, StG.setActive, List.all_cons,
          show ((({} : FnAttrs).meet {}).act s₁.mem.blocks.size).errnomem == Access.readwrite
            from rfl, Bool.true_and]
        exact hf.2.2
    · obtain ⟨h0, k, hk, rest⟩ := hG
      exact ⟨h0, k, by simp only [globOf, hm] at hk ⊢; exact hk, rest⟩
  exact (fill_body s₁ p f).pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ hΦ, hr⟩


/-! ### `memcmp(p, q, 4)`

`f` of `compareBody` in body mode over two owned arrays holding the same four data bytes: the call
goes through `ltripleL_call_memcmp` with the comparison `.eq` (`memcmp_same_call`, its answer
fixed at `0`), the arrays kept; the `ret` returns `0` and pops the frame. -/

/-- The bytes of four `i8`s, as `memcmp` reads them. -/
abbrev dataBytes (xs : List (BitVec 8)) : List Byte := xs.map Byte.ofBits

/-- The same data bytes compare equal. -/
theorem cmpBytes_self : ∀ xs : List (BitVec 8),
    cmpBytes (dataBytes xs) (dataBytes xs) = some .eq
  | [] => rfl
  | x :: xs => by
    simp only [dataBytes, List.map_cons] at cmpBytes_self ⊢
    simp [cmpBytes, memcmpByteVal?, cmpBytes_self xs]

/-- **`memcmp(p, q, 4)` of two arrays holding the same bytes**, its answer `0`
(`ltripleL_call_memcmp` at `.eq`). -/
theorem memcmp_same_call (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8)) (hx : xs.length = 4)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (call {} compareBody ⟨.decl 0, [.ptr (.val p), .ptr (.val q),
        .int 64 (.val (BitVec.ofNat 64 4))], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ (s.accessFree = true ∧ s.acts.all (·.kindsFree) = true ∧
          AccessOK (globOf s.mem) p 4 1 .read ∧ AccessOK (globOf s.mem) q 4 1 .read)) ∧
        (ownArr p π (dataBytes xs) ∗ ownArr q π' (dataBytes xs)) r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0)) ∧ KeptGT s₀ s) ∧
        (ownArr p π (dataBytes xs) ∗ ownArr q π' (dataBytes xs)) r)
      (fun _ _ _ _ => False) DivPost.total :=
  (ltripleL_call_memcmp (cfg := {}) (m := compareBody) (d := 0) (tys := tys) rfl p q π π' xs xs 4
    hx hx (by decide) .eq (cmpBytes_self xs) rfl s₀).conseq
    (fun _ _ _ _ ⟨⟨hs, h⟩, hr⟩ => ⟨⟨hs, h⟩, hr⟩)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv⟩, hk⟩, hr⟩ => ⟨⟨hv, hk⟩, hr⟩) (fun _ _ _ _ h => h)

/-- The facts of `f`'s body inside its call from `s₀`: the caller's records kept, the fast path,
no activation restricting inaccessible memory, both ranges readable. -/
def CΦ (s₀ : St) (p q : Ptr) (s : St) : Prop :=
  InCallG 0 s₀ s ∧ (s.accessFree = true ∧ s.acts.all (·.kindsFree) = true ∧
    AccessOK (globOf s.mem) p 4 1 .read ∧ AccessOK (globOf s.mem) q 4 1 .read)

theorem CΦ.keptGT {s₀ : St} {p q : Ptr} {s s' : St} (h : CΦ s₀ p q s) (hk : KeptGT s s') :
    CΦ s₀ p q s' :=
  ⟨h.1.keptG hk.1, hk.accessFree h.2.1, hk.kindsFree h.2.2.1, hk.accessOK h.2.2.2.1,
    hk.accessOK h.2.2.2.2⟩

end

section
variable [Who]

/-- The two arrays. -/
abbrev arrs (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8)) : LProp :=
  ownArr p π (dataBytes xs) ∗ ownArr q π' (dataBytes xs)

/-- The cut map: the entry only, both arrays owned. -/
abbrev cutC (s₀ : St) (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8)) (R : LProp) :
    Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p), .ptr (.val q)]) ∧
    Body stL R [arrs p q π π' xs] (CΦ s₀ p q) s

end

section
variable {w : Who}

/-- **`f`'s block in body mode**, at the frame `R`. -/
theorem compareBlk (s₀ : St) (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8))
    (hx : xs.length = 4) (R : LProp) :
    ⦃fun _ s _ => Body stL R [arrs p q π π' xs] (CΦ s₀ p q) s⦄
      fnBody semCfg compareBody (call {} compareBody) 0 compareBody.f0
        (0, #[.ptr (.val p), .ptr (.val q)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret (.int 32 (.val 0)) ∧ KeptG s₀ s) ∧ arrs p q π π' xs r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p), .ptr (.val q)])⌝ ⊓
        cutC s₀ p q π π' xs R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  llvm_bwalk [LTriple.bodySpecCallAtLit (body_call_keepE (Φ := CΦ s₀ p q) (fun _ h => h.2)
      (fun _ _ h hk => h.keptGT hk) (fun s₀' => memcmp_same_call p q π π' xs hx _ s₀'))
      R [arrs p q π π' xs] [arrs p q π π' xs] [] [] rfl rfl _ (fun _ _ _ _ => False)
      (fun _ _ _ _ h => h),
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (CΦ s₀ p q) (fun _ h => h.1) DivPost.total) R
      [arrs p q π π' xs]]
    using (fun vs => decl_late (m := compareBody) (d := 0) vs rfl), siteAttrs_empty
  all_goals rename_i hb
  case vc1 => exact ptrArgsOK_of_meta (AccessOK.meta_isSome hb.facts.2.2.2.1)
  case vc2 => exact ptrArgsOK_of_meta (AccessOK.meta_isSome hb.facts.2.2.2.2)
  case vc3 => exact hb.toPost1 rfl

/-- **`f`'s body inside its call from `s₀`**: `0`, the arrays kept, the caller's stack and blocks'
records kept (`KeptG`); no UB, no divergence. -/
theorem compare_body (s₀ : St) (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8))
    (hx : xs.length = 4) :
    LTriple stL (runBM (fnBody semCfg compareBody (call {} compareBody) 0 compareBody.f0)
        (0, #[.ptr (.val p), .ptr (.val q)]))
      (fun _ s _ r => CΦ s₀ p q s ∧ arrs p q π π' xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0)) ∧ KeptG s₀ s) ∧ arrs p q π π' xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutC s₀ p q π π' xs) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (compareBlk s₀ p q π π' xs hx R).le_wp o s hi hb

/-- **The call of `f`**, total: `memcmp(p, q, 4)` of two arrays holding the same four data bytes
returns `0`, whatever the environment answers. From a caller state `s₀` whose active functions are
the module's, on the fast path, no activation restricting inaccessible memory, both ranges
readable and owned at any permissions, the call returns `0`, keeps both arrays, and the caller
keeps its stack and its blocks' records (`KeptG`); no UB, no divergence. Any other owned memory
passes the call. -/
theorem compare_call (p q : Ptr) (π π' : Perm) (xs : List (BitVec 8)) (hx : xs.length = 4)
    (tys : List Ty) (s₀ : St) :
    LTriple stL (call {} compareBody ⟨.fn 0, [.ptr (.val p), .ptr (.val q)], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ activeOK compareBody s ∧ s.accessFree = true ∧
          s.acts.all (·.kindsFree) = true ∧ AccessOK (globOf s.mem) p 4 1 .read ∧
          AccessOK (globOf s.mem) q 4 1 .read) ∧ arrs p q π π' xs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0)) ∧ KeptG s₀ s) ∧ arrs p q π π' xs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_of_body (cfg := {}) rfl compareBody.get_f0 rfl rfl
    (fun s ⟨_, ha, _, _, hGp, hGq⟩ => ⟨NorecOK.of_module rfl ha,
      .cons (ArgOK.forEntry_ptr rfl rfl (PtrArgOK.of_meta (AccessOK.meta_isSome hGp) rfl rfl rfl
        rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
          (PtrArgOK.of_meta (AccessOK.meta_isSome hGq) rfl rfl rfl rfl)) (.nil _ _)), trivial⟩)
    fun s₁ ⟨hs₁, _, hf, hK, hGp, hGq⟩ => ?_
  subst hs₁
  have hroot : rootsNeeded semCfg compareBody.f0 {} [.ptr (.val p), .ptr (.val q)] = false := by
    root_simp
  have hi := InCallR.enter semCfg 0 compareBody.f0 {} [.ptr (.val p), .ptr (.val q)] s₁
  rw [enterR_of_unrooted s₁ hroot] at hi ⊢
  have hm : (enterSt semCfg 0 (compareBody.f0.attrs.meet {}) s₁).mem.blocks = s₁.mem.blocks :=
    rfl
  have hG : ∀ {r : Ptr}, AccessOK (globOf s₁.mem) r 4 1 .read →
      AccessOK (globOf (enterSt semCfg 0 (compareBody.f0.attrs.meet {}) s₁).mem) r 4 1 .read :=
    fun ⟨h0, k, hk, rest⟩ => ⟨h0, k, by simp only [globOf, hm] at hk ⊢; exact hk, rest⟩
  have hΦ : CΦ s₁ p q (enterSt semCfg 0 (compareBody.f0.attrs.meet {}) s₁) := by
    refine ⟨InCallKept.inCallG ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩, ?_, ?_, hG hGp,
      hG hGq⟩
    · simp only [StG.accessFree, Bool.and_eq_true] at hf ⊢
      refine ⟨hf.1, ⟨hf.2.1.1, ?_⟩, ?_⟩
      · simp only [enterSt, StG.setMem, StG.setActs, List.all_cons, hf.2.1.2, Bool.and_true]; rfl
      · simp only [enterSt, StG.setMem, StG.setActs, StG.setActive, List.all_cons,
          show ((({} : FnAttrs).meet {}).act s₁.mem.blocks.size).errnomem == Access.readwrite
            from rfl, Bool.true_and]
        exact hf.2.2
    · simp only [enterSt, StG.setMem, StG.setActs, List.all_cons, hK, Bool.and_true]; rfl
  exact (compare_body s₁ p q π π' xs hx).pre fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ hΦ, hr⟩

end

end Walks

end SvComp.Tests.Externals

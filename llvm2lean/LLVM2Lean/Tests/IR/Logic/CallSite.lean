import LLVM2Lean.Tests.IR.Logic.Support
import Std.Tactic.Do
import LLVM2Lean.IR.Own.Globals
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.Bridge

/-!
# Clang `-O1` call sites: pointer attributes, global operands, `tail` calls

Clang's default `-O1` marks a pointer argument it knows `nonnull` at the call site (an `alloca`, a
global, an `inbounds` address), a C++ reference call `nonnull align k dereferenceable(n)` on both
sides, and a call in tail position `tail`; it passes a constant array as a global
(`@__const.main.a`). Each block below is walked over owned memory (`llvm_lvcgen`, a body lemma
`*_body` owning nothing), under a call-site specification of its callee whose precondition `A` is
any fact on the caller's state, which the block's precondition carries (`A` holds where the call
is made). A real callee asks what its run needs there: not active when it is `norecurse`, its
arguments' checks, the memory it reads; `tail_sum`'s callee is proved, and `tailSumBlk_sum`
instantiates its block with that specification. Each block's whole-state statement follows with
`Mem.Wf` added (`triple_block_of_run`, `triple_of_ltripleL_pure`):

* the callee's specification is read as a local triple (`ltripleL_call_of_spec`): a callee that
  keeps the state (`St.KeptR`) keeps every owned resource; a caller fact the call does not keep
  (a global's table entry, the callee's precondition) is dropped at it (`ltripleL_call_keepTo`);
* the argument check (`checkAttrsAll` over the call site's and the callee's attributes) leaves the
  memory condition `PtrArgsOK` (`Spec.checkArg_ptrArgs`), whatever side the attributes come from:
  the call site (`mainBlk`, `refBlk`), the callee's declaration (`c1Blk`: C
  `__attribute__((nonnull))`; `c2Blk`: `p[static 2]`) or the callee's return attributes
  (`passBlk`: a `nonnull` pointer result, `Spec.checkAttrsAll_ptrArgs`, and `pass`'s own,
  `Spec.checkAttrs_ptr`), with nothing erased; after the call, an argument that is not `returned`,
  has no `byval` copy and is not `dead_on_return` ends nothing, its record `plain` or not
  (`triple_checkReturnedArgs_quiet`, `IR/Own/CallBody.lean`);
* a global operand gives the address table's entry (`ltripleL_const_global`), and a constant
  `getelementptr` an offset into it (`Spec.const_gep`, then `Spec.gep_val64` with its `Room`;
  `tailSumBlk`: `sum(g_arr + 4)`);
* a `tail` call hides and reveals a frame that owns no block (`triple_hideFrame_empty`);
* a call result under the callee's `range` return attribute (Clang infers it: `byref` returns
  `r + 1` under `nsw`) passes when the value is in the range (`ltripleL_checkAttrsAll_int_val`, the
  range condition proved before the walk).

`mainBlk` is `main` calling `sum` (Clang 23.1.3 `-O1`, the source in `bench/b2/src/main_sum.c`
without `noinline`); `refBlk` is a C++ reference call (`useref2` calling `byref`, Clang 23.1.3 `-O1`
C++). Both are Clang's output with the metadata and string attributes dropped. Every walk closes
its own goals; the side facts a walk reads (`PtrArgsOK`, a `range`, a `Room`, the call's
specification) are proved before it and passed in.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic FVM.Memory LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own MProp
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.CallSite
variable {w : Who}

/-! ## The attribute records -/

-- A `-O1` call site's `noundef nonnull`, a reference's `noundef nonnull align 4
-- dereferenceable(4)`, and a callee's `valueChecks` are `ptrChecked`, not `plain`.
#guard ParamAttrs.ptrChecked { noundef := true, nonnull := true }
#guard !ParamAttrs.plain { noundef := true, nonnull := true }
#guard ParamAttrs.ptrChecked { noundef := true, nonnull := true, align := some 4, deref := 4 }
-- What the check does not decide: a `byval` copy, a `writable` store-back, a `range`.
#guard !ParamAttrs.ptrChecked { byval := some (.int 32), align := some 4 }
#guard !ParamAttrs.ptrChecked { writable := true, deref := 4 }
#guard !ParamAttrs.ptrChecked { range := some (0, 4) }
#guard ParamAttrs.derefNeed [{ noundef := true, nonnull := true, align := some 4, deref := 4 },
  { derefOrNull := 8 }] == 8
#guard ParamAttrs.derefAll [{ derefOrNull := 8 }] == 0

/-- `PtrArgsOK` is not trivial: the null pointer fails a `nonnull` source (the null block is at
address 0). -/
example : ¬ PtrArgsOK Mem.empty [{ noundef := true, nonnull := true }] Ptr.null := by
  rintro ⟨⟨ad, had, hnn, -⟩, -⟩
  have h0 : ad = 0 := by
    simp [Mem.addrOf, Mem.empty, Mem.meta?, BlockMeta.null, Ptr.null] at had
    exact had.symm
  exact hnn rfl h0

/-- A `plain` record is `ptrChecked`. -/
example : ParamAttrs.ptrChecked { noundef := true } :=
  ParamAttrs.ptrChecked_of_plain rfl

/-- On `plain` sources `PtrArgsOK` is the block's existence (`PtrArgsOK.plain_iff`). -/
example (m : Mem) (p : Ptr) :
    PtrArgsOK m [{ noundef := true }, {}] p ↔ ∃ ad, m.addrOf p = some ad :=
  PtrArgsOK.plain_iff rfl

/-- The `nonnull` side from the layout invariant (`Mem.Placed`): a pointer into a block other
than the null block, at an offset inside it, as `main`'s global. -/
example (m : Mem) (hp : m.Placed) (p : Ptr) (k : BlockMeta) (hk : m.meta? p.blk = some k)
    (hb : p.blk ≠ 0) (ho : p.off = 0) :
    PtrArgsOK m [{ noundef := true, nonnull := true }, { noundef := true }] p :=
  PtrArgsOK.of_placed rfl rfl hp hk hb (by simp [ho])

/-! ## `main` calling `sum` (C, `-O1`): a global operand at a `nonnull` site, a `tail` call -/

ll_def m5 "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@__const.main.a = private unnamed_addr constant [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 16
define dso_local i32 @sum(ptr nofree noundef readonly captures(none) %0, i32 noundef %1) local_unnamed_addr #0 {
  %3 = icmp sgt i32 %1, 0
  br i1 %3, label %4, label %6
4:
  %5 = zext nneg i32 %1 to i64
  br label %8
6:
  %7 = phi i32 [ 0, %2 ], [ %13, %8 ]
  ret i32 %7
8:
  %9 = phi i64 [ 0, %4 ], [ %14, %8 ]
  %10 = phi i32 [ 0, %4 ], [ %13, %8 ]
  %11 = getelementptr inbounds nuw [4 x i8], ptr %0, i64 %9
  %12 = load i32, ptr %11, align 4
  %13 = add nsw i32 %12, %10
  %14 = add nuw nsw i64 %9, 1
  %15 = icmp eq i64 %14, %5
  br i1 %15, label %6, label %8
}
define dso_local i32 @main() local_unnamed_addr #1 {
  %1 = tail call i32 @sum(ptr noundef nonnull @__const.main.a, i32 noundef 4)
  ret i32 %1
}
attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable }
"

-- `main` is `memory(none)`; its call site is `tail` with a `nonnull` global argument.
#guard m5.f1.attrs.mem.other == .none && m5.f1.attrs.mem.argmem == .none

section
variable [Who]

/-- `main`'s state in its block: inside the call (`InCallKept`), the table's entry for
`@__const.main.a`, its address nonzero. -/
structure MainSt (s₀ : St) (a : Ptr) (ad : BitVec 64) (s : St) : Prop
    extends InCallKept 1 s₀ s where
  table : s.addrs.globals[0]? = some a
  addr : s.mem.addrOf a = some ad
  nz : ad ≠ 0

end

/-- **`main`'s block over owned memory**, under a call-site specification of `sum` at the table's
pointer of `@__const.main.a` that asks `A` and returns `10`, keeping the state: the global operand
(`ltripleL_const_global`), the `nonnull` site's `PtrArgsOK` (`PtrArgsOK.of_addr`), the call
(`ltripleL_call_of_spec`; the table's entry and `A` asked before it and not kept after it,
`ltripleL_call_keepTo`), the arguments after it, the exit. Owning nothing, it leaves no VC. -/
theorem main_body (s₀ : St) (a : Ptr) (ad : BitVec 64) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event)
      (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val 10))) o s' h'⦄
        Module.call {} m5 ⟨.fn 0, [.ptr (.val a), .int 32 (.val 4#32)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL (fnBody {} m5 (Module.call {} m5) 1 m5.f1 (0, #[])).run
      (fun _ s _ r => (MainSt s₀ a ad s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 32 (.val 10))) ∧ St.KeptR s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, MainSt s₀ a ad s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, InCallKept 1 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hptr : ∀ s, MainSt s₀ a ad s ∧ A s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true }, { noundef := true }] a :=
    fun _ h => PtrArgsOK.of_addr rfl rfl h.1.addr h.1.nz
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} m5 ⟨.fn 0, [.ptr (.val a), .int 32 (.val 4#32)], tys, {}⟩)
        (fun _ s _ r => (MainSt s₀ a ad s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val 10)) ∧ InCallKept 1 s₀ s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.toInCallKept.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  llvm_lvcgen specs [ltripleL_const_global 0 a (fun s => MainSt s₀ a ad s ∧ A s)
      (fun _ h => h.1.table), hcall,
      ltripleL_popFrame_kept s₀ (InCallKept 1 s₀) (fun _ h => h)]
    using hT, hK, hptr

/-- **`main`'s block**, under a call-site specification of `sum` at the table's pointer of
`@__const.main.a` that asks `A` and returns `10`, keeping the state (`St.KeptR`). From `main_body`
with `Mem.Wf` added (`triple_block_of_run`, `triple_of_ltripleL_pure`): owning nothing. -/
theorem mainBlk (s₀ : St) (a : Ptr) (ad : BitVec 64) (A : St → Prop)
    (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event)
      (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val 10))) o s' h'⦄
        Module.call {} m5 ⟨.fn 0, [.ptr (.val a), .int 32 (.val 4#32)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.addrs.globals[0]? = some a ∧ s.mem.addrOf a = some ad ∧
      ad ≠ 0 ∧ A s ∧ s.mem.Wf⦄
      fnBody {} m5 (Module.call {} m5) 1 m5.f1 (0, #[])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (main_body s₀ a ad A hF)
    (fun _ s _ ⟨hK, ht, had, hz, hA, hW⟩ => ⟨hW, ⟨⟨hK, ht, had, hz⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-- `mainBlk` holds of a specification of `sum` that asks only the table's entry, at every
pointer (the form before the precondition `A` was a parameter): `A` is the entry, which the
block's precondition already names. -/
example (s₀ : St) (a : Ptr) (ad : BitVec 64) (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (p : Ptr) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
      (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => s.addrs.globals[0]? = some p) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val 10))) o s' h'⦄
        Module.call {} m5 ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.addrs.globals[0]? = some a ∧ s.mem.addrOf a = some ad ∧
      ad ≠ 0 ∧ s.mem.Wf⦄
      fnBody {} m5 (Module.call {} m5) 1 m5.f1 (0, #[])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 10)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  ⟨fun o s h ⟨hK, ht, had, hz, hW⟩ => (mainBlk s₀ a ad (fun s => s.addrs.globals[0]? = some a) J
    (hF a)).le_wp o s h ⟨hK, ht, had, hz, ht, hW⟩⟩

/-! ## A C++ reference call (`-O1`): `nonnull align 4 dereferenceable(4)` on both sides -/

ll_def rMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local noundef range(i32 -2147483647, -2147483648) i32 @_Z5byrefRKi(ptr nofree noundef nonnull readonly align 4 captures(none) dereferenceable(4) %0) local_unnamed_addr #3 {
  %2 = load i32, ptr %0, align 4
  %3 = add nsw i32 %2, 1
  ret i32 %3
}
define dso_local noundef range(i32 -2147483647, -2147483648) i32 @_Z7useref2PKi(ptr nofree noundef nonnull readonly captures(none) %0) local_unnamed_addr #4 {
  %2 = tail call noundef i32 @_Z5byrefRKi(ptr noundef nonnull align 4 dereferenceable(4) %0)
  ret i32 %2
}
attributes #3 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
attributes #4 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
"

-- The callee's value checks (what the call checks besides the site's) are not `plain` either:
-- every call of a reference parameter needs `PtrArgsOK`, whatever the site says.
#guard !(rMod.f0.paramAttrs.map ParamAttrs.valueChecks).all (·.plain)
#guard (rMod.f0.paramAttrs.map ParamAttrs.valueChecks).all (·.ptrChecked)

section
variable [Who]

/-- `useref2`'s state in its block: inside the call, `%0`'s address nonzero, aligned to 4, and its
4 bytes readable. -/
structure RefSt (s₀ : St) (p : Ptr) (ad : BitVec 64) (s : St) : Prop
    extends InCallKept 1 s₀ s where
  addr : s.mem.addrOf p = some ad
  nz : ad ≠ 0
  al : s.mem.alignedAt (.val p) 4 = true
  rd : ∃ k, s.mem.check p 4 1 .read = .ok k

end

/-- **`useref2`'s block over owned memory**, under a call-site specification of `byref` that asks
`A` and returns `n`, in `byref`'s `range`: the site's `PtrArgsOK` (`PtrArgsOK.of_check`), the call,
its result under `byref`'s `range` (`ltripleL_checkAttrsAll_int_val`), the arguments after it,
`useref2`'s own `range` at its `ret` (`triple_checkAttrsFull_int`), the exit. -/
theorem ref_body (p : Ptr) (ad : BitVec 64) (n : BitVec 32)
    (hn : inRange n 2147483649 2147483648 = true) (s₀ : St) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} rMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL (fnBody {} rMod (Module.call {} rMod) 1 rMod.f1 (0, #[.ptr (.val p)])).run
      (fun _ s _ r => (RefSt s₀ p ad s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 32 (.val n))) ∧ St.KeptR s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, RefSt s₀ p ad s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, InCallKept 1 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hptr : ∀ s, RefSt s₀ p ad s ∧ A s →
      PtrArgsOK s.mem [{ noundef := true, nonnull := true, align := some 4, deref := 4 },
        { noundef := true, nonnull := true, align := some 4, deref := 4 }] p := fun _ h => by
    obtain ⟨k, hk⟩ := h.1.rd
    exact PtrArgsOK.of_check (ks := [4, 4]) rfl rfl h.1.addr h.1.nz (by simp [h.1.al]) hk
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} rMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
        (fun _ s _ r => (RefSt s₀ p ad s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val n)) ∧ InCallKept 1 s₀ s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.toInCallKept.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  -- the call result under `byref`'s `range`, given whole: its literal sources and `hn`
  have hra : ([(Option.map (fun x => x.retAttrs) rMod.funcs[0]?).getD ({} : ParamAttrs),
      { noundef := true }].all
      fun a => ({ a with range := none } : ParamAttrs).plain &&
        a.range.all (fun r => inRange n r.1 r.2)) = true := by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨rfl, hn⟩, rfl, rfl⟩
  llvm_lvcgen specs [hcall, ltripleL_checkAttrsAll_int_val (ha := hra) (Φ := InCallKept 1 s₀),
      ltripleL_popFrame_kept s₀ (InCallKept 1 s₀) (fun _ h => h)]
    using hT, hK, hptr

/-- **`useref2`'s block**, under a call-site specification of `byref` that asks `A` and returns
`n`, in `byref`'s `range` (`n ≠ INT_MIN`, LLVM's range `[-2147483647, -2147483648)` wrapping, read
as unsigned). From `ref_body` with `Mem.Wf` added: owning nothing. -/
theorem refBlk (p : Ptr) (ad : BitVec 64) (n : BitVec 32)
    (hn : inRange n 2147483649 2147483648 = true) (s₀ : St) (A : St → Prop)
    (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} rMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.mem.addrOf p = some ad ∧ ad ≠ 0 ∧
      s.mem.alignedAt (.val p) 4 = true ∧ (∃ k, s.mem.check p 4 1 .read = .ok k) ∧ A s ∧
      s.mem.Wf⦄
      fnBody {} rMod (Module.call {} rMod) 1 rMod.f1 (0, #[.ptr (.val p)])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val n)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (ref_body p ad n hn s₀ A hF)
    (fun _ s _ ⟨hK, had, hz, hal, hk, hA, hW⟩ => ⟨hW, ⟨⟨hK, had, hz, hal, hk⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-- `byref`'s `range` excludes exactly `INT_MIN`. -/
example : inRange (0x80000000#32) 2147483649 2147483648 = false := by decide
example : inRange (0x7fffffff#32) 2147483649 2147483648 = true := by decide

/-! ## Attributes from the callee's declaration (C, `-O1`): a plain call site

Clang 23.1.3 `-O1` calls `g1(const int *p) __attribute__((nonnull))` as
`tail call i32 @g1(ptr noundef %q)`, and `g2(const int p[static 2])` (`align 4
dereferenceable(8)` on the parameter) as `tail call i32 @g2(ptr noundef %q)`: the call site says
nothing, the callee's declaration does. -/

ll_def sMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define dso_local i32 @g1(ptr nofree noundef nonnull readonly captures(none) %p) local_unnamed_addr #0 {
entry:
  %0 = load i32, ptr %p, align 4
  ret i32 %0
}
define dso_local i32 @c1(ptr nofree noundef nonnull readonly captures(none) %q) local_unnamed_addr #1 {
entry:
  %call = tail call i32 @g1(ptr noundef %q)
  ret i32 %call
}
define dso_local i32 @g2(ptr nofree noundef readonly align 4 captures(none) dereferenceable(8) %p) local_unnamed_addr #0 {
entry:
  %0 = load i32, ptr %p, align 4
  %arrayidx1 = getelementptr inbounds nuw i8, ptr %p, i64 4
  %1 = load i32, ptr %arrayidx1, align 4
  %add = add nsw i32 %1, %0
  ret i32 %add
}
define dso_local i32 @c2(ptr nofree noundef readonly captures(none) %q, i32 noundef %b) local_unnamed_addr #1 {
entry:
  %tobool.not = icmp eq i32 %b, 0
  br i1 %tobool.not, label %cond.end, label %cond.true

cond.true:
  %call = tail call i32 @g2(ptr noundef %q)
  br label %cond.end

cond.end:
  %cond = phi i32 [ %call, %cond.true ], [ 0, %entry ]
  ret i32 %cond
}
attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable }
"

-- The call sites are `plain`, the callees' value checks are not.
#guard (sMod.f1.blocks[0]!).insts.length == 1
#guard !(sMod.f0.paramAttrs.map ParamAttrs.valueChecks).all (·.plain)
#guard !(sMod.f2.paramAttrs.map ParamAttrs.valueChecks).all (·.plain)
#guard sMod.labels_f3 == ["%entry", "%cond.true", "%cond.end"]

section
variable [Who]

/-- A caller's state at a call of a `nonnull` parameter: inside the call of `f` (`InCallKept`),
the pointer's address nonzero. -/
structure AddrSt (f : FnId) (s₀ : St) (p : Ptr) (ad : BitVec 64) (s : St) : Prop
    extends InCallKept f s₀ s where
  addr : s.mem.addrOf p = some ad
  nz : ad ≠ 0

/-- `AddrSt`, the pointer aligned to 4 and its `n` bytes readable. -/
structure DerefSt (f : FnId) (s₀ : St) (p : Ptr) (ad : BitVec 64) (n : Nat) (s : St) : Prop
    extends AddrSt f s₀ p ad s where
  al : s.mem.alignedAt (.val p) 4 = true
  rd : ∃ k, s.mem.check p n 1 .read = .ok k

end

/-- **`c1`'s block over owned memory**, under a call-site specification of `g1` that asks `A` and
returns `n`: the site's `PtrArgsOK` with the callee's `nonnull` (`PtrArgsOK.of_addr`), the call, the
exit. -/
theorem c1_body (p : Ptr) (ad : BitVec 64) (n : BitVec 32) (s₀ : St) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} sMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL (fnBody {} sMod (Module.call {} sMod) 1 sMod.f1 (0, #[.ptr (.val p)])).run
      (fun _ s _ r => (AddrSt 1 s₀ p ad s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 32 (.val n))) ∧ St.KeptR s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, AddrSt 1 s₀ p ad s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, InCallKept 1 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hptr : ∀ s, AddrSt 1 s₀ p ad s ∧ A s →
      PtrArgsOK s.mem [{ noundef := true }, { noundef := true, nonnull := true }] p :=
    fun _ h => PtrArgsOK.of_addr rfl rfl h.1.addr h.1.nz
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} sMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩)
        (fun _ s _ r => (AddrSt 1 s₀ p ad s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val n)) ∧ InCallKept 1 s₀ s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.toInCallKept.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  llvm_lvcgen specs [hcall, ltripleL_popFrame_kept s₀ (InCallKept 1 s₀) (fun _ h => h)]
    using hT, hK, hptr

/-- **`c1`'s block**, under a call-site specification of `g1` that asks `A` and returns `n`. From
`c1_body` with `Mem.Wf` added: owning nothing. -/
theorem c1Blk (p : Ptr) (ad : BitVec 64) (n : BitVec 32) (s₀ : St) (A : St → Prop)
    (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} sMod ⟨.fn 0, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.mem.addrOf p = some ad ∧ ad ≠ 0 ∧ A s ∧ s.mem.Wf⦄
      fnBody {} sMod (Module.call {} sMod) 1 sMod.f1 (0, #[.ptr (.val p)])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val n)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (c1_body p ad n s₀ A hF)
    (fun _ s _ ⟨hK, had, hz, hA, hW⟩ => ⟨hW, ⟨⟨hK, had, hz⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-- **`c2`'s `cond.true` block (label 1) over owned memory**, under a call-site specification of
`g2` that asks `A` and returns `n`: the site's `PtrArgsOK` with the callee's `align 4
dereferenceable(8)` (`PtrArgsOK.of_check`), the call, the jump to `cond.end` with the result. -/
theorem c2_body (p : Ptr) (ad : BitVec 64) (n : BitVec 32) (c : Val) (s₀ : St) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} sMod ⟨.fn 2, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL
      (fnBody {} sMod (Module.call {} sMod) 3 sMod.f3
        (1, #[.ptr (.val p), .int 32 (.val 1), c])).run
      (fun _ s _ r => (DerefSt 3 s₀ p ad 8 s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .error (2, #[.ptr (.val p), .int 32 (.val 1), c, .int 32 (.val n)]) ∧
        InCallKept 3 s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, DerefSt 3 s₀ p ad 8 s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, InCallKept 3 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  have hptr : ∀ s, DerefSt 3 s₀ p ad 8 s ∧ A s →
      PtrArgsOK s.mem [{ noundef := true }, { noundef := true, align := some 4, deref := 8 }] p :=
    fun _ h => by
      obtain ⟨k, hk⟩ := h.1.rd
      exact PtrArgsOK.of_check (ks := [4]) rfl rfl h.1.addr h.1.nz (by simp [h.1.al]) hk
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} sMod ⟨.fn 2, [.ptr (.val p)], tys, {}⟩)
        (fun _ s _ r => (DerefSt 3 s₀ p ad 8 s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val n)) ∧ InCallKept 3 s₀ s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.toInCallKept.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  llvm_lvcgen specs [hcall] using hT, hK, hptr

/-- **`c2`'s `cond.true` block** (label 1), under a call-site specification of `g2` that asks `A`
and returns `n`: the jump to `cond.end` with the result. From `c2_body` with `Mem.Wf` added: owning
nothing. -/
theorem c2Blk (p : Ptr) (ad : BitVec 64) (n : BitVec 32) (c : Val) (s₀ : St) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} sMod ⟨.fn 2, [.ptr (.val p)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 3 s₀ s ∧ s.mem.addrOf p = some ad ∧ ad ≠ 0 ∧
      s.mem.alignedAt (.val p) 4 = true ∧ (∃ k, s.mem.check p 8 1 .read = .ok k) ∧ A s ∧
      s.mem.Wf⦄
      fnBody {} sMod (Module.call {} sMod) 3 sMod.f3 (1, #[.ptr (.val p), .int 32 (.val 1), c])
    ⦃fun _ _ _ _ => False;
      (fun j _ s _ => j = (2, #[.ptr (.val p), .int 32 (.val 1), c, .int 32 (.val n)]) ∧
        InCallKept 3 s₀ s, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (c2_body p ad n c s₀ A hF)
    (fun _ s _ ⟨hK, had, hz, hal, hk, hA, hW⟩ => ⟨hW, ⟨⟨⟨hK, had, hz⟩, hal, hk⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-! ## A `nonnull` pointer result (C, `-O1`)

Clang `-O1` infers `nonnull` on `getp`'s result (`&g_arr[i & 7]`) and on its caller `pass`'s. The
call result is checked against `[getp's return attributes, the call site's]`, the first a lookup in
the module. -/

ll_def retMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g_arr = dso_local global [16 x i32] zeroinitializer, align 16
define dso_local nonnull ptr @getp(i32 noundef %0) local_unnamed_addr #0 {
  %2 = and i32 %0, 7
  %3 = zext nneg i32 %2 to i64
  %4 = getelementptr inbounds nuw [4 x i8], ptr @g_arr, i64 %3
  ret ptr %4
}
define dso_local nonnull ptr @pass(i32 noundef %0) local_unnamed_addr #1 {
  %2 = tail call ptr @getp(i32 noundef %0)
  ret ptr %2
}
attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable }
"

#guard retMod.f0.retAttrs.nonnull && !retMod.f0.retAttrs.plain

theorem AddrSt.keptR {f : FnId} {s₀ : St} {p : Ptr} {ad : BitVec 64} {s s' : St}
    (h : AddrSt f s₀ p ad s) (hk : St.KeptR s s') : AddrSt f s₀ p ad s' :=
  ⟨h.toInCallKept.keptR hk, by simpa [Mem.addrOf, Mem.meta?, hk.blocks] using h.addr, h.nz⟩

/-- **`pass`'s block over owned memory**, under a call-site specification of `getp` that asks `A`
and returns `q`: the call, its result's `PtrArgsOK` under `getp`'s `nonnull`
(`Spec.checkAttrsAll_ptrArgs`, the block kept by the call), `pass`'s own `nonnull` return check
(`Spec.checkAttrs_ptr`), the exit. -/
theorem pass_body (s₀ : St) (i : BitVec 32) (q : Ptr) (ad : BitVec 64) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.ptr (.val q))) o s' h'⦄
        Module.call {} retMod ⟨.fn 0, [.int 32 (.val i)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL
      (fnBody {} retMod (Module.call {} retMod) 1 retMod.f1 (0, #[.int 32 (.val i)])).run
      (fun _ s _ r => (AddrSt 1 s₀ q ad s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.ptr (.val q))) ∧ St.KeptR s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, AddrSt 1 s₀ q ad s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, AddrSt 1 s₀ q ad s → TopFrameEmpty s.mem := fun _ h => h.frame
  -- the call result under `getp`'s `nonnull` and the call site's record
  have hres : ∀ s, AddrSt 1 s₀ q ad s → PtrArgsOK s.mem
      [(Option.map (fun x => x.retAttrs) retMod.funcs[0]?).getD ({} : ParamAttrs), {}] q :=
    fun _ h => PtrArgsOK.of_addr rfl rfl h.addr h.nz
  -- `pass`'s own `nonnull` result
  have hret : ∀ s, AddrSt 1 s₀ q ad s → PtrArgOK s.mem { nonnull := true } q :=
    fun _ h => ⟨⟨ad, h.addr, fun _ => h.nz, by simp⟩, Or.inl rfl⟩
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} retMod ⟨.fn 0, [.int 32 (.val i)], tys, {}⟩)
        (fun _ s _ r => (AddrSt 1 s₀ q ad s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.ptr (.val q)) ∧ AddrSt 1 s₀ q ad s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  llvm_lvcgen specs [hcall,
      ltripleL_popFrame_kept s₀ (AddrSt 1 s₀ q ad) (fun _ h => h.toInCallKept)]
    using hT, hK, hres, hret

/-- **`pass`'s block**, under a call-site specification of `getp` that asks `A` and returns `q`.
From `pass_body` with `Mem.Wf` added: owning nothing. -/
theorem passBlk (s₀ : St) (i : BitVec 32) (q : Ptr) (ad : BitVec 64) (A : St → Prop)
    (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.ptr (.val q))) o s' h'⦄
        Module.call {} retMod ⟨.fn 0, [.int 32 (.val i)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.mem.addrOf q = some ad ∧ ad ≠ 0 ∧ A s ∧ s.mem.Wf⦄
      fnBody {} retMod (Module.call {} retMod) 1 retMod.f1 (0, #[.int 32 (.val i)])
    ⦃fun r _ s _ => r = .ret (.ptr (.val q)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (pass_body s₀ i q ad A hF)
    (fun _ s _ ⟨hK, had, hz, hA, hW⟩ => ⟨hW, ⟨⟨hK, had, hz⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-! ## A constant `getelementptr` argument (C, `-O1`: `sum(g_arr + 4)`) -/

ll_def gMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
@g_arr = dso_local global [16 x i32] zeroinitializer, align 16
define dso_local i32 @sum(ptr nofree noundef readonly captures(none) %a, i32 noundef %n) local_unnamed_addr #0 {
entry:
  ret i32 0
}
define dso_local i32 @tail_sum() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @sum(ptr noundef nonnull getelementptr inbounds nuw (i8, ptr @g_arr, i64 16), i32 noundef 4)
  ret i32 %call
}
attributes #0 = { nofree noinline norecurse nosync nounwind memory(argmem: read) uwtable }
attributes #1 = { nofree norecurse nosync nounwind memory(read, argmem: none, inaccessiblemem: none, target_mem: none) uwtable }
"

section
variable [Who]

/-- `tail_sum`'s state in its block: inside the call, the table's entry for `@g_arr`, room for 16
bytes from it, and `g_arr + 16`'s address nonzero. -/
structure TailSt (s₀ : St) (a : Ptr) (ad : BitVec 64) (s : St) : Prop
    extends InCallKept 1 s₀ s where
  table : s.addrs.globals[0]? = some a
  room : Room s.mem a 16
  addr : s.mem.addrOf (a.add 16) = some ad
  nz : ad ≠ 0

end

/-- **`tail_sum`'s block over owned memory**, under a call-site specification of `sum` at
`g_arr + 16` that asks `A` and returns `n`: the constant `getelementptr` (`Spec.const_gep`, the
global's address by `ltripleL_const_global`, then `Spec.gep_val64` with its `Room`), the site's
`PtrArgsOK` at `g_arr + 16`, the call, the exit. -/
theorem tail_body (s₀ : St) (a : Ptr) (ad : BitVec 64) (n : BitVec 32) (A : St → Prop)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event)
      (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} gMod ⟨.fn 0, [.ptr (.val (a.add 16)), .int 32 (.val 4#32)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    LTriple stL (fnBody {} gMod (Module.call {} gMod) 1 gMod.f1 (0, #[])).run
      (fun _ s _ r => (TailSt s₀ a ad s ∧ A s) ∧ emp r)
      (fun r _ s _ res => (r = .ok (.ret (.int 32 (.val n))) ∧ St.KeptR s₀ s) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  have hT : ∀ s, TailSt s₀ a ad s ∧ A s → TopFrameEmpty s.mem := fun _ h => h.1.frame
  have hK : ∀ s, InCallKept 1 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  -- the constant `getelementptr`'s `Room`, and the site's check at `g_arr + 16`
  have hroom : ∀ s, TailSt s₀ a ad s ∧ A s → Room s.mem a ((16#64).toNat * 1) :=
    fun _ h => h.1.room
  have hptr : ∀ s, TailSt s₀ a ad s ∧ A s → PtrArgsOK s.mem [{ noundef := true, nonnull := true },
      ((Option.map (fun x => List.map ParamAttrs.valueChecks x.paramAttrs) gMod.funcs[0]?).getD
        []).getD 0 ({} : ParamAttrs)] (a.add ((16#64).toNat * 1)) :=
    fun _ h => PtrArgsOK.of_addr rfl rfl h.1.addr h.1.nz
  have hcall : ∀ tys (G : LProp)
      (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event),
      LTriple stL (Module.call {} gMod
          ⟨.fn 0, [.ptr (.val (a.add ((16#64).toNat * 1))), .int 32 (.val 4#32)], tys, {}⟩)
        (fun _ s _ r => (TailSt s₀ a ad s ∧ A s) ∧ (emp ∗ G) r)
        (fun v _ s _ r => v = .ret (.int 32 (.val n)) ∧ InCallKept 1 s₀ s ∧ (emp ∗ G) r)
        QE DivPost.total := fun tys G QE =>
    ltripleL_call_keepTo (fun _ h => h.2) (fun _ _ h hk => h.1.toInCallKept.keptR hk)
      (fun s₁ => ltripleL_call_of_spec (hF tys) s₁ emp) G QE
  llvm_lvcgen specs [ltripleL_const_global 0 a (fun s => TailSt s₀ a ad s ∧ A s)
      (fun _ h => h.1.table), hcall,
      ltripleL_popFrame_kept s₀ (InCallKept 1 s₀) (fun _ h => h)]
    using hT, hK, hroom, hptr

/-- **`tail_sum`'s block**, under a call-site specification of `sum` at `g_arr + 16` that asks `A`
and returns `n`. From `tail_body` with `Mem.Wf` added: owning nothing. -/
theorem tailSumBlk (s₀ : St) (a : Ptr) (ad : BitVec 64) (n : BitVec 32) (A : St → Prop)
    (J : Label × Env → SemM.Assn St Event)
    (hF : ∀ (tys : List Ty) (Q : Ret → SemM.Assn St Event)
      (EU : Outcome → St → List Event → Prop),
      ⦃(fun _ s _ => A s) ⊓
        fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val n))) o s' h'⦄
        Module.call {} gMod ⟨.fn 0, [.ptr (.val (a.add 16)), .int 32 (.val 4#32)], tys, {}⟩
      ⦃Q; (EU, DivPost.total)⦄) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.addrs.globals[0]? = some a ∧ Room s.mem a 16 ∧
      s.mem.addrOf (a.add 16) = some ad ∧ ad ≠ 0 ∧ A s ∧ s.mem.Wf⦄
      fnBody {} gMod (Module.call {} gMod) 1 gMod.f1 (0, #[])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val n)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (tail_body s₀ a ad n A hF)
    (fun _ s _ ⟨hK, ht, hr, had, hz, hA, hW⟩ => ⟨hW, ⟨⟨hK, ht, hr, had, hz⟩, hA⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hk⟩ => by subst hr; exact ⟨rfl, hk⟩))

/-! ## `tail_sum`'s callee, proved: the block's specification is met

`gMod`'s `sum` returns `0` and reads nothing. Its contract over owned memory (`gsum_local`): from a
caller state where it is not active (`norecurse`) and its pointer's block exists (the entry's
check of a `noundef` pointer), the call returns `0` and gives the caller its state (`St.KeptR`).
Its whole-state contract (`gsum_spec`, `Mem.Wf` added) and call-site specification (`gsum_call`)
follow, and `tailSumBlk` holds of it (`tailSumBlk_sum`): a block statement whose callee
hypothesis is discharged. -/

section
variable [Who]

/-- The cut map of `sum`'s one block, inside the call from `s₀`: nothing owned. -/
def cutG (s₀ : St) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, _), _, s, _, r => InCallKept 0 s₀ s ∧ emp r
  | _, _, _, _, _ => False

end

/-- **`gMod`'s `sum`, its body**: `ret i32 0`, the frame popped. -/
theorem gsum_body (s₀ : St) (ρ : Env) :
    LTriple stL (runBM (fnBody {} gMod (Module.call {} gMod) 0 gMod.f0) (0, ρ))
      (fun _ s _ r => InCallKept 0 s₀ s ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0#32)) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hK : ∀ s, InCallKept 0 s₀ s → TopFrameEmpty s.mem := fun _ h => h.frame
  refine (LTriple.runBM_total (cutG s₀) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ h => h
  match l with
  | 0 =>
    llvm_lvcgen [cutG] specs [ltripleL_popFrame_kept s₀ (InCallKept 0 s₀) (fun _ h => h)]
      using hK
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`gMod`'s `sum`, total correctness, over owned memory**: from a caller state `s₀` where it is
not active and its pointer's block exists, the call returns `0` and gives the caller its stack,
blocks and contents (`St.KeptR`); no UB, no divergence. -/
theorem gsum_local (p : Ptr) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call {} gMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val 0#32)) ∧ St.KeptR s₀ s) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_call_fn gMod.get_f0 _ _ _ (Ψ := fun _ _ s _ r => InCallKept 0 s₀ s ∧ emp r)
    ((ltripleL_enterFn {} gMod 0 [.ptr (.val p), .int 32 (.val 4#32)] {}
      (Ψ := fun _ _ s _ => InCallKept 0 s₀ s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h.1.elim))
    fun ρ => gsum_body s₀ ρ
  refine ⟨fun o s h ⟨hs, hna, hp⟩ => ?_⟩
  subst hs
  exact (Spec.enterFnR gMod.get_f0 rfl _ _).le_wp o s h
    ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
      (PtrArgOK.of_meta hp rfl rfl rfl rfl)) (.cons (Or.inl rfl) (.nil _ _)),
      trivial, InCallR.enter _ _ _ _ _ s,
      by rw [enterR_mem]; exact enterSt_topFrameEmpty {} 0 (gMod.f0.attrs.meet {}) s,
      by rw [enterR_mem]; rfl, by rw [enterR_mem]; rfl⟩

/-- **`gMod`'s `sum`, total correctness, whole-state** (`gsum_local` with `Mem.Wf` at the call). -/
theorem gsum_spec (p : Ptr) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true ∧ s.mem.Wf⦄
      Module.call {} gMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 0#32)) ∧ St.KeptR s₀ s; ET⦄ := by
  llvm_from_native gsum_local p tys s₀

/-- **`gMod`'s `sum` at a call site** (`spec_of_contract_rel_total` over `gsum_spec`): the
specification `tail_body` and `tailSumBlk` take, its precondition what the callee needs. -/
theorem gsum_call (p : Ptr) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    ⦃(fun _ s _ => 0 ∉ s.active ∧ (s.mem.meta? p.blk).isSome = true ∧ s.mem.Wf) ⊓
      fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val 0#32))) o s' h'⦄
      Module.call {} gMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val 4#32)], tys, {}⟩
    ⦃Q; (EU, DivPost.total)⦄ :=
  spec_of_contract_rel_total (fun s₀ => gsum_spec p tys s₀) Q EU

/-- **`tail_sum`'s block with its callee proved** (`tailSumBlk` at `gsum_call`): from a state
inside the call where `sum` is not active and `g_arr + 16` is in a block, the block returns `0`
and gives the caller its state. -/
theorem tailSumBlk_sum (s₀ : St) (a : Ptr) (ad : BitVec 64) (J : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => InCallKept 1 s₀ s ∧ s.addrs.globals[0]? = some a ∧ Room s.mem a 16 ∧
      s.mem.addrOf (a.add 16) = some ad ∧ ad ≠ 0 ∧
      (0 ∉ s.active ∧ (s.mem.meta? (a.add 16).blk).isSome = true ∧ s.mem.Wf) ∧ s.mem.Wf⦄
      fnBody {} gMod (Module.call {} gMod) 1 gMod.f1 (0, #[])
    ⦃fun r _ s _ => r = .ret (.int 32 (.val 0#32)) ∧ St.KeptR s₀ s; (J, ET)⦄ :=
  tailSumBlk s₀ a ad 0#32 _ J (gsum_call (a.add 16))

end LLVM2Lean.Tests.IR.Logic.CallSite

import LLVM2Lean.Tests.IR.Logic.Support
import Std.Tactic.Do
import LLVM2Lean.IR.Own.Initializes
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.CallLocal
import LLVM2Lean.IR.Own.CallBody
import LLVM2Lean.IR.Own.StoredInts
import LLVM2Lean.IR.Own.Concrete

/-!
# Nested rooted activations: an `-O1` caller calling an `-O1` callee

`second` and `twice` below are Clang's default `-O1` output (Homebrew clang 23.1.3,
`--target=x86_64-unknown-linux-gnu -std=c11 -S -emit-llvm -O1 -fno-discard-value-names`) of

```c
__attribute__((noinline)) int second(const int *a) { return a[1]; }
int twice(const int *a) { return second(a) + a[0]; }
```

Both get `ptr nofree noundef readonly captures(none)` and `memory(argmem: read)`. Inside `second`,
called from `twice`, the pointer carries the roots of both activations, and `twice`'s activation
(`mem = none`, `argmem = read`) still judges every access (each activation is checked
separately, its callees' accesses included; docs: attributes and operand bundles, "Limits on the
callee").
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic FVM.Memory LLVM2Lean.IR.MemInst
  LLVM2Lean.IR.Own FVM.Memory.MemModel
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Nested
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

ll_def pairMod "; ModuleID = 'pair.c'
source_filename = \"pair.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @second(ptr nofree noundef readonly captures(none) %a) local_unnamed_addr #0 {
entry:
  %arrayidx = getelementptr inbounds nuw i8, ptr %a, i64 4
  %0 = load i32, ptr %arrayidx, align 4, !tbaa !9
  ret i32 %0
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable
define dso_local i32 @twice(ptr nofree noundef readonly captures(none) %a) local_unnamed_addr #1 {
entry:
  %call = tail call i32 @second(ptr noundef %a)
  %0 = load i32, ptr %a, align 4, !tbaa !9
  %add = add nsw i32 %0, %call
  ret i32 %add
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(argmem: read) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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
"

-- The inferred attributes reach the semantics: both functions `memory(argmem: read)`, `norecurse`.
#guard pairMod.f0.attrs.mem.argmem == .read && pairMod.f0.attrs.mem.other == .none
#guard pairMod.f1.attrs.mem.argmem == .read && pairMod.f1.attrs.mem.other == .none
#guard pairMod.f0.attrs.norecurse && pairMod.f1.attrs.norecurse
#guard pairMod.f0.paramAttrs.map (·.readonly) == [true]
#guard pairMod.f1.paramAttrs.map (·.readonly) == [true]

/-! ## Executable checks: entering `twice`, then `second` -/

/-- The caller's array: 16 bytes, block 1. -/
def arrMeta : BlockMeta :=
  { size := 16, align := 8, addr := 0x1000, kind := .stack, live := .alive }

/-- The state of `twice`'s caller: memory with the null block and the array, no activation. -/
def s0 : St := { mem := (Mem.empty.newBlock arrMeta).2 }

/-- The caller's pointer to its array. -/
def arr : Ptr := ⟨1, 0, []⟩

/-- Inside `twice` (function 1), entered with `arr`. -/
def inTwice : List Val × St := enterR {} 1 pairMod.f1 {} [.ptr (.val arr)] s0

/-- Inside `second` (function 0), entered from `twice` with `twice`'s argument. -/
def inSecond : List Val × St := enterR {} 0 pairMod.f0 {} inTwice.1 inTwice.2

/-- The result of `checkEffect` through `q` (`n` bytes, a write when `w`) at `s`, the activations
after, if the run terminates. -/
def check (s : St) (q : Ptr) (n : Nat) (w : Bool) :
    Option (Except Outcome (List Nat) × List Act) :=
  match (checkEffect (.val q) n w).run Orc.zero s with
  | .ret _ (r, s') => some (r, s'.acts)
  | .div _ => none

/-- An access passes and changes nothing. -/
def quiet (s : St) (q : Ptr) (n : Nat) (w : Bool) : Bool :=
  match check s q n w with
  | some (.ok [], acts) => acts == s.acts
  | _ => false

def isUB : Option (Except Outcome (List Nat) × List Act) → Bool
  | some (.error (.ub _), _) => true
  | _ => false

-- `second`'s argument carries both roots: its own (id 2) first, `twice`'s (id 1) kept.
#guard inSecond.1 == [.ptr (.val ⟨1, 0, [.arg 2 0 .none, .arg 1 0 .none]⟩)]
-- Two activations, both `mem = none`, `argmem = read`, one `readonly` shadow each.
#guard inSecond.2.acts.map (fun a => (a.id, a.mem, a.argmem, a.params.map (·.readonly))) ==
  [(2, .none, .read, [true]), (1, .none, .read, [true])]
-- A load through `second`'s argument passes both activations; a store is UB.
#guard quiet inSecond.2 ⟨1, 4, [.arg 2 0 .none, .arg 1 0 .none]⟩ 4 false
#guard isUB (check inSecond.2 ⟨1, 4, [.arg 2 0 .none, .arg 1 0 .none]⟩ 4 true)
-- Through a pointer with `second`'s root only (not based on `twice`'s parameter), `twice`'s
-- `mem = none` makes even the load UB: the outer activation judges the callee's access.
#guard isUB (check inSecond.2 ⟨1, 4, [.arg 2 0 .none]⟩ 4 false)
-- Through a pointer with `twice`'s root only, `second`'s `mem = none` makes the load UB.
#guard isUB (check inSecond.2 ⟨1, 4, [.arg 1 0 .none]⟩ 4 false)
-- The predicate `StG.passes` agrees.
#guard inSecond.2.passes [.arg 2 0 .none, .arg 1 0 .none] false
#guard !inSecond.2.passes [.arg 2 0 .none] false

/-! ## The common case on literal activations -/

/-- The activation of `second` (or `twice`: the same attributes) as entering builds it, its mark, id
and argument's block symbolic. -/
def roAct (mark id b : Nat) : Act :=
  { (pairMod.f0.attrs.meet {}).act mark with
    id := id
    params := [{ idx := 0, blk := b, readonly := true, nofree := true, addr := .none }] }

#guard inSecond.2.acts == [roAct 2 2 1, roAct 2 1 1]

/-- **A load inside `second` through the pointer rooted in both activations**, above activations
that restrict nothing (`EffectOK.nested`): each activation's condition by `rfl`. -/
example (s : St) (rest : List Act) (m₁ m₂ i j b : Nat)
    (hs : s.acts = roAct m₁ i b :: roAct m₂ j b :: rest) (hi : i ≠ 0) (hj : j ≠ 0)
    (hij : i ≠ j) (hu : (s.setActs rest).untaggedFree = true)
    (hid : rest.all (fun c => c.id != i && c.id != j) = true) (ρ : Env) (lvl : Nat) (q : Ptr)
    (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = [.arg i 0 .none, .arg j 0 .none])
    (hen : s.errnoAt q.blk = false) : EffectOK ρ lvl s false :=
  EffectOK.nested hs hρ hq hi hj hij hu hid rfl rfl

/-- A store through it is UB: `Act.breaks` holds of the callee (`readonly`), whatever the caller. -/
example (m₁ i b : Nat) (T : List Root) (hT : T.any (Root.isArg i 0) = true) (k : BlockMeta)
    (blk : BlockId) : (roAct m₁ i b).breaks T blk k true = true :=
  Act.breaks_readonly (pr := { idx := 0, blk := b, readonly := true, nofree := true, addr := .none })
    (by simp [roAct]) hT rfl blk k

/-! ## A tracking caller: what `InCallR` cannot follow

A caller that tracks its writes (a `writeonly` parameter, a right `write`) notes its callee's writes
too (`accessCheck` maps `Act.noteWrite` over every live activation): after a callee's store through
a pointer based on the caller's `writeonly` parameter, the caller's activation is no longer the one
the callee was entered with, so `InCallR` (`s.acts.tail = s₀.acts`) fails inside the callee, and
`St.StackKept` (`s.acts = s₀.acts`) after it. A noted write keeps the shape
`{ a with written := w } :: rest` (`St.noteWriteVia_acts`) only for activations above outer ones
that track nothing. -/

ll_def wMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define void @put(ptr noundef writeonly captures(none) %p) memory(argmem: write) {
entry:
  store i32 0, ptr %p, align 4
  ret void
}
define void @fill(ptr noundef writeonly captures(none) %p) memory(argmem: write) {
entry:
  call void @put(ptr noundef %p)
  ret void
}"

def inFill : List Val × St := enterR {} 1 wMod.f1 {} [.ptr (.val arr)] s0
def inPut : List Val × St := enterR {} 0 wMod.f0 {} inFill.1 inFill.2

-- Both activations track their writes; `put`'s pointer carries both roots.
#guard inPut.2.acts.map (·.tracksWrites) == [true, true]
#guard inPut.1 == [.ptr (.val ⟨1, 0, [.arg 2 0 .none, .arg 1 0 .none]⟩)]
-- `put`'s store passes, and `fill`'s activation records it: the activations below `put`'s are not
-- `fill`'s state's any more.
#guard match check inPut.2 ⟨1, 0, [.arg 2 0 .none, .arg 1 0 .none]⟩ 4 true with
  | some (.ok [], acts) => acts.tail != inFill.2.acts &&
      acts.tail.map (·.written) == [[(1, [(0, 4)])]]
  | _ => false

/-! ## The pair proved over owned memory: `second`'s contract used at `twice`'s call site

`second` reads element 1 of an array of two `int`s and `twice` calls it, then reads element 0.
Each is proved natively, as `LLVM2Lean/Tests/Bench/B2/Sum.lean`'s reader and its caller: the
array owned as the bytes stored there, whatever they are, at any permission, with its read guards
read off a snapshot `m₀` (`ownStoredG`), and read as the `int`s `[x, y]` (`ReadsInts`, a fact on
the state). `llvm_lvcgen` walks each block: the load's effect check is the policy's `read` request
(`ltripleL_checkInstEffect_load_policed`), passed by the activations' verdict on the pointer, the
load is the owned bytes' (`ltripleL_loadInt32G_ownArr`), the `ret` pops a frame owning no block
(`ltripleL_popFrame_kept`). `twice`'s call of `second` costs `second`'s native contract kept at the
call site (`ltripleL_call_keep`): `twice`'s state facts pass the call by the relation the contract
gives (`St.KeptR`), and the bytes pass to `second` and back. The original statements follow with
`Mem.Wf` added (`llvm_from_native`). -/

/-- The activations `bindRoots` prunes the argument's roots over, entering `second` from `s₀`. -/
abbrev secondActs (s₀ : St) : List Act :=
  (pairMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `second`'s body receives for the caller's `q`. -/
abbrev secondArg (q : Ptr) (s₀ : St) : Ptr :=
  { q.pruneRoots (secondActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (q.pruneRoots (secondActs s₀)).tags }

/-- The argument `second`'s body receives: the caller's pointer, its roots pruned, under the new
root `arg s₀.nextAct 0 none` (`captures(none)`). -/
theorem second_rootVals (q : Ptr) (hb : q.blk ≠ 0) (s₀ : St) :
    rootVals {} pairMod.f0 {} [.ptr (.val q)] s₀ = [.ptr (.val (secondArg q s₀))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep,
    secondActs]

/-- `second`'s activation lets a load through its parameter pass (`memory(argmem: read)`,
`readonly`). -/
theorem second_passesArg (q : Ptr) (hb : q.blk ≠ 0) (s₀ : St) :
    (rootAct {} pairMod.f0 {} [.ptr (.val q)] s₀).passesArg 0 false = true := by
  root_simp [hb]

/-- **What `second`'s block keeps** inside the call from `s₀`, `q` the caller's pointer: the
guarded reader's state facts (`ReadInvG`) of the two `int`s at the pointer the body received. -/
abbrev SI (s₀ : St) (q : Ptr) : St → Prop := ReadInvG 0 s₀ (secondArg q s₀) 2

/-- The cut map of `second`'s one block: entered with the argument, the reader's state facts, the
stored bytes owned with their read guards. -/
def secondCut (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val (secondArg q s₀))] ∧ SI s₀ q s ∧
      ownStoredG m₀ 32 (secondArg q s₀) π .read 4 2 bs r
  | _, _, _, _, _ => False

/-- **`second`'s body inside the call from `s₀`**, over the stored bytes `bs` owned at `π` with
their read guards (read off a snapshot `m₀` whose guards `s₀` keeps) and read as `[x, y]` in `s₀`:
the `getelementptr` (room), the load of element 1 (its check passed by the activations' verdict on
the pointer, `ReadInvG.pass`), the exit. It returns `y`, gives the bytes back and the caller its
state (`St.KeptR s₀`); no UB, no divergence. -/
theorem second_body (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (q : Ptr) (π : Perm)
    (bs : List Byte) (x y : BitVec 32)
    (hR₀ : ReadsInts 32 (globOf s₀.mem) (secondArg q s₀) bs [x, y]) :
    LTriple stL (runBM (fnBody {} pairMod (Module.call {} pairMod) 0 pairMod.f0)
        (0, #[.ptr (.val (secondArg q s₀))]))
      (fun _ s _ r => SI s₀ q s ∧ ownStoredG m₀ 32 (secondArg q s₀) π .read 4 2 bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 (secondArg q s₀) π .read 4 2 bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hpol : ∀ s, SI s₀ q s → PolRead s ((secondArg q s₀).add ((4#64).toNat * 1)) 4 :=
    fun s h => polRead_of_passesPtr _ ((h.pass (by decide)).passesPtr (Ptr.add_tags _ _)
      (Ptr.add_blk _ _))
  have hroom : ∀ s, SI s₀ q s → IntsOK m₀ 32 (secondArg q s₀) 4 2 .read →
      Room s.mem (secondArg q s₀) ((4#64).toNat * 1) :=
    fun s h hok => h.room32 hK₀ hok (i := 1#64) (by decide)
  -- the load of element 1, at the pointer the walk computes (`%a + 4`)
  have hld := fun F QE D => ltripleL_loadInt32G_ownArr (m₀ := m₀) (π := π) (acc := .read) (L := 2)
    (bs := bs) (xs := [x, y]) (SI s₀ q) (fun _ h => h.kept hK₀) (fun _ h => h.readsInts hR₀) 1 F QE D
    (by simp) rfl
  simp only [Nat.one_mul, List.getD_cons_succ, List.getD_cons_zero] at hld
  refine (LTriple.runBM_total (secondCut s₀ m₀ q π bs) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [secondCut]
      specs [ltripleL_checkInstEffect_load_policed (Φ := SI s₀ q), hld,
        ltripleL_popFrame_kept s₀ (SI s₀ q) (fun _ h => h.inK)]
      using hpol, hroom, ReadInvG.top
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The state inside `second` at its entry**, from a caller state that lets a read through `q`
pass: inside the call, unchanged, and the read through the pointer the body received passing
(`ArgPassR.ofEntered`). -/
theorem second_enter (q : Ptr) (s₀ : St) (hc : s₀.CallerPasses q false) (hb : q.blk ≠ 0)
    (hroot : rootsNeeded {} pairMod.f0 {} [.ptr (.val q)] = true) :
    SI s₀ q (enterR {} 0 pairMod.f0 {} [.ptr (.val q)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 pairMod.f0 {} [.ptr (.val q)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} 0 pairMod.f0 {} [.ptr (.val q)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩, fun _ => ArgPassR.ofEntered he hc
    (fun _ h => List.mem_cons_of_mem _ h) rfl rfl (second_passesArg q hb s₀)⟩

/-- **`second` over the array's stored bytes**, total correctness, relative to its caller: from a
caller state `s₀` where `second` is not active and whose activations let a read through `q` pass
(`StG.CallerPasses q false`; `q` may carry roots), with the bytes `bs` stored from `q` owned at `π`
with the read guards of two `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as `[x, y]` (`ReadsInts`), the call returns `y`, gives the bytes
back and the caller its stack, blocks and bytes (`St.KeptR`); no run has UB or diverges. Any other
owned memory passes the call. -/
theorem second_local (q : Ptr) (π : Perm) (bs : List Byte) (x y : BitVec 32) (tys : List Ty)
    (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} pairMod ⟨.fn 0, [.ptr (.val q)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses q false ∧ GuardsKept m₀ s.mem ∧
        ReadsInts 32 (globOf s.mem) q bs [x, y]) ∧ ownStoredG m₀ 32 q π .read 4 2 bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 q π .read 4 2 bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn pairMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (secondArg q s₀))] ∧
        (SI s₀ q s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) q bs [x, y]) ∧
        ownStoredG m₀ 32 q π .read 4 2 bs r)
    ((ltripleL_enterFn {} pairMod 0 [.ptr (.val q)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (secondArg q s₀))] ∧
        SI s₀ q s ∧ GuardsKept m₀ s₀.mem ∧ ReadsInts 32 (globOf s₀.mem) q bs [x, y])
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 q π .read 4 2 bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : q.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} pairMod.f0 {} [.ptr (.val q)] = true := by root_simp [hb]
    refine (Spec.enterFnR pairMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [second_rootVals q hb s]
    · exact ⟨second_enter q s hc hb hroot, hK, hR⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun ⟨hK₀, hR₀⟩ => ?_
    exact ((second_body s₀ m₀ hK₀ q π bs x y hR₀).pre fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
      ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot q _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back q _ _ _ _), hr.2⟩

/-- **`second`'s contract from a caller whose activations may restrict** (total correctness): from
any caller state where `second` is not active, the caller's activations let a load through `q` pass
(`StG.CallerPasses`: an unattributed caller with an untagged `q`, or an `-O1` caller passing its own
parameter's pointer), and `q` points to `[x, y]`, the call returns `y` and gives the caller its
stack, blocks and contents back (`St.KeptR`). Derived from `second_local` with `Mem.Wf` at the
call and `NoArgFrag` of the array's bytes (an integer load of a fragment of a parameter-based
pointer is refused under `captures(none)`): the array as loads see it (`IntArr`) gives its stored
bytes, owned in full and read as `[x, y]`, with its read guards off the caller's own state. -/
theorem second_spec (q : Ptr) (_hb : q.blk ≠ 0) (x y : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses q false ∧
        IntArr s.mem 32 4 4 q [x, y] ∧ Own.NoArgFrag (Own.storedBytes s.mem q 8) ∧ s.mem.Wf⦄
      Module.call {} pairMod ⟨.fn 0, [.ptr (.val q)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s; ET⦄ := by
  llvm_from_native fun bs => second_local q Perm.full bs x y tys s₀.mem s₀
    using (show 0 < [x, y].length by simp)

/-- **`second` at a call site** (`spec_of_contract_rel_total`), without unfolding its body. -/
theorem second_call (q : Ptr) (hb : q.blk ≠ 0) (x y : BitVec 32) (tys : List Ty)
    (Q : Ret → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    ⦃(fun _ s _ => 0 ∉ s.active ∧ s.CallerPasses q false ∧ IntArr s.mem 32 4 4 q [x, y] ∧
        Own.NoArgFrag (Own.storedBytes s.mem q 8) ∧ s.mem.Wf) ⊓
      fun o s _ => ∀ s' h', St.KeptR s s' → Q (.ret (.int 32 (.val y))) o s' h'⦄
      Module.call {} pairMod ⟨.fn 0, [.ptr (.val q)], tys, {}⟩
    ⦃Q; (EU, DivPost.total)⦄ :=
  spec_of_contract_rel_total (fun s₀ => second_spec q hb x y tys s₀) Q EU

/-- **`total2` calling `sum` twice, `local_sum` calling `fill` then `sum`**: a callee that keeps
the stack and the kind of the pointer's block (`St.KeptR` here; `StG.CallerPasses.stackKept` takes
any `St.StackKept` and the kind) keeps what the next callee needs of the caller. -/
example (s s' s'' : St) (q : Ptr) (w : Bool) (h : s.CallerPasses q w) (h₁ : St.KeptR s s')
    (h₂ : St.KeptR s' s'') : s''.CallerPasses q w :=
  (h.stackKept h₁.toStackKept (h₁.kind q.blk)).keptR h₂

/-- **What `twice`'s block keeps** inside the call from `s₀`, `q` the pointer it received, `bs` the
array's stored bytes: inside the call with the caller's blocks and contents (`InCallKept`), the
caller condition of a read through `q` (`StG.CallerPasses`: what `second`'s contract asks, and
`twice`'s own load's verdict), the guards of the snapshot `m₀` (`GuardsKept`), the bytes read as
`[x, y]`. A call that keeps the state keeps it (`TI.keptR`). -/
structure TI (s₀ : St) (m₀ : Mem) (q : Ptr) (bs : List Byte) (x y : BitVec 32) (s : St) : Prop
    extends InCallKept 1 s₀ s where
  pass : s.CallerPasses q false
  kept : GuardsKept m₀ s.mem
  reads : ReadsInts 32 (globOf s.mem) q bs [x, y]

theorem TI.keptR {s₀ : St} {m₀ : Mem} {q : Ptr} {bs : List Byte} {x y : BitVec 32}
    (s s' : St) (h : TI s₀ m₀ q bs x y s) (hk : St.KeptR s s') : TI s₀ m₀ q bs x y s' :=
  ⟨h.toInCallKept.keptR hk, h.pass.keptR hk,
    h.kept.trans (.of_blocks (globOf_blocks_congr hk.blocks)),
    h.reads.congr (globOf_blocks_congr hk.blocks)⟩

/-- The cut map of `twice`'s one block: entered with the argument, `TI`, the stored bytes owned. -/
def twiceCut (s₀ : St) (m₀ : Mem) (q : Ptr) (π : Perm) (bs : List Byte) (x y : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val q)] ∧ TI s₀ m₀ q bs x y s ∧ ownArr q π bs r
  | _, _, _, _, _ => False

/-- **`twice`'s body inside the call from `s₀`**, over the stored bytes `bs` owned at `π` (their
read guards `hA`): the `tail call` of `second` through `second_local` kept at the call site
(`ltripleL_call_keep`), the load of element 0 (its check passed by `twice`'s own verdict on the
pointer, `TI.pass`), the `add nsw` (no poison: `hno`), the exit. It returns `x + y`, gives the bytes
back and the caller its state (`St.KeptR s₀`); no UB, no divergence. -/
theorem twice_body (s₀ : St) (h0 : 0 ∉ s₀.active) (m₀ : Mem) (q : Ptr) (π : Perm)
    (bs : List Byte) (x y : BitVec 32) (hno : x.saddOverflow y = false)
    (hA : IntsOK m₀ 32 q 4 2 .read) :
    LTriple stL (runBM (fnBody {} pairMod (Module.call {} pairMod) 1 pairMod.f1)
        (0, #[.ptr (.val q)]))
      (fun _ s _ r => TI s₀ m₀ q bs x y s ∧ ownArr q π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (x + y))) ∧ St.KeptR s₀ s) ∧ ownArr q π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hcall := fun tys G QE => ltripleL_call_keep (Φ := TI s₀ m₀ q bs x y)
    (fun s h => ⟨by rw [h.inCall.active_eq]; simpa using h0, h.pass, h.kept, h.reads⟩) TI.keptR
    (fun s₁ => (second_local q π bs x y tys m₀ s₁).conseq (fun _ _ _ _ ⟨ha, hr⟩ => ⟨ha, hA, hr⟩)
      (fun _ _ _ _ _ ⟨hv, _, hr⟩ => ⟨hv, hr⟩) (fun _ _ _ _ h => h)) G QE
  -- under the file's concrete `Who`, the walk sees the call as `callBig (sem {} pairMod)`
  unfold Module.call at hcall
  have hptr : ∀ s, TI s₀ m₀ q bs x y s → PtrArgsOK s.mem [{ noundef := true }] q := by
    intro s h
    obtain ⟨-, k, hk, -⟩ := h.kept.room hA.1
    exact ptrArgsOK_of_meta (by simp [hk])
  have hpol : ∀ s, TI s₀ m₀ q bs x y s → PolRead s q 4 :=
    fun s h => polRead_of_passesPtr _ h.pass.2.2
  -- the load of element 0, at `%a` itself
  have hld := fun F QE D => ltripleL_loadInt32G_ownArr (m₀ := m₀) (π := π) (acc := .read) (L := 2)
    (bs := bs) (xs := [x, y]) (TI s₀ m₀ q bs x y) (fun _ h => h.kept) (fun _ h => h.reads) 0 F QE D
    (by simp) rfl
  simp only [Nat.zero_mul, Ptr.add_zero, List.getD_cons_zero] at hld
  have htop : ∀ s, TI s₀ m₀ q bs x y s → TopFrameEmpty s.mem := fun _ h => h.frame
  refine (LTriple.runBM_total (twiceCut s₀ m₀ q π bs x y) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_)
    _).pre fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [twiceCut, hno]
      specs [hcall, ltripleL_checkInstEffect_load_policed (Φ := TI s₀ m₀ q bs x y), hld,
        ltripleL_popFrame_kept s₀ (TI s₀ m₀ q bs x y) (fun _ h => h.toInCallKept)]
      using htop, hptr, hpol
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The activations `bindRoots` prunes the argument's roots over, entering `twice` from `s₀`. -/
abbrev twiceActs (s₀ : St) : List Act :=
  (pairMod.f1.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `twice`'s body receives for the caller's `q`: its roots pruned, under the new root
`arg s₀.nextAct 0 none`. -/
abbrev twiceArg (q : Ptr) (s₀ : St) : Ptr :=
  { q.pruneRoots (twiceActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (q.pruneRoots (twiceActs s₀)).tags }

/-- The argument `twice`'s body receives. -/
theorem twice_rootVals (q : Ptr) (hb : q.blk ≠ 0) (s₀ : St) :
    rootVals {} pairMod.f1 {} [.ptr (.val q)] s₀ = [.ptr (.val (twiceArg q s₀))] := by
  simp [rootVals, argPairs, rootArgs, needsRoot, hb, FnAttrs.meet_default, Captures.keep,
    twiceActs]

/-- `twice`'s activation lets a load through its parameter pass. -/
theorem twice_passesArg (q : Ptr) (hb : q.blk ≠ 0) (s₀ : St) :
    (rootAct {} pairMod.f1 {} [.ptr (.val q)] s₀).passesArg 0 false = true := by
  root_simp [hb]

/-- **The state inside `twice` at its entry**, from a caller state that lets a read through `q`
pass: inside the call, unchanged, `twice`'s state a restricting caller of `second`
(`StG.CallerPasses.ofEntered`), the guards and the reading carried. -/
theorem twice_enter (q : Ptr) (m₀ : Mem) (bs : List Byte) (x y : BitVec 32) (s₀ : St)
    (hc : s₀.CallerPasses q false) (hK : GuardsKept m₀ s₀.mem)
    (hR : ReadsInts 32 (globOf s₀.mem) q bs [x, y]) (hb : q.blk ≠ 0)
    (hroot : rootsNeeded {} pairMod.f1 {} [.ptr (.val q)] = true) :
    TI s₀ m₀ (twiceArg q s₀) bs x y (enterR {} 1 pairMod.f1 {} [.ptr (.val q)] s₀).2 := by
  have he := EnteredR.enter (f := 1) s₀ hroot
  have hm : (enterR {} 1 pairMod.f1 {} [.ptr (.val q)] s₀).2.mem.blocks = s₀.mem.blocks := by
    rw [enterR_mem]; rfl
  have hct : (enterR {} 1 pairMod.f1 {} [.ptr (.val q)] s₀).2.mem.contents = s₀.mem.contents := by
    rw [enterR_mem]; rfl
  exact ⟨⟨he.inCall, he.frame, hm, hct⟩,
    StG.CallerPasses.ofEntered he hc (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (twice_passesArg q hb s₀),
    hK.trans (.of_blocks (globOf_blocks_congr hm)), hR.congr (globOf_blocks_congr hm)⟩

/-- **`twice` over the array's stored bytes**, total correctness, relative to its caller: from a
caller state `s₀` where neither function is active and whose activations let a read through `q`
pass (`StG.CallerPasses q false`; `q` may carry roots), with the bytes `bs` stored from `q` owned at
`π` with the read guards of two `int`s (`ownStoredG`, read off a snapshot `m₀` whose guards the
caller's state keeps) and read as `[x, y]` (`ReadsInts`; `x + y` not overflowing), the call returns
`x + y`, gives the bytes back and the caller its stack, blocks and bytes (`St.KeptR`); no run has UB
or diverges. Any other owned memory passes the call. Proved with `second`'s contract at its call
site, without unfolding `second`. -/
theorem twice_local (q : Ptr) (π : Perm) (bs : List Byte) (x y : BitVec 32)
    (hno : x.saddOverflow y = false) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call {} pairMod ⟨.fn 1, [.ptr (.val q)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.CallerPasses q false ∧
        GuardsKept m₀ s.mem ∧ ReadsInts 32 (globOf s.mem) q bs [x, y]) ∧
        ownStoredG m₀ 32 q π .read 4 2 bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val (x + y))) ∧ St.KeptR s₀ s) ∧
        ownStoredG m₀ 32 q π .read 4 2 bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  by_cases h0 : 0 ∈ s₀.active
  · exact LTriple.of_false fun _ s _ _ ⟨⟨hs, h0', _⟩, _⟩ => by subst hs; exact h0' h0
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn pairMod.get_f1 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (twiceArg q s₀))] ∧ TI s₀ m₀ (twiceArg q s₀) bs x y s ∧
        ownStoredG m₀ 32 q π .read 4 2 bs r)
    ((ltripleL_enterFn {} pairMod 1 [.ptr (.val q)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (twiceArg q s₀))] ∧
        TI s₀ m₀ (twiceArg q s₀) bs x y s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownStoredG m₀ 32 q π .read 4 2 bs)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, _, h1, hc, hK, hR⟩ => ?_⟩
    subst hs
    have hRm := hK.room hA.1
    have hb : q.blk ≠ 0 := hRm.1
    have hroot : rootsNeeded {} pairMod.f1 {} [.ptr (.val q)] = true := by root_simp [hb]
    refine (Spec.enterFnR pairMod.get_f1 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem h1, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hRm.blk_isSome rfl rfl rfl rfl)) (.nil _ _), trivial, ?_,
        twice_enter q m₀ bs x y s hc hK hR hb hroot⟩
    rw [enterR_of_rooted s hroot]
    simp only [twice_rootVals q hb s]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact (twice_body s₀ h0 m₀ (twiceArg q s₀) π bs x y hno
        (hA.retag rfl rfl (Ptr.masksKept_argRoot q _ _ _ _))).conseq
      (fun _ _ _ _ ⟨hI, _, hr⟩ => ⟨hI, hr⟩) (fun _ _ _ _ _ ⟨hv, hr⟩ => ⟨hv, hA, hr⟩)
      (fun _ _ _ _ h => h)

/-- **`twice`'s contract from an unattributed caller** (total correctness): from any caller state
where neither function is active, whose activations restrict no unbased access, with fresh ids, and
where the untagged `q` points to `[x, y]` (`x + y` not overflowing), the call returns `x + y` and
gives the caller its stack, blocks and contents back. Derived from `twice_local` with `Mem.Wf` at
the call and `NoArgFrag` of the array's bytes (as `second_spec`), the caller condition from
`StG.CallerPasses.of_untaggedFree`. -/
theorem twice_spec (q : Ptr) (_hb : q.blk ≠ 0) (hq : q.tags = []) (x y : BitVec 32)
    (hno : x.saddOverflow y = false) (tys : List Ty) (s₀ : St)
    (hen : s₀.errnoAt q.blk = false) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.untaggedFree = true ∧
        s.IdsBelow ∧ IntArr s.mem 32 4 4 q [x, y] ∧ Own.NoArgFrag (Own.storedBytes s.mem q 8) ∧
        s.mem.Wf⦄
      Module.call {} pairMod ⟨.fn 1, [.ptr (.val q)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret (.int 32 (.val (x + y))) ∧ St.KeptR s₀ s; ET⦄ := by
  refine ⟨fun o s h ⟨hs, h0, h1, hu, hids, harr, hf, hW⟩ => ?_⟩
  have T : ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ 1 ∉ s.active ∧ s.CallerPasses q false ∧
        IntArr s.mem 32 4 4 q [x, y] ∧ Own.NoArgFrag (Own.storedBytes s.mem q 8) ∧ s.mem.Wf⦄
      Module.call {} pairMod ⟨.fn 1, [.ptr (.val q)], tys, {}⟩
      ⦃fun r _ s _ => r = .ret (.int 32 (.val (x + y))) ∧ St.KeptR s₀ s; ET⦄ := by
    llvm_from_native fun bs => twice_local q Perm.full bs x y hno tys s₀.mem s₀
      using (show 0 < [x, y].length by simp)
  exact T.le_wp o s h ⟨hs, h0, h1, .of_untaggedFree hu hids hq false (by subst hs; exact hen), harr,
    hf, hW⟩

/-! ### The contracts at a concrete state

`second_local` and `twice_local` apply (`Applies`) at a concrete caller state: one global block
holding `[5, 7]`, aligned to 4, no activation (every caller check passes,
`StG.CallerPasses.of_untaggedFree`), the stored bytes owned with their read guards and read as
`[5, 7]`, all decided on the concrete memory. The entries give the bodies' invariants (`SI`, `TI`),
with which the body contracts apply at the entered states (`second_body_applies`,
`twice_body_applies`), and the originals' preconditions with `Mem.Wf` and `NoArgFrag` hold there. -/

/-- One global block holding the `int`s `[5, 7]`, aligned to 4. -/
def pairMem : Mem := globalsMem [.ints 32 [5, 7] 4]

/-- Its start, untagged. -/
def pa : Ptr := gptr 0

/-- The caller's state: the block, no activation. -/
def sP : St := { mem := pairMem }

theorem sP_ids : sP.IdsBelow := StG.IdsBelow.of_acts_nil rfl Nat.one_pos

theorem second_local_applies :
    Applies (second_local pa Perm.full (intBytes 32 [5, 7]) 5 7 [] pairMem sP) sP := by
  concrete_applies using GuardsKept.refl pairMem

theorem twice_local_applies :
    Applies (twice_local pa Perm.full (intBytes 32 [5, 7]) 5 7 (by decide) [] pairMem sP) sP := by
  concrete_applies using GuardsKept.refl pairMem

/-- `second`'s invariant at the concrete entry. -/
example : SI sP pa (enterR {} 0 pairMod.f0 {} [.ptr (.val pa)] sP).2 :=
  second_enter pa sP (.of_untaggedFree rfl sP_ids rfl false) (by decide)
    (by root_simp [show pa.blk ≠ 0 by decide])

/-- `twice`'s invariant at the concrete entry. -/
example : TI sP pairMem (twiceArg pa sP) (intBytes 32 [5, 7]) 5 7
    (enterR {} 1 pairMod.f1 {} [.ptr (.val pa)] sP).2 :=
  twice_enter pa pairMem _ 5 7 sP (.of_untaggedFree rfl sP_ids rfl false) (.refl _)
    (by decide +kernel) (by decide) (by root_simp [show pa.blk ≠ 0 by decide])


/-- The memory inside a call from `sP`: a frame pushed on `pairMem`, invariant. -/
theorem pairMem_push_wf (f : FnId) : (pushMem {} f pairMem).Wf :=
  Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial)

/-- **`second_body`'s precondition at `second`'s concrete entry** (`Applies`): its invariant from
the entry (`second_enter`), the stored bytes of `[5, 7]` owned with their read guards, by
evaluation. -/
theorem second_body_applies :
    Applies (second_body sP pairMem (.refl _) pa Perm.full (intBytes 32 [5, 7]) 5 7
      (readsInts_intBytes (by decide) _ _ _ (by decide)))
      (enterR {} 0 pairMod.f0 {} [.ptr (.val pa)] sP).2 := fun _ _ => by
  show Mem.Wf (enterR {} 0 pairMod.f0 {} [.ptr (.val pa)] sP).2.mem ∧ own _
    (enterR {} 0 pairMod.f0 {} [.ptr (.val pa)] sP).2.mem
  rw [enterR_mem]
  exact ⟨pairMem_push_wf 0, own_mono (fun _ h => ⟨second_enter pa sP
    (.of_untaggedFree rfl sP_ids rfl false) (by decide) (by root_simp [show pa.blk ≠ 0 by decide]),
    by decide +kernel, h⟩) (own_ownArr_of_holds (by decide +kernel))⟩

/-- **`twice_body`'s precondition at `twice`'s concrete entry** (`Applies`): its invariant from
the entry (`twice_enter`), the stored bytes of `[5, 7]` owned, by evaluation. -/
theorem twice_body_applies :
    Applies (twice_body sP List.not_mem_nil pairMem (twiceArg pa sP) Perm.full
      (intBytes 32 [5, 7]) 5 7 (by decide) (by decide +kernel))
      (enterR {} 1 pairMod.f1 {} [.ptr (.val pa)] sP).2 := fun _ _ => by
  show Mem.Wf (enterR {} 1 pairMod.f1 {} [.ptr (.val pa)] sP).2.mem ∧ own _
    (enterR {} 1 pairMod.f1 {} [.ptr (.val pa)] sP).2.mem
  rw [enterR_mem]
  exact ⟨pairMem_push_wf 1, own_mono (fun _ h => ⟨twice_enter pa pairMem _ 5 7 sP
    (.of_untaggedFree rfl sP_ids rfl false) (.refl _) (by decide +kernel) (by decide)
    (by root_simp [show pa.blk ≠ 0 by decide]), h⟩) (own_ownArr_of_holds (by decide +kernel))⟩

/-- `second_spec`'s precondition (the original's, with `Mem.Wf` and `NoArgFrag`) at `sP`. -/
example : sP = sP ∧ 0 ∉ sP.active ∧ sP.CallerPasses pa false ∧ IntArr sP.mem 32 4 4 pa [5, 7] ∧
    Own.NoArgFrag (Own.storedBytes sP.mem pa 8) ∧ sP.mem.Wf :=
  ⟨rfl, List.not_mem_nil, .of_untaggedFree rfl sP_ids rfl false, by decide +kernel,
    by decide +kernel, globalsMem_wf _ _⟩

/-- `twice_spec`'s precondition (the original's, with `Mem.Wf` and `NoArgFrag`) at `sP`. -/
example : sP = sP ∧ 0 ∉ sP.active ∧ 1 ∉ sP.active ∧ sP.untaggedFree = true ∧ sP.IdsBelow ∧
    IntArr sP.mem 32 4 4 pa [5, 7] ∧ Own.NoArgFrag (Own.storedBytes sP.mem pa 8) ∧ sP.mem.Wf :=
  ⟨rfl, List.not_mem_nil, List.not_mem_nil, rfl, sP_ids, by decide +kernel, by decide +kernel,
    globalsMem_wf _ _⟩

/-! ## An `initializes` out-parameter's setter under an `-O1` caller: `mkpt`

`mkpt` and `use_pt` are Clang's default `-O1` output (as above) of

```c
struct pt { int x; int y; };
__attribute__((noinline)) void mkpt(struct pt *p, int a, int b) { p->x = a; p->y = b; }
int use_pt(int a, int b) { struct pt q; mkpt(&q, a, b); return q.x + q.y; }
```

`mkpt`'s `%p` is `writeonly captures(none) initializes((0, 8))` under `memory(argmem: write)`;
`use_pt`, `memory(none)`, passes its own `alloca` after `llvm.lifetime.start`, so `%q` holds no
byte (docs: readings of LangRef, "Uninitialised memory reads as poison"; memory,
"llvm.lifetime.start and llvm.lifetime.end"). The native contract (`mk_local`) owns the destination
whatever it holds (`ownOutG`), takes any caller that lets the write through `p` pass
(`StG.CallerPasses p true`: `use_pt`'s own `alloca` by `StG.CallerPasses.stack`, an `-O1` caller's
own parameter by `StG.CallerPasses.ofEntered`), and frames everything else. `llvm_lvcgen` walks the
block: each store's check marks its bytes in the parameter's shadow (`OutInv.polW`, one
`ltripleL_checkStore_polTo` per store), each store fills its cells (`ltripleL_store_ownOutAt`), and
the return writes nothing because the stores marked `[0, 8)` (`ltripleL_finalizeInit_kept`). The
original statements (`mk_rel`, `mk_call`) follow with `Mem.Wf` added (`triple_of_out32`). -/

ll_def mkMod "; ModuleID = 'p1_init.c'
source_filename = \"p1_init.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

%struct.pt = type { i32, i32 }

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable
define dso_local void @mkpt(ptr nofree noundef writeonly captures(none) initializes((0, 8)) %p, i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  store i32 %a, ptr %p, align 4, !tbaa !9
  %y = getelementptr inbounds nuw i8, ptr %p, i64 4
  store i32 %b, ptr %y, align 4, !tbaa !11
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @use_pt(i32 noundef %a, i32 noundef %b) local_unnamed_addr #1 {
entry:
  %q = alloca %struct.pt, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %q) #3
  call void @mkpt(ptr noundef nonnull %q, i32 noundef %a, i32 noundef %b)
  %0 = load i32, ptr %q, align 4, !tbaa !9
  %y = getelementptr inbounds nuw i8, ptr %q, i64 4
  %1 = load i32, ptr %y, align 4, !tbaa !11
  %add = add nsw i32 %1, %0
  call void @llvm.lifetime.end.p0(ptr nonnull %q) #3
  ret i32 %add
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nounwind }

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
!9 = !{!10, !6, i64 0}
!10 = !{!\"pt\", !6, i64 0, !6, i64 4}
!11 = !{!10, !6, i64 4}
"

#guard mkMod.f0.paramAttrs.map (·.initializes) == [[(0, 8)], [], []]
#guard mkMod.f0.attrs.mem.argmem == .write && mkMod.f0.attrs.mem.other == .none
#guard mkMod.f1.attrs.mem.argmem == .none && mkMod.f1.attrs.mem.other == .none

/-- The activations `bindRoots` prunes the argument's roots over, entering `mkpt` from `s₀`. -/
abbrev mkActs (s₀ : St) : List Act := (mkMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `mkpt`'s body receives for the caller's `p`. -/
abbrev mkArg (p : Ptr) (s₀ : St) : Ptr :=
  { p.pruneRoots (mkActs s₀) with
    tags := .arg s₀.nextAct 0 .none :: (p.pruneRoots (mkActs s₀)).tags }

theorem mk_rootVals (p : Ptr) (hb : p.blk ≠ 0) (x y : BitVec 32) (s₀ : St) :
    rootVals {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] s₀ =
      [.ptr (.val (mkArg p s₀)), .int 32 (.val x), .int 32 (.val y)] := by
  root_simp [hb, mkActs]

/-- The bytes `mkpt`'s contract writes. -/
def mkW (p : Ptr) : WSet := [(p.blk, p.off.toNat, 8)]

/-- **The state inside `mkpt`** from `s₀`, `p` the pointer it received: inside the call with the
caller's blocks kept, `%p` an out-parameter whose range `[p, p + 8)` has the bytes `iv` marked
(`OutInv`). -/
abbrev MI (s₀ : St) (p : Ptr) (iv : List (Nat × Nat)) : St → Prop :=
  OutInv 0 s₀ 0 p [(p.off.toNat, 8)] iv

/-- The marks after the first store (`p->x`). -/
abbrev mkM1 (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, p.off.toNat + 4)]

/-- `p->y`'s pointer, `%y`, as the `getelementptr` computes it. -/
abbrev py (p : Ptr) : Ptr := p.add ((4#64).toNat * 1)

theorem py_off (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) : (py p).off.toNat = p.off.toNat + 4 :=
  Ptr.add_off_toNat p (by simp; omega)

/-- The marks after the second store (`p->y`, through `%y`). -/
abbrev mkM2 (p : Ptr) : List (Nat × Nat) :=
  [((py p).off.toNat, (py p).off.toNat + 4), (p.off.toNat, p.off.toNat + 4)]

/-- The cut map: the single block, entered with the arguments, nothing marked, the destination
owned whatever it holds (`f`) with its write guards (`ownOutG`). -/
def mkCut (s₀ : St) (m₀ : Mem) (p : Ptr) (x y : BitVec 32) (f : BlockId × Nat → Option Byte) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, r => ρ = #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] ∧
      MI s₀ p [] s ∧ ownOutG m₀ 32 p 4 2 f r
  | _, _, _, _, _ => False

/-- The two stores mark `[p, p + 8)`: the return writes nothing. -/
theorem mkM2_covers (p : Ptr) (hnw : p.off.toNat + 8 < 2 ^ 63) :
    ∀ r ∈ [(p.off.toNat, 8)], r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (mkM2 p) = true := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  have ho := py_off p hnw
  exact ⟨by simp; omega, fun y h1 h2 => by simp [ivMem, ho]; omega⟩

-- The stored pointers `p` and `p + 4` are told apart by their form: `Ptr.add` is not unfolded,
-- so that the specification of one store fails at once on the other.
attribute [local irreducible] Ptr.add in
/-- **`mkpt`'s body over owned memory**, called from `s₀` with `p` the pointer it received: from
the state inside the call with nothing marked, and the destination owned whatever it holds with
its write guards (read off a snapshot `m₀` the caller keeps), the two stores mark `[p, p + 8)` and
fill it with `[x, y]`, the return writes nothing, and the caller gets its stack and blocks' records
back (`KeptG`); no UB, no divergence. -/
theorem mk_body (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody {} mkMod (Module.call {} mkMod) 0 mkMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => MI s₀ p [] s ∧ ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  have ho := py_off p hnw
  have hpol1 : ∀ s, MI s₀ p [] s → PolPass (MI s₀ p (mkM1 p)) s p 4 true :=
    fun _ h => h.polW (q := p) (by simp) hb₀ rfl rfl 4
  have hpol2 : ∀ s, MI s₀ p (mkM1 p) s → PolPass (MI s₀ p (mkM2 p)) s (py p) 4 true :=
    fun _ h => h.polW (q := py p) (by simp) hb₀ (Ptr.add_tags p _) (Ptr.add_blk p _) 4
  have hroom : ∀ s, MI s₀ p (mkM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      Room s.mem p ((4#64).toNat * 1) := fun s h hok =>
    (hK₀.trans h.kept).room (hok.room (by decide))
  have hG1 : ∀ s, MI s₀ p (mkM1 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) p (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept (hK₀.trans h.kept)).2 0 (by decide)
    rwa [Nat.zero_mul, Ptr.add_zero] at this
  have hG2 : ∀ s, MI s₀ p (mkM2 p) s → IntsOK m₀ 32 p 4 2 .write →
      AccessOK (glob (stL.get s)) (py p) (Ty.int 32).storeSize 4 .write := fun s h hok => by
    have := (hok.kept (hK₀.trans h.kept)).2 1 (by decide)
    exact this
  refine (LTriple.runBM_total (mkCut s₀ m₀ p x y f) (fun _ => 0)
    (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ IntsOK m₀ 32 p 4 2 .write ∧
      ownOut p (2 * (Ty.int 32).storeSize)
        (storeCells (py p) (.int 32) (.int 32 (.val y))
          (storeCells p (.int 32) (.int 32 (.val x)) f)) r)
    (fun ⟨l, ρ⟩ => ?_) _).conseq
    (fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩)
    (fun _ _ _ _ _ ⟨hv, hok, hr⟩ => ⟨hv, hok, by
      rw [show 2 * (Ty.int 32).storeSize = (intBytes 32 [x, y]).length by simp [length_intBytes],
        ownOut_eq_ownArr (storeCells_i32_pair p hnw x y f)] at hr
      exact hr⟩) (fun _ _ _ _ h => h)
  match l with
  | 0 =>
    llvm_lvcgen [mkCut]
      specs [ltripleL_checkStore_polTo (lvl := 0) (Φ := MI s₀ p []) (Ψ := MI s₀ p (mkM1 p)),
        ltripleL_checkStore_polTo (lvl := 4) (Φ := MI s₀ p (mkM1 p)) (Ψ := MI s₀ p (mkM2 p)),
        ltripleL_store_ownOutAt (m₀ := m₀) (r := p) rfl (MI s₀ p (mkM1 p)) hG1
          (OutInv.keep 0 s₀ 0 p _ (mkM1 p)),
        ltripleL_store_ownOutAt (m₀ := m₀) (r := py p) rfl (MI s₀ p (mkM2 p)) hG2
          (OutInv.keep 0 s₀ 0 p _ (mkM2 p)),
        ltripleL_finalizeInit_kept 0 (MI s₀ p (mkM2 p)) (fun _ h => h.finalizeQuiet (mkM2_covers p hnw)),
        ltripleL_popFrame_keptG s₀ (MI s₀ p (mkM2 p)) (fun _ h => h.inG)]
      using hpol1, hpol2, hroom, OutInv.top
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The entered activation's shadow of `%p`, as `ArgMarked` takes it: on `p`'s block, the range
`[off, off + 8)`, nothing marked. -/
theorem mk_shadow_params (p : Ptr) (hb : p.blk ≠ 0) (x y : BitVec 32) (s₀ : St) :
    ∀ pr ∈ (rootAct {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] s₀).params,
      pr.idx = 0 → pr.blk = p.blk ∧ pr.inits = [(p.off.toNat, 8)] ∧ pr.marked = [] := by
  root_simp [hb, p.off.isLt]

/-- **The state inside `mkpt` at its entry**, from a caller state that lets a write through `p`
pass. -/
theorem mk_enter (p : Ptr) (x y : BitVec 32) (s₀ : St) (hb : p.blk ≠ 0)
    (hc : s₀.CallerPasses p true)
    (hroot : rootsNeeded {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] = true) :
    MI s₀ (mkArg p s₀) []
      (enterR {} 0 mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] s₀).2 := by
  have he := EnteredR.enter (f := 0) s₀ hroot
  have hm : (enterR {} 0 mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)]
      s₀).2.mem.blocks = s₀.mem.blocks := by rw [enterR_mem]; rfl
  have hacts : ∀ c ∈ s₀.acts, c ∈ mkActs s₀ := fun c hc => List.mem_cons_of_mem _ hc
  obtain ⟨hs, -, -, -⟩ := he.fresh hc.1
  refine ⟨InCallG.enter he hm,
    ArgMarked.ofArgMark (ArgMark.ofEntered he hc hacts rfl rfl (by root_simp [hb])) ?_⟩
  rw [hs]
  intro a' ha' pr hpr hi
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
  subst ha'
  exact mk_shadow_params p hb x y s₀ pr hpr hi

/-- **`mkpt` over owned memory, relative to its caller**: from a caller state where it is not
active and whose activations let a write through `p` pass (`StG.CallerPasses`), with the
destination's 8 bytes owned whatever they hold (`f`) with the write guards of its two `int`s, read
off a snapshot `m₀` the caller's state keeps (`ownOutG`), the call stores `x, y` there and gives
the caller its stack and blocks' records back (`KeptG`); no UB, no divergence. Any other owned
memory passes the call: it writes only the destination. -/
theorem mk_local (p : Ptr) (x y : BitVec 32) (tys : List Ty) (m₀ : Mem)
    (f : BlockId × Nat → Option Byte) (s₀ : St) :
    LTriple stL
      (Module.call {} mkMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p true ∧ GuardsKept m₀ s.mem) ∧
        ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  obtain ⟨⟨hb, -, -, -, hlt⟩, -⟩ := id hA
  have hnw : p.off.toNat + 8 < 2 ^ 63 := by simp at hlt; omega
  refine ltripleL_call_fn mkMod.get_f0 _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (mkArg p s₀)), .int 32 (.val x), .int 32 (.val y)] ∧
        (MI s₀ (mkArg p s₀) [] s ∧ GuardsKept m₀ s₀.mem) ∧ ownOutG m₀ 32 p 4 2 f r)
    ((ltripleL_enterFn {} mkMod 0 [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (mkArg p s₀)), .int 32 (.val x), .int 32 (.val y)] ∧
        MI s₀ (mkArg p s₀) [] s ∧ GuardsKept m₀ s₀.mem)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_ (ownOutG m₀ 32 p 4 2 f)).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, hc, hK⟩ => ?_⟩
    subst hs
    have hR := hK.room hA.1
    have hroot : rootsNeeded {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] =
        true := by root_simp [hb]
    refine (Spec.enterFnR mkMod.get_f0 rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (Or.inl rfl)
          (.cons (Or.inl rfl) (.nil _ _))), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [mk_rootVals p hb x y s]
    · exact ⟨mk_enter p x y s hb hc hroot, hK⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hK₀ => ?_
    exact ((mk_body s₀ m₀ hK₀ (mkArg p s₀) (hK₀.room hA.1).blk_isSome hnw x y f).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ =>
        ⟨hI, hr.1.retag rfl rfl (Ptr.masksKept_argRoot p _ _ _ _), hr.2⟩).post
      fun _ _ _ _ _ ⟨hv, hr⟩ =>
        ⟨hv, hr.1.retag rfl rfl (Ptr.masksKept_argRoot_back p _ _ _ _), hr.2⟩

/-- **`mkpt`'s contract, relative to its caller, from any caller that lets a write through `p`
pass** (`StG.CallerPasses p true`), into memory whatever it holds (`IntArrU`: a fresh `alloca`
after `llvm.lifetime.start` included): the call stores `x, y` at `p` and writes nothing else
(`St.WritesOnlyR (mkW p)`: the `initializes` return writes nothing, its range being marked).
Derived from `mk_local` with `Mem.Wf` at the call (`triple_of_out32`). -/
theorem mk_rel (p : Ptr) (x y : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p true ∧ IntArrU s.mem 32 4 4 p 2 ∧
      s.mem.Wf⦄
      Module.call {} mkMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (mkW p) s₀ s ∧
      IntArr s.mem 32 4 4 p [x, y]; ET⦄ :=
  triple_of_out32 (P := fun s => s = s₀ ∧ 0 ∉ s.active ∧ s.CallerPasses p true) (ys := [x, y]) s₀
    (fun f => (mk_local p x y tys s₀.mem f s₀).pre
      fun _ _ _ _ ⟨⟨hs, hna, hc⟩, hr⟩ => ⟨⟨hs, hna, hc, hs ▸ GuardsKept.refl _⟩, hr⟩)
    (by decide)
    ⟨fun _ s _ ⟨hs, hna, hc, hU, hwf⟩ => ⟨hs, ⟨hs, hna, hc⟩, hU, hwf⟩,
      fun _ _ _ _ hv hW hA => ⟨hv, hW, hA.1⟩⟩

/-- **`mkpt` at a call site** (`spec_of_contract_writesR_total`): the caller keeps its facts
outside `mkW p` by the frame lemmas (`IntArr.writesOnly`), its `StG.CallerPasses` by
`StG.CallerPasses.writesOnlyR`. -/
theorem mk_call (p : Ptr) (x y : BitVec 32) (tys : List Ty) (Q : Ret → SemM.Assn St Event)
    (EU : Outcome → St → List Event → Prop) :
    ⦃(fun _ s _ => 0 ∉ s.active ∧ s.CallerPasses p true ∧ IntArrU s.mem 32 4 4 p 2 ∧
        s.mem.Wf) ⊓
      fun o s _ => ∀ s' h', St.WritesOnlyR (mkW p) s s' → IntArr s'.mem 32 4 4 p [x, y] →
        Q (.ret .unit) o s' h'⦄
      Module.call {} mkMod ⟨.fn 0, [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)], tys, {}⟩
    ⦃Q; (EU, DivPost.total)⦄ :=
  spec_of_contract_writesR_total (fun s₀ => mk_rel p x y tys s₀) Q EU

/-- **`use_pt`'s own `alloca` meets `mkpt`'s caller condition**: a stack block made while its
activation (`memory(none)`) runs is exempt (`StG.CallerPasses.stack`, `Act.passesStack`). -/
example (s : St) (q : Ptr) (hids : s.IdsBelow) (hq : q.tags = []) (k : BlockMeta)
    (hk : s.mem.meta? q.blk = some k) (hst : k.kind = .stack) (rest : List Act)
    (hs : s.acts = (mkMod.f1.attrs.meet {}).act q.blk :: rest)
    (hr : rest.all (Act.passesStack q.blk) = true) (hen : s.errnoAt q.blk = false) :
    s.CallerPasses q true :=
  .stack hids hq hk hst (by rw [hs, List.all_cons, hr, Bool.and_true]; simp [Act.passesStack,
    FnAttrs.act]) true

/-! ## `StG.CallerPasses` of a `memory(read)` caller passing a mutable global (`gsum`)

`gsum` (`int g_arr[4]; int gsum(void) { return sum(g_arr, 4); }`), at `-O1` `memory(read,
argmem: none)`, passes `@g_arr`, a mutable global: neither its `alloca` nor a constant. Its
activation lets a read of other memory pass by its right (`Act.passesNone`), which
`StG.CallerPasses.untagged` takes. -/

/-- `gsum`'s activation (`memory(read, argmem: none)`, no parameter). -/
def gsumAct (mark id : Nat) : Act :=
  { ({ mem := { argmem := .none, other := .read } } : FnAttrs).act mark with id := id }

#guard (gsumAct 3 1).passesNone false
#guard !(gsumAct 3 1).passesNone true
#guard !(gsumAct 3 1).lax

example (s : St) (q : Ptr) (hids : s.IdsBelow) (hq : q.tags = []) (hs : s.acts = [gsumAct 3 1])
    (hen : s.errnoAt q.blk = false) : s.CallerPasses q false :=
  .untagged hids hq (by rw [hs]; rfl)

end LLVM2Lean.Tests.IR.Logic.Nested

import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own.Store
import LLVM2Lean.IR.Own.Pop

/-!
# A typed store, native over owned memory

`set` stores its `i32` argument through its pointer argument and returns. Its body is proved as a
local triple through `stL` by `llvm_lvcgen`, with the store's specifications
(`IR/Own/Store.lean`): the effect check through the policy step
(`lspec_checkInstEffect_store`) and the typed store (`lspec_store`). Twice:

* on the fast path (`Fast`: no activation restricts an access, no pointer carries a root);
* off it (`Plain`): a pointer may carry a root (`tagged`), the activations restrict nothing and
  shadow nothing, and the stored pointer carries no root. This is the state a caller is in after a
  call whose callee made roots and returned (`bindRoots` sets `tagged`, nothing resets it): the
  check runs the policy (`checkAt`) and passes with the policy state unchanged (`pol_access_plain`).

The precondition owns the four stored bytes in full and the block's record; the postcondition
owns them holding `encode i32 x`. No hypothesis.

Two more writes, by their specifications applied: the landing pad's write of the adjusted pointer
into an exception header (`setField_adjusted`, `lspec_setField`), and the pop of a frame that owns
one block, an `alloca`'s (`pop_one`, `lspec_popFrame_own`): its record goes `dead`.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace BenchProofs.OwnTests.Store

ll_def setMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @set(ptr %p, i32 %x) {
entry:
  store i32 %x, ptr %p, align 4
  ret void
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

/-- The four stored bytes at `r`, owned in full with contents `f`, the block's record at `q`. -/
abbrev cells (r : Ptr) (f : BlockId × Nat → Option Byte) (q : Perm) : OwnP :=
  blockPt (cellsIn r.blk r.off.toNat 4) Perm.full f r.blk q .alive

section
variable [Who]

/-- The fast path, the store's guard, the innermost frame owning no block. -/
def Fast (r : Ptr) (s : St) : Prop :=
  s.accessFree = true ∧ AccessOK (glob (stL.get s)) r 4 4 .write ∧ TopFrameEmpty s.mem

/-- An activation that restricts nothing and shadows nothing. -/
def plainAct (a : Act) : Bool := a.mem == .readwrite && a.argmem == .readwrite && a.quiet

/-- Off the fast path: every activation plain, the stored pointer without roots, the guard, the
innermost frame owning no block, no `errno` object (`Addrs.errno`). -/
def Plain (r : Ptr) (s : St) : Prop :=
  s.acts.all plainAct = true ∧ r.tags = [] ∧ AccessOK (glob (stL.get s)) r 4 4 .write ∧
    TopFrameEmpty s.mem ∧ s.addrs.errno = none

/-- The cut map of `set` from a fact `Φ` on the state. -/
def cutL (Φ : St → Prop) (r : Ptr) (x : BitVec 32) (f : BlockId × Nat → Option Byte) (q : Perm)
    (F : OwnP) : Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, res => ρ = #[.ptr (.val r), .int 32 (.val x)] ∧ Φ s ∧ (cells r f q ∗ F) res
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem Fast.top {r : Ptr} {s : St} (h : Fast r s) : TopFrameEmpty s.mem := h.2.2
theorem Plain.top {r : Ptr} {s : St} (h : Plain r s) : TopFrameEmpty s.mem := h.2.2.2.1

/-- `Fast` is kept by a write that keeps the global part. -/
theorem Fast.keep (r : Ptr) (s : St) (m : Mem) (h : Fast r s) (hg : glob m = glob (stL.get s)) :
    Fast r (stL.set m s) := by
  obtain ⟨hf, ha, ht⟩ := h
  refine ⟨hf, ?_, ?_⟩
  · show AccessOK (glob m) r 4 4 .write
    rw [hg]; exact ha
  · exact topFrameEmpty_of_glob hg ht

/-- `Plain` is kept by a write that keeps the global part. -/
theorem Plain.keep (r : Ptr) (s : St) (m : Mem) (h : Plain r s) (hg : glob m = glob (stL.get s)) :
    Plain r (stL.set m s) := by
  obtain ⟨hp, hr, ha, ht, he⟩ := h
  refine ⟨hp, hr, ?_, ?_, he⟩
  · show AccessOK (glob m) r 4 4 .write
    rw [hg]; exact ha
  · exact topFrameEmpty_of_glob hg ht

/-- **Plain activations pass a write through a pointer without roots, the policy state
unchanged**, whatever `tagged` is, with no `errno` object (`PolSt.errno`). -/
theorem pol_access_plain {p : PolSt} (hp : p.acts.all plainAct = true) {r : Ptr} (hr : r.tags = [])
    (he : p.errno = none) (k? : Option Fixed) (n : Nat) :
    pol p k? (.access (.val r) n true) = .ok (p, []) := by
  show accessAt p k? (.val r) n true = _
  unfold accessAt
  split
  · rfl
  · have hq : p.acts.all (·.quiet) = true := List.all_eq_true.mpr fun a ha => by
      have := List.all_eq_true.mp hp a ha
      simp only [plainAct, Bool.and_eq_true] at this
      exact this.2
    cases k? with
    | none =>
      simp only [verdictAt, candsOf, rootSetsIn, hr, List.contains_nil, Bool.false_eq_true,
        ↓reduceIte, checkAtE, PolSt.errnoAt, he, Bool.false_and, checkAt, rootsForbid,
        List.findSome?_cons, List.findSome?_nil]
      rfl
    | some f =>
      have hf2 : (p.acts.any fun a => [([] : List Root)].any fun T =>
          a.forbids Mem.since (a.basedOn T) r.blk (recOf f) true) = false :=
        List.any_eq_false.mpr fun a ha => by
          have := List.all_eq_true.mp hp a ha
          simp only [plainAct, Bool.and_eq_true, beq_iff_eq] at this
          simp [Act.forbids, Act.right, this.1.1, this.1.2, Access.allows]
      simp only [verdictAt, candsOf, rootSetsIn, hr, List.contains_nil, Bool.false_eq_true,
        ↓reduceIte, checkAtE, PolSt.errnoAt, he, Bool.false_and, checkAt, rootsForbid,
        List.findSome?_cons, List.findSome?_nil]
      rw [hf2]
      simp only [Bool.false_eq_true, ↓reduceIte, hq]
      rfl

/-- `Plain` passes the check and stays. -/
theorem Plain.pass (r : Ptr) : ∀ s, Plain r s → ∃ p' d, pol (polA.get s)
    ((glob (stL.get s)).fixedOf r.blk) (.access (.val r) 4 true) = .ok (p', d) ∧
      Plain r (polA.set p' s) := fun s h =>
  ⟨polA.get s, [], pol_access_plain h.1 h.2.1 h.2.2.2.2 _ _, by rw [polA.set_get]; exact h⟩

/-- **`set` on the fast path**: the four bytes at `r` hold `x`, encoded; no UB. -/
theorem set_fast (r : Ptr) (x : BitVec 32) (f : BlockId × Nat → Option Byte) (q : Perm) (F : OwnP)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} setMod call 0 setMod.f0) (0, #[.ptr (.val r), .int 32 (.val x)]))
      (fun _ s _ res => Fast r s ∧ (cells r f q ∗ F) res)
      (fun v _ _ _ res => v = .ret .unit ∧
        (blockPt (cellsIn r.blk r.off.toNat 4) Perm.full
          (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2 - r.off.toNat]?) r.blk q .alive ∗ F)
          res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutL (Fast r) r x f q F) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL, cells] specs [lspec_checkInstEffect_store (Φ := Fast r) (r := r)
      (ρ := #[.ptr (.val r), .int 32 (.val x)]) (t := .int 32) (lvl := 0) rfl (pass_fast (fun _ h => h.1) r 4),
      lspec_store (t := .int 32) (r := r) (v := .int 32 (.val x)) rfl rfl q f (Fast r) (fun _ h => h.2.1) (Fast.keep r)]
      using Fast.top
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **`set` off the fast path** (a caller after a rooting call): the same, through the policy. -/
theorem set_plain (r : Ptr) (x : BitVec 32) (f : BlockId × Nat → Option Byte) (q : Perm)
    (F : OwnP) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} setMod call 0 setMod.f0) (0, #[.ptr (.val r), .int 32 (.val x)]))
      (fun _ s _ res => Plain r s ∧ (cells r f q ∗ F) res)
      (fun v _ _ _ res => v = .ret .unit ∧
        (blockPt (cellsIn r.blk r.off.toNat 4) Perm.full
          (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2 - r.off.toNat]?) r.blk q .alive ∗ F)
          res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_total (cutL (Plain r) r x f q F) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL, cells] specs [lspec_checkInstEffect_store (Φ := Plain r) (r := r)
      (ρ := #[.ptr (.val r), .int 32 (.val x)]) (t := .int 32) (lvl := 0) rfl (Plain.pass r),
      lspec_store (t := .int 32) (r := r) (v := .int 32 (.val x)) rfl rfl q f (Plain r) (fun _ h => h.2.2.1)
        (Plain.keep r)]
      using Plain.top
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- **The landing pad's header write**: the adjusted pointer `a` stored into the 8 bytes at
`adjOff` of the exception block `p`, owned in full, under any fact `Φ` that gives the guard and
that a write keeping the global part keeps. -/
theorem setField_adjusted (p : Ptr) (a : PPtr) (f : BlockId × Nat → Option Byte) (q : Perm)
    (Φ : St → Prop)
    (hφ : ∀ s, Φ s → AccessOK (glob (stL.get s)) { p with off := BitVec.ofNat 64 Eh.adjOff } 8 8
      .write)
    (hkeep : ∀ s m, Φ s → glob m = glob (stL.get s) → Φ (stL.set m s)) (F : OwnP) :
    LTriple stL (Eh.setField p Eh.adjOff .ptr (.ptr a) : M Unit)
      (fun _ s _ res => Φ s ∧
        (blockPt (cellsIn p.blk (BitVec.ofNat 64 Eh.adjOff).toNat 8) Perm.full f p.blk q .alive ∗ F)
          res)
      (fun _ _ s _ res => Φ s ∧ (blockPt (cellsIn p.blk (BitVec.ofNat 64 Eh.adjOff).toNat 8)
        Perm.full (fun l => (encode .ptr (.ptr a))[l.2 - (BitVec.ofNat 64 Eh.adjOff).toNat]?)
          p.blk q .alive ∗ F) res) (fun _ _ _ _ => False) DivPost.total :=
  lspec_setField rfl rfl q f Φ hφ hkeep F _ _

/-- The innermost frame owns exactly block `b`. -/
def TopOwns (b : BlockId) (s : St) : Prop :=
  ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = [b]

/-- **The pop of a frame that owns one block** (an `alloca`'s): its record, owned in full and
alive, is `dead` after; the frame `F` passes; no UB. -/
theorem pop_one (b : BlockId) (F : OwnP) :
    LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ res => TopOwns b s ∧ (recsPt [b] (fun _ => .alive) ∗ F) res)
      (fun _ _ _ _ res => True ∧ (recsPt [b] (fun _ => .dead) ∗ F) res)
      (fun _ _ _ _ => False) DivPost.total :=
  lspec_popFrame_own [b] _ (TopOwns b) (fun _ => True) (fun _ h => h) (fun _ _ _ _ _ => trivial)
    F _ _

end

end BenchProofs.OwnTests.Store

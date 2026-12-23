import LLVM2Lean.IR.Own
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.MemIntrinsic

/-!
# Clang `-O0` local arrays: two-index `getelementptr` and the memory intrinsics, over owned memory

Clang `-O0` indexes a local array `a[i]` with the array type and a leading `0`
(`getelementptr inbounds [n x T], ptr %a, i64 0, i64 %i`), copies a constant initialiser into a
local with `llvm.memcpy` and zeroes one with `llvm.memset`. Each function's one block is walked by
`llvm_lvcgen` (`IR/Own/MemIntrinsic.lean`), a local triple over what it owns:

* `at`: `a[i]` at a symbolic index (`Spec.gep_arr_val64`, its `Room` from the array's guards),
  the load of element `i` of the array's stored bytes owned with their read guards
  (`ownStoredG`, `ltripleL_loadInt32G_ownArr`) (`at_body`); over the whole state, the array as
  loads see it (`IntArr`) and `Mem.Wf` (`at_blk`, `triple_of_ltripleL_at`);
* `third`: `a[2]` at a literal index, the same way (`third_body`, `third_blk`);
* `copy8`: `llvm.memcpy` of 8 bytes (`lspec_memcpy`): the destination's cells owned whatever they
  hold, the source's bytes at any permission; after, the destination holds them (`copy8_body`);
* `shift`: `llvm.memmove` of 8 bytes from `a` to `a + 4`, ranges that overlap (UB for `memcpy`),
  inside one array owned in full (`lspec_memmove_shift`): after, it holds `moveBytes bs 4 0 8`
  (`shift_body`);
* `zero`: `llvm.memset` of 16 zero bytes, Clang's `int a[4] = {0}` (`lspec_memset`); the call
  site's `align 16` is the argument's check, a precondition (`PtrArgsOK`) (`zero_body`).

Each block returns through the frame pop of a frame that owns no block (`lspec_popFrame`); the
accesses take the fast path (`StG.accessFree`), the intrinsics no `bulkLimit` cap (the reference
configuration's).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

namespace LLVM2Lean.Tests.IR.Own.MemIntrinsic

ll_def arrMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @at(ptr noundef %a, i64 noundef %i) {
  %q = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 %i
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @third(ptr noundef %a) {
  %q = getelementptr inbounds [4 x i32], ptr %a, i64 0, i64 2
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define void @copy8(ptr noundef %d, ptr noundef %s) {
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 8, i1 false)
  ret void
}
define void @shift(ptr noundef %a) {
  %b = getelementptr inbounds i8, ptr %a, i64 4
  call void @llvm.memmove.p0.p0.i64(ptr %b, ptr %a, i64 8, i1 false)
  ret void
}
define void @zero(ptr noundef %a) {
  call void @llvm.memset.p0.i64(ptr align 16 %a, i8 0, i64 16, i1 false)
  ret void
}
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)
declare void @llvm.memmove.p0.p0.i64(ptr writeonly captures(none), ptr readonly captures(none), i64, i1 immarg)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg)"

section
variable {w : Who}

/-- The state facts of a reader of the `i32` array at `p`: the frame owns no block, the fast path,
the guards read off the snapshot `m₀` kept, the stored bytes `bs` read as `ys`. -/
def RdSt (m₀ : Mem) (p : Ptr) (bs : List Byte) (ys : List (BitVec 32)) (s : St) : Prop :=
  TopFrameEmpty s.mem ∧ s.accessFree = true ∧ GuardsKept m₀ s.mem ∧
    ReadsInts 32 (globOf s.mem) p bs ys

/-- **`a[i]` for an index inside the array**: the element, over the array's stored bytes owned
at `π` with their read guards off a snapshot `m₀`, read as `ys`. -/
theorem at_body (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte) (ys : List (BitVec 32))
    (i : BitVec 64) (hi : i.toNat < ys.length) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} arrMod call 0 arrMod.f0 (0, #[.ptr (.val p), .int 64 (.val i)])).run
      (fun _ s _ r => RdSt m₀ p bs ys s ∧ ownStoredG m₀ 32 p π .read 4 ys.length bs r)
      (fun e _ _ _ r => e = .ok (.ret (.int 32 (.val ys[i.toNat]))) ∧
        ownStoredG m₀ 32 p π .read 4 ys.length bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hld := fun F QE D => ltripleL_loadInt32G_ownArr (m₀ := m₀) (π := π) (acc := .read)
    (L := ys.length) (bs := bs) (xs := ys) (RdSt m₀ p bs ys) (fun _ h => h.2.2.1)
    (fun _ h => h.2.2.2) i.toNat F QE D hi rfl
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hld
  llvm_lvcgen [RdSt] specs [hld]
  case gep => exact (IntsOK.kept ‹_› ‹_›).room (by show _ ≤ _ * 4; omega)

/-- **`a[i]` over the whole state**: from `at_body`, the array as loads see it (`IntArr`) giving
its stored bytes, owned in full with their read guards off the state itself and read as `ys`
(`own_storedInts32G_of_intArr`, `readsInts32_of_intArr`), no argument fragment among them
(`NoArgFrag`, which 0.3.0's `readsInts32_of_intArr` asks). -/
theorem at_blk (p : Ptr) (ys : List (BitVec 32)) (i : BitVec 64) (hi : i.toNat < ys.length)
    (call : CallTarget → M Ret) (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (TopFrameEmpty s.mem ∧ s.accessFree = true ∧ IntArr s.mem 32 4 4 p ys ∧
      NoArgFrag (storedBytes s.mem p (ys.length * 4))) ∧ s.mem.Wf⦄
      fnBody {} arrMod call 0 arrMod.f0 (0, #[.ptr (.val p), .int 64 (.val i)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val ys[i.toNat])); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun b : Mem × List Byte => at_body b.1 p Perm.full b.2 ys i hi call)
    fun _ s _ ⟨⟨ht, hf, hA, hnf⟩, hw⟩ => by
      have hne : 0 < ys.length := by omega
      exact ⟨(s.mem, storedBytes s.mem p (ys.length * 4)),
        ⟨hw, ⟨ht, hf, .refl _, readsInts32_of_intArr hA hne hnf⟩,
          own_storedInts32G_of_intArr hA hne hnf⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

/-- **`a[2]` of a four-element array**, as `at_body` at a literal index. -/
theorem third_body (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte) (x0 x1 x2 x3 : BitVec 32)
    (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} arrMod call 1 arrMod.f1 (0, #[.ptr (.val p)])).run
      (fun _ s _ r => RdSt m₀ p bs [x0, x1, x2, x3] s ∧ ownStoredG m₀ 32 p π .read 4 4 bs r)
      (fun e _ _ _ r => e = .ok (.ret (.int 32 (.val x2))) ∧ ownStoredG m₀ 32 p π .read 4 4 bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hld := fun F QE D => ltripleL_loadInt32G_ownArr (m₀ := m₀) (π := π) (acc := .read)
    (L := 4) (bs := bs) (xs := [x0, x1, x2, x3]) (RdSt m₀ p bs [x0, x1, x2, x3])
    (fun _ h => h.2.2.1) (fun _ h => h.2.2.2) 2 F QE D (by simp) rfl
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hld
  llvm_lvcgen [RdSt] specs [hld]
  case gep => exact (IntsOK.kept ‹_› ‹_›).room (by decide)

/-- **`a[2]` over the whole state**, from `third_body` as `at_blk` from `at_body`. -/
theorem third_blk (p : Ptr) (x0 x1 x2 x3 : BitVec 32) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => (TopFrameEmpty s.mem ∧ s.accessFree = true ∧
      IntArr s.mem 32 4 4 p [x0, x1, x2, x3] ∧ NoArgFrag (storedBytes s.mem p (4 * 4))) ∧
      s.mem.Wf⦄
      fnBody {} arrMod call 1 arrMod.f1 (0, #[.ptr (.val p)])
    ⦃fun r _ _ _ => r = .ret (.int 32 (.val x2)); (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_at
    (fun b : Mem × List Byte => third_body b.1 p Perm.full b.2 x0 x1 x2 x3 call)
    fun _ s _ ⟨⟨ht, hf, hA, hnf⟩, hw⟩ =>
      ⟨(s.mem, storedBytes s.mem p (4 * 4)),
        ⟨hw, ⟨ht, hf, .refl _, readsInts32_of_intArr hA (by simp) hnf⟩,
          own_storedInts32G_of_intArr hA (by simp) hnf⟩, fun _ _ _ _ hr => by subst hr; rfl⟩)

/-- The state facts of a copy of `n` bytes from `q` to `d`: the frame owns no block, the fast
path, the source readable and the destination writable. -/
def CpySt (d q : Ptr) (n : Nat) (s : St) : Prop :=
  TopFrameEmpty s.mem ∧ s.accessFree = true ∧ AccessOK (globOf s.mem) q n 1 .read ∧
    AccessOK (globOf s.mem) d n 1 .write

/-- A write that keeps the global part keeps `CpySt`. -/
theorem CpySt.keep {d q : Ptr} {n : Nat} :
    ∀ s m, CpySt d q n s → glob m = glob (stL.get s) → CpySt d q n (stL.set m s) :=
  fun _ _ ⟨ht, hf, hr, hw⟩ hg => ⟨topFrameEmpty_of_glob hg ht, hf,
    AccessOK.congr hr (congrArg Glob.blocks hg), AccessOK.congr hw (congrArg Glob.blocks hg)⟩

/-- **`memcpy(d, s, 8)`**: the destination's 8 cells owned in full whatever they hold, the
source's bytes `bs` at any permission (in another block, as owning both forces); after, the
destination holds `bs`, the source is unchanged, and the block returns (the frame pop of a frame
that owns no block). -/
theorem copy8_body (d q : Ptr) (f : BlockId × Nat → Option Byte) (π : Perm) (bs : List Byte)
    (hl : bs.length = 8) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} arrMod call 2 arrMod.f2 (0, #[.ptr (.val d), .ptr (.val q)])).run
      (fun _ s _ r => CpySt d q 8 s ∧ (ownOut d 8 f ∗ ownArr q π bs) r)
      (fun e _ _ _ r => e = .ok (.ret .unit) ∧ (ownArr d Perm.full bs ∗ ownArr q π bs) r)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [CpySt] specs [lspec_memcpy (bs := bs) (π := π) (f := f) (Φ := CpySt d q 8)
    (hkeep := CpySt.keep)]
  all_goals first
    | exact ptrArgsOK_of_meta (AccessOK.meta_isSome ‹AccessOK _ d _ _ _›)
    | exact ptrArgsOK_of_meta (AccessOK.meta_isSome ‹AccessOK _ q _ _ _›)

/-- The state facts of a move inside the `n`-byte array at `q`: the frame owns no block, the fast
path, the array writable, no offset past `2⁶³` (`Room`, what `getelementptr inbounds` needs). -/
def MovSt (q : Ptr) (n : Nat) (s : St) : Prop :=
  TopFrameEmpty s.mem ∧ s.accessFree = true ∧ AccessOK (globOf s.mem) q n 1 .write ∧
    Room s.mem q n

/-- A write that keeps the global part keeps `MovSt`. -/
theorem MovSt.keep {q : Ptr} {n : Nat} :
    ∀ s m, MovSt q n s → glob m = glob (stL.get s) → MovSt q n (stL.set m s) :=
  fun _ _ ⟨ht, hf, hw, hr⟩ hg => ⟨topFrameEmpty_of_glob hg ht, hf,
    AccessOK.congr hw (congrArg Glob.blocks hg), Room.of_globBlocks hr (congrArg Glob.blocks hg)⟩

/-- A sub-range of a writable range is writable, at alignment 1. -/
theorem sub_of_room {m : Mem} {q : Ptr} {n : Nat} (hw : AccessOK (globOf m) q n 1 .write)
    (hr : Room m q n) {d sz : Nat} (hd : d + sz ≤ n) :
    AccessOK (globOf m) (q.add d) sz 1 .write := by
  obtain ⟨-, -, -, -, h63⟩ := hr
  exact AccessOK.sub hw hd (by omega)

/-- **`memmove(a + 4, a, 8)`**, overlapping ranges (UB for `memcpy`), inside the 12 bytes `bs` at
`a` owned in full: after, bytes 4 to 11 hold the old bytes 0 to 7 (`moveBytes`: the source read
before the write), bytes 0 to 3 are unchanged, and the block returns. -/
theorem shift_body (q : Ptr) (bs : List Byte) (hl : bs.length = 12) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} arrMod call 3 arrMod.f3 (0, #[.ptr (.val q)])).run
      (fun _ s _ r => MovSt q 12 s ∧ ownArr q Perm.full bs r)
      (fun e _ _ _ r => e = .ok (.ret .unit) ∧ ownArr q Perm.full (moveBytes bs 4 0 8) r)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [MovSt] specs [lspec_memmove_shift (bs := bs) (Φ := MovSt q 12)
    (hkeep := MovSt.keep)]
  all_goals (try have hw : AccessOK _ q 12 1 .write := ‹_›); (try have hr : Room _ q 12 := ‹_›)
  case gep => exact hr.mono (by decide)
  case checkArg.h_1.hR => exact ptrArgsOK_of_meta (AccessOK.meta_isSome
    (sub_of_room hw hr (d := 4) (sz := 8) (by decide)))
  case checkArg.h_1.hR_2 => exact ptrArgsOK_of_meta (AccessOK.meta_isSome hw)
  case exec.hG.right.left =>
    have h := AccessOK.toRead (sub_of_room hw hr (d := 0) (sz := 8) (by decide))
    rwa [Ptr.add_zero] at h
  case exec.hG.right.right.left => exact sub_of_room hw hr (d := 4) (sz := 8) (by decide)
  case exec.hG.right.right.right =>
    obtain ⟨-, -, -, -, h⟩ := hr
    rw [hl]; omega

/-- The state facts of a fill of `n` bytes at `q`: the frame owns no block, the fast path, the
range writable. -/
def SetSt (q : Ptr) (n : Nat) (s : St) : Prop :=
  TopFrameEmpty s.mem ∧ s.accessFree = true ∧ AccessOK (globOf s.mem) q n 1 .write

/-- A write that keeps the global part keeps `SetSt`. -/
theorem SetSt.keep {q : Ptr} {n : Nat} :
    ∀ s m, SetSt q n s → glob m = glob (stL.get s) → SetSt q n (stL.set m s) :=
  fun _ _ ⟨ht, hf, hw⟩ hg => ⟨topFrameEmpty_of_glob hg ht, hf,
    AccessOK.congr hw (congrArg Glob.blocks hg)⟩

/-- **`memset(a, 0, 16)`**, Clang's `int a[4] = {0}`: the 16 cells owned in full whatever they
hold; after, they hold 16 zero bytes, and the block returns. The call site's `align 16` is the
argument's check (`PtrArgsOK`), a precondition. -/
theorem zero_body (q : Ptr) (f : BlockId × Nat → Option Byte) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} arrMod call 4 arrMod.f4 (0, #[.ptr (.val q)])).run
      (fun _ s _ r => (SetSt q 16 s ∧ PtrArgsOK s.mem [{ align := some 16 }, {}] q) ∧
        ownOut q 16 f r)
      (fun e _ _ _ r => e = .ok (.ret .unit) ∧ ownArr q Perm.full (setBytes (.val 0) 16) r)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen [SetSt] specs [lspec_memset (f := f) (Φ := SetSt q 16) (hkeep := SetSt.keep)]

/-! ## At a concrete state

One global block of 16 bytes, aligned to 16, holding `7`s, with one empty frame (as inside a
call), nothing active: `shift`'s precondition holds there. -/

/-- The array's bytes. -/
abbrev sevens : List Byte := intBytes 8 (List.replicate 16 7)

/-- The memory: the block, one empty frame. -/
def mA : Mem := globalsMem [GBlock.ints 8 (List.replicate 16 7) 16] 1

/-- The state. -/
def sA : St := { mem := mA }

/-- The innermost frame owns no block. -/
theorem mA_top : TopFrameEmpty mA := by
  obtain ⟨fr, frs, h⟩ : ∃ fr frs, mA.frames = fr :: frs := by
    cases e : mA.frames with
    | nil => exact absurd e (by decide +kernel)
    | cons fr frs => exact ⟨fr, frs, rfl⟩
  refine ⟨fr, frs, h, ?_⟩
  have e : (mA.frames.head?.map (·.blks)) = some [] := by decide +kernel
  rw [h] at e
  simpa using e

/-- **`shift`'s contract applies at `sA`**, over the block's first 12 bytes. -/
example : Applies (shift_body (w := Who.main) (gptr 0) (sevens.take 12) (by decide)
    (Module.call {} arrMod)) sA := fun _ _ =>
  ⟨globalsMem_wf _ _, own_pure_and ⟨mA_top, rfl, by decide +kernel, by decide +kernel⟩
    (own_ownArr_of_holds (q := gptr 0) (bs := sevens.take 12) (by decide +kernel))⟩

end

end LLVM2Lean.Tests.IR.Own.MemIntrinsic

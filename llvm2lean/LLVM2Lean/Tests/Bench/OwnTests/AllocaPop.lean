import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.IR.Own
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# An `alloca`, an owned store into it, and the pop that ends it

`slot` allocates an `i32`, stores its argument there and returns. Its body is walked by
`llvm_lvcgen` as a local triple through `stL`: the `alloca` gives the new block owned in full
(`ltripleL_allocaReq`, after the oracle draw and the stack charge), the store writes its cells
(`lspec_store`, from the block's cells split off its record, `newBlockPt_eq_sep`), and the `ret`'s
pop takes the block's record and ends it (`lspec_popFrame_own`, the record met through
`blockPt_eq_sep` and `recsPt_single`). The cells stay owned, holding `x`; the record is `dead` (a
stack end is not a free).
The precondition holds at a concrete state: one frame pushed on the empty memory
(`slot_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace BenchProofs.OwnTests.AllocaPop

ll_def slotMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @slot(i32 %x) {
entry:
  %p = alloca i32, align 4
  store i32 %x, ptr %p, align 4
  ret void
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- On entry: the fast path, the innermost frame owning no block. -/
def Pre (s : St) : Prop := s.accessFree = true ∧ TopFrameEmpty s.mem

/-- The innermost frame owns exactly block `b`. -/
def TopOwns (b : BlockId) (s : St) : Prop :=
  ∃ fr frs, s.mem.frames = fr :: frs ∧ fr.blks = [b]

/-- After the `alloca` of block `b`: the fast path, the innermost frame owning exactly `b`, the
store's guard on `b`'s four bytes. -/
def Post (b : BlockId) (s : St) : Prop :=
  s.accessFree = true ∧ TopOwns b s ∧ AccessOK (glob (stL.get s)) ⟨b, 0, []⟩ 4 4 .write

/-- What the `alloca` leaves: `Post` of its block. -/
def AllocΨ (p : Ptr) (s : St) : Prop := Post p.blk s

/-- The cut map of `slot`. -/
def cutL (x : BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, _, res => ρ = #[.int 32 (.val x)] ∧ Pre s ∧ MProp.emp res
  | _, _, _, _, _ => False

end

section
variable {w : Who}

theorem size_i32 : (1#32).toNat * (Ty.int 32).allocSize = 4 := by decide

theorem live_false : (if false = true then Live.dead else Live.alive) = .alive := rfl

theorem Pre.frames (s : St) (h : Pre s) : s.mem.frames ≠ [] := by
  obtain ⟨-, fr, frs, hf, -⟩ := h
  rw [hf]; exact List.cons_ne_nil _ _

theorem Pre.charge {n : Nat} (s : St) (m' : Mem) (h : Pre s)
    (hg : glob m' = chargedG (glob (stL.get s)) n) : Pre (stL.set m' s) := by
  have hf : m'.frames = s.mem.frames := congrArg Glob.frames hg
  obtain ⟨fr, frs, h1, h2⟩ := h.2
  exact ⟨h.1, fr, frs, hf.trans h1, h2⟩

theorem allocΨ_of {size align : Nat} {lv : Live} (hsz : 4 ≤ size) (ha : 0 < align)
    (ha4 : align % 4 = 0) (p : Ptr) (s : St) (m' : Mem) (h : Pre s)
    (hA : AllocaG size align lv p (glob (stL.get s)) (glob m')) : AllocΨ p (stL.set m' s) := by
  have hacc := hA.accessOK_new .write hsz ha ha4
  obtain ⟨rfl, -, x, fr, frs, hf, hg⟩ := hA
  obtain ⟨fr', frs', h1, h2⟩ := h.2
  have hf' : s.mem.frames = fr :: frs := hf
  rw [h1] at hf'
  cases hf'
  exact ⟨h.1, ⟨_, frs, congrArg Glob.frames hg, by simp [h2]⟩, hacc⟩

theorem Post.keep (b : BlockId) (s : St) (m : Mem) (h : Post b s)
    (hg : glob m = glob (stL.get s)) : Post b (stL.set m s) := by
  obtain ⟨hf, ⟨fr, frs, h1, h2⟩, ha⟩ := h
  have hfr : m.frames = s.mem.frames := congrArg Glob.frames hg
  refine ⟨hf, ⟨fr, frs, hfr.trans h1, h2⟩, ?_⟩
  show AccessOK (glob m) _ 4 4 .write
  rw [hg]; exact ha

/-- **`slot`'s body**: from the fast path with the innermost frame owning no block, it returns; the
`alloca`'s block, popped with the frame, is `dead`, its four cells still owned, holding `x`; or the
placement finds no address (`oom`). No UB. -/
theorem slot_body (x : BitVec 32) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} slotMod call 0 slotMod.f0) (0, #[.int 32 (.val x)]))
      (fun _ s _ res => Pre s ∧ MProp.emp res)
      (fun v _ _ _ res => v = .ret .unit ∧ ∃ b, blockPt (cellsIn b 0 4) Perm.full
        (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2]?) b Perm.full .dead res)
      (fun e _ _ _ => e = .oom) DivPost.total := by
  refine (LTriple.runBM_total (cutL x) μ _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutL, AllocΨ, Post, size_i32, live_false, newBlockPt_eq_blockPt, blockPt_eq_sep,
      recsPt_single] specs [ltripleL_chooseInt Pre (fun _ h => h),
      ltripleL_stackCharge (B := none) Pre Pre (fun _ _ _ h => nomatch h) Pre.charge,
      ltripleL_allocaReq (size := (1#32).toNat * (Ty.int 32).allocSize)
        (align := alignOr (Ty.int 32) 4) (d := false) (by decide) Pre AllocΨ Pre.frames
        (allocΨ_of (by decide) (by decide) (by decide)),
      lspec_store (t := .int 32) (r := ⟨_, 0, []⟩) (v := .int 32 (.val x)) rfl rfl Perm.full
        (fun _ => none) (Post _) (fun _ h => h.2.2) (Post.keep _),
      lspec_popFrame_own [_] (fun _ => .alive) (Post _) (fun _ => True) (fun _ h => h.2.1)
        (fun _ _ _ _ _ => trivial)]
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

/-- The state of a call's entry: one frame pushed on the empty memory, every other field at its
start value. -/
def s₀ : St := { mem := Mem.empty.pushFrame }

theorem pre_s₀ : Pre s₀ := ⟨rfl, _, _, rfl, rfl⟩

/-- `slot_body`'s precondition holds at `s₀`. -/
theorem slot_body_applies (x : BitVec 32) (call : CallTarget → M Ret) :
    Concrete.Applies (slot_body (w := w) x call) s₀ :=
  fun _ _ => ⟨Mem.Wf.empty.pushFrame, own_mono (fun _ h => ⟨pre_s₀, h⟩) (own_emp _)⟩

end

end BenchProofs.OwnTests.AllocaPop

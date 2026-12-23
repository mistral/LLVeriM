import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.BodyWalk
import LLVM2Lean.IR.Own.Concrete

/-!
# Loads and stores through pointer arguments, in body mode

`get(ptr noundef nonnull align 4 dereferenceable(8) %p)` returns `p[1]`: a C++-reference-style
argument, a `getelementptr inbounds nuw i8, ptr %p, i64 4` (its `Room` a VC), and a load of the
second `int` of the array the caller passes. Its
block is walked by `llvm_bwalk` in body mode, function `g` of any module, inside the call from
`s₀`: the array's bytes `bs` owned (`ownArr`), the load through `body_loadInt32J` (the guards off a
snapshot `m₀` whose blocks the state keeps), its effect check on the fast path (`EffectOK`'s first
case), the frame pop giving the caller its state (`body_popFrame_kept`). The contract is a local
triple (`get_body`); its precondition holds inside the call at a concrete state (`get_body_applies`).

`set(ptr %p, i64 %i, i32 %v)` does `p[i] = v`: a
`getelementptr inbounds nuw [4 x i8]` at a variable index and a store, over the array owned by its
values with its write guards (`ownReadsG`, `body_storeInt32R`); the frame pop gives the caller its
stack and blocks back (`body_popFrame_keptG`, `KeptG`). Its contract `set_body` applies inside the
call at a concrete state too (`set_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Own.Body.PtrArg

ll_def ptrMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @get(ptr noundef nonnull align 4 dereferenceable(8) %p) {
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  %v = load i32, ptr %q, align 4
  ret i32 %v
}

define void @set(ptr noundef %p, i64 noundef %i, i32 noundef %v) {
  %q = getelementptr inbounds nuw [4 x i8], ptr %p, i64 %i
  store i32 %v, ptr %q, align 4
  ret void
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

section
variable [Who]

/-- **The state facts of `get`'s block**, inside the call of function `g` from `s₀`: the fast path,
the guards off the snapshot `m₀`, the array's bytes `bs` read as `[x, y]`, room for the field's
offset. -/
def GetSt (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (bs : List Byte) (x y : BitVec 32) (s : St) :
    Prop :=
  InCallKept g s₀ s ∧ s.accessFree = true ∧ GuardsKept m₀ s.mem ∧
    ReadsInts 32 (globOf s.mem) p bs [x, y] ∧ Room s.mem p 4

/-- The cut map: the entry only. -/
abbrev cutG (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p)]) ∧ Body stL R [ownArr p π bs] (GetSt g s₀ m₀ p bs x y) s

/-- **`get`'s block in body mode**, at the frame `R`: it returns `y`, the caller its state
(`St.KeptR s₀`), the bytes given back; no UB. -/
abbrev BB (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownArr p π bs] (GetSt g s₀ m₀ p bs x y) s⦄
    fnBody {} mdl call g ptrMod.f0 (0, #[.ptr (.val p)])
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r) (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p)])⌝ ⊓ cutG g s₀ m₀ p π bs x y R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- `get`'s block, walked by `llvm_bwalk`. -/
theorem blk0 (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm) (bs : List Byte)
    (x y : BitVec 32) (hA : IntsOK m₀ 32 p 4 2 .read) (call : CallTarget → M Ret) (R : LProp) :
    BB mdl g s₀ m₀ p π bs x y call R := by
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32J (π := π) (acc := .read) (L := 2)
      (GetSt g s₀ m₀ p bs x y) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1) hA 4 (by simp)
      (by decide) rfl DivPost.total) R [ownArr p π bs] [ownArr p π bs] [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_kept s₀ (GetSt g s₀ m₀ p bs x y) (fun _ h => h.1)
      DivPost.total) R [ownArr p π bs]]
  all_goals rename_i hb
  case vc1 => exact hb.facts.2.2.2.2.mono (by decide)
  case vc2 => exact Or.inl hb.facts.2.1
  case vc3 => exact hb.toPost1 rfl

/-- **`get`'s body inside the call from `s₀`**, function `g` of any module: over the array's bytes
`bs` owned at `π`, read as `[x, y]`, with the read guards of its two `int`s off `m₀`, it returns
`y`, gives the bytes back and the caller its state; no UB, no divergence. -/
theorem get_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (π : Perm)
    (bs : List Byte) (x y : BitVec 32) (hA : IntsOK m₀ 32 p 4 2 .read)
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ptrMod.f0) (0, #[.ptr (.val p)]))
      (fun _ s _ r => GetSt g s₀ m₀ p bs x y s ∧ ownArr p π bs r)
      (fun v _ s _ r => (v = .ret (.int 32 (.val y)) ∧ St.KeptR s₀ s) ∧ ownArr p π bs r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutG g s₀ m₀ p π bs x y) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 mdl g s₀ m₀ p π bs x y hA call R).le_wp o s hi hb

/-! ## At a concrete state

A global block holding the bytes of `5, 9`; `get` entered on its start from the state holding it
(no root: no `memory(...)` attribute). -/

/-- The array's bytes. -/
def arrBytes : List Byte := intBytes 32 [5#32, 9#32]

/-- One global block of 8 bytes, aligned to 4, holding `arrBytes`. -/
def arrMem : Mem := globalsMem [{ size := 8, align := 4, bytes := arrBytes }]

/-- The caller's state: the block, nothing active. -/
def sA : St := { mem := arrMem }

/-- Inside `get` (function 0 of `ptrMod`) called on the block's start. -/
def sIn : St := (enterR {} 0 ptrMod.f0 {} [.ptr (.val (gptr 0))] sA).2

theorem sIn_eq : sIn = enterSt {} 0 (ptrMod.f0.attrs.meet {}) sA := by
  have hroot : rootsNeeded {} ptrMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  unfold sIn; rw [enterR_of_unrooted sA hroot]

theorem sIn_mem : sIn.mem = pushMem {} 0 arrMem := by
  unfold sIn; rw [enterR_mem]; rfl

theorem sIn_kept : InCallKept 0 sA sIn := by
  have hroot : rootsNeeded {} ptrMod.f0 {} [.ptr (.val (gptr 0))] = false := by root_simp
  have hi := InCallR.enter {} 0 ptrMod.f0 {} [.ptr (.val (gptr 0))] sA
  unfold sIn
  rw [enterR_of_unrooted sA hroot] at hi ⊢
  exact ⟨hi, enterSt_topFrameEmpty .., rfl, rfl⟩

theorem sIn_st : GetSt 0 sA sIn.mem (gptr 0) arrBytes 5#32 9#32 sIn := by
  refine ⟨sIn_kept, by rw [sIn_eq]; rfl, .of_blocks rfl, ?_, ?_⟩
  · exact readsInts_intBytes (by decide) _ _ _ (by decide)
  · rw [sIn_mem]; decide +kernel

theorem sIn_intsOK : IntsOK sIn.mem 32 (gptr 0) 4 2 .read := by
  rw [sIn_mem]; decide +kernel

/-- **`get_body`'s precondition holds at `sIn`**, the array's bytes owned in full: it returns `9`. -/
theorem get_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (get_body (w := Who.main) ptrMod 0 sA sIn.mem (gptr 0) Perm.full arrBytes
      5#32 9#32 sIn_intsOK call) sIn :=
  fun _ _ => ⟨by show sIn.mem.Wf; rw [sIn_mem]
                 exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_pure_and sIn_st (by show own _ sIn.mem; rw [sIn_mem]; exact own_ownArr_of_holds (by decide +kernel))⟩

end

/-! ## `set`: a store at a variable index -/

section
variable [Who]

/-- **The state facts of `set`'s block**, inside the call of function `g` from `s₀`: the global
part's blocks as the caller's (`InCallG`), the fast path. -/
def SetSt (g : FnId) (s₀ : St) (s : St) : Prop := InCallG g s₀ s ∧ s.accessFree = true

/-- The cut map: the entry only. -/
abbrev cutS (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32)) (i : BitVec 64)
    (v : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)]) ∧
    Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (SetSt g s₀) s

/-- **`set`'s block in body mode**, at the frame `R`: it returns, the array holding `v` at `i`, the
caller its stack and blocks (`KeptG s₀`); no UB. -/
abbrev BS (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (v : BitVec 32) (call : CallTarget → M Ret) (R : LProp) : Prop :=
  ⦃fun _ s _ => Body stL R [ownReadsG m₀ 32 p Perm.full .write 4 xs] (SetSt g s₀) s⦄
    fnBody {} mdl call g ptrMod.f1 (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)])
  ⦃fun r _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun res =>
      (r = .ret .unit ∧ KeptG s₀ s) ∧ ownReadsG m₀ 32 p Perm.full .write 4 (xs.set i.toNat v) res)
      (stL.get s);
    (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)])⌝ ⊓
      cutS g s₀ m₀ p xs i v R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

theorem SetSt.keep (g : FnId) (s₀ : St) (s : St) (m : Mem) (h : SetSt g s₀ s)
    (hg : glob m = glob (stL.get s)) : SetSt g s₀ (stL.set m s) :=
  ⟨h.1.of_glob hg, h.2⟩

/-- `set`'s block, walked by `llvm_bwalk`. -/
theorem blkS (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (hi : i.toNat < xs.length) (v : BitVec 32)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hR₀ : Room m₀ p (xs.length * 4))
    (call : CallTarget → M Ret) (R : LProp) : BS mdl g s₀ m₀ p xs i v call R := by
  have hl : xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))) = xs.set i.toNat v := by
    rw [Nat.mul_div_cancel _ (by decide)]; rfl
  llvm_bwalk [LTriple.bodySpecAtLit (body_storeInt32R (SetSt g s₀)
      (fun _ h => h.1.blocks.trans hB₀) (SetSt.keep g s₀) xs (i.toNat * 4) (.int 32 (.val v))
      (by omega) (by omega) rfl DivPost.total) R [ownReadsG m₀ 32 p Perm.full .write 4 xs]
      [ownReadsG m₀ 32 p Perm.full .write 4 (xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))))]
      [] [] rfl rfl,
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (SetSt g s₀) (fun _ h => h.1) DivPost.total) R
      [ownReadsG m₀ 32 p Perm.full .write 4 (xs.set (i.toNat * 4 / 4) (i32D (.int 32 (.val v))))]]
  all_goals rename_i hb
  case vc1 =>
    rw [Logic.allocSize_arr4_i8]
    exact ((GuardsKept.of_blocks (hb.facts.1.blocks.trans hB₀)).room hR₀).mono (by omega)
  case vc2 => exact Or.inl hb.facts.2
  case vc3 => rw [hl] at hb; exact hb.toPost1 rfl

/-- **`set`'s body inside the call from `s₀`**, function `g` of any module: over the array owned in
full by its values `xs` with its write guards off `m₀` (whose blocks are the caller's), `p[i] = v`:
it returns, the array holds `xs.set i v`, the caller gets its stack and blocks back; no UB, no
divergence. -/
theorem set_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (xs : List (BitVec 32))
    (i : BitVec 64) (hi : i.toNat < xs.length) (v : BitVec 32)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (hR₀ : Room m₀ p (xs.length * 4))
    (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g ptrMod.f1)
        (0, #[.ptr (.val p), .int 64 (.val i), .int 32 (.val v)]))
      (fun _ s _ r => SetSt g s₀ s ∧ ownReadsG m₀ 32 p Perm.full .write 4 xs r)
      (fun r _ s _ res => (r = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 (xs.set i.toNat v) res)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutS g s₀ m₀ p xs i v) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hh ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blkS mdl g s₀ m₀ p xs i hi v hB₀ hR₀ call R).le_wp o s hh hb

/-- A writable global block of the `int`s `5, 9`, aligned to 4. -/
def wMem : Mem := globalsMem [.ints 32 [5, 9] 4]

/-- The caller's state: the block, nothing active. -/
def sW : St := { mem := wMem }

/-- Inside `set` (function 1 of `ptrMod`) called with `p` the block's start, `i = 1`, `v = 7`. -/
def sWIn : St :=
  (enterR {} 1 ptrMod.f1 {} [.ptr (.val (gptr 0)), .int 64 (.val 1), .int 32 (.val 7)] sW).2

theorem sWIn_eq : sWIn = enterSt {} 1 (ptrMod.f1.attrs.meet {}) sW := by
  have hroot : rootsNeeded {} ptrMod.f1 {} [.ptr (.val (gptr 0)), .int 64 (.val 1),
      .int 32 (.val 7)] = false := by root_simp
  unfold sWIn; rw [enterR_of_unrooted sW hroot]

theorem sWIn_mem : sWIn.mem = pushMem {} 1 wMem := by
  unfold sWIn; rw [enterR_mem]; rfl

theorem sWIn_st : SetSt 1 sW sWIn := by
  have hroot : rootsNeeded {} ptrMod.f1 {} [.ptr (.val (gptr 0)), .int 64 (.val 1),
      .int 32 (.val 7)] = false := by root_simp
  have hi := InCallR.enter {} 1 ptrMod.f1 {} [.ptr (.val (gptr 0)), .int 64 (.val 1),
    .int 32 (.val 7)] sW
  refine ⟨⟨?_, ?_, ?_⟩, by rw [sWIn_eq]; rfl⟩
  · unfold sWIn; rw [enterR_of_unrooted sW hroot] at hi ⊢; exact hi
  · rw [sWIn_eq]; exact enterSt_topFrameEmpty ..
  · rw [sWIn_mem]; rfl

/-- **`set_body`'s precondition holds at `sWIn`**, the array owned by its values `[5, 9]` with
its write guards read off the same memory: it sets `p[1] = 7`. -/
theorem set_body_applies (call : CallTarget → M Ret) :
    FVM.Memory.Applies (set_body (w := Who.main) ptrMod 1 sW sWIn.mem (gptr 0) [5#32, 9#32]
      1#64 (by decide) 7#32 (by rw [sWIn_mem]; rfl) (by rw [sWIn_mem]; decide +kernel) call) sWIn :=
  fun _ _ => ⟨by show sWIn.mem.Wf; rw [sWIn_mem]
                 exact Mem.Wf.pushFrameB (globalsMem_wf _ _) (pushFrameB_of_room trivial),
    own_pure_and sWIn_st (by
      show own _ sWIn.mem
      exact own_ownReadsG_of_intArrW (by rw [sWIn_mem]; decide +kernel) (by decide)
        (by rw [sWIn_mem]; decide +kernel))⟩

#print axioms get_body
#print axioms get_body_applies
#print axioms set_body
#print axioms set_body_applies

end

end LLVM2Lean.Tests.IR.Own.Body.PtrArg

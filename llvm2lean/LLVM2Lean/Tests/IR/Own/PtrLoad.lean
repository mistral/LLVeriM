import LLVM2Lean.IR.Own.ListSeg
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `IR/Own/PtrLoad.lean`: a pointer read from owned bytes, compared with `null`

One block walked by `llvm_lvcgen` with no whole-state proof underneath (`@nextNull`): the
`getelementptr` to the `next` field, the load of a pointer from an owned array
(`ltripleL_loadPtr_ownArr`), its metadata, the comparison with `null` (`triple_icmp_null`) and the
branch on it. The jump's label says whether the pointer read is null (the frontend numbers `%a`,
the `null` successor, 2).

At a concrete state (`Applies`): a global block of 16 bytes whose second half holds the fragments
of a pointer with a root. The load's answer is that pointer, its root kept (`ptrAns`), and both
load specifications apply there: over the block's bytes (`ltripleL_loadPtr_ownArr`) and over the
field's cells (`ltripleL_loadPtr_ownCells`).
-/

namespace LLVM2Lean.Tests.IR.Own.PtrLoad

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst MProp

ll_def toyMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @nextNull(ptr %p) {
entry:
  %n = getelementptr inbounds nuw i8, ptr %p, i64 8
  %v = load ptr, ptr %n, align 8
  %c = icmp eq ptr %v, null
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 0
}"

section
variable {w : Who}

/-- **A pointer loaded from owned bytes, compared with `null`**: the block jumps to `%a` exactly
when the 8 bytes at `q + 8` decode to the null pointer. -/
example (q : Ptr) (π : Perm) (bs : List Byte) (g₀ : Glob) (Φ : St → Prop)
    (hb : 16 ≤ bs.length) (hnw : q.off.toNat + bs.length < 2 ^ 64)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add 8) 8 8 .read)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL ((fnBody {} toyMod (Module.call {} toyMod) 0 toyMod.f0) (0, #[.ptr (.val q)])).run
      (fun _ s _ r => (Φ s ∧ Room s.mem q 8 ∧ s.accessFree = true ∧ NullBlk s.mem ∧
        NullOr s.mem (ptrAns g₀ (q.add 8) (arrCells q bs)) ∧
        NullCmpFree s (ptrAns g₀ (q.add 8) (arrCells q bs)) ∧
        ((ptrAns g₀ (q.add 8) (arrCells q bs)).addr? s.mem).isSome = true) ∧ ownArr q π bs r)
      (fun e _ _ _ r => (∃ l ρ, e = .error (l, ρ) ∧
        (l = 2 ↔ ptrAns g₀ (q.add 8) (arrCells q bs) = .val Ptr.null)) ∧ ownArr q π bs r)
      QE D := by
  llvm_lvcgen specs [ltripleL_loadPtr_ownArr (π := π) (fun s => Φ s ∧ Room s.mem q 8 ∧
    s.accessFree = true ∧ NullBlk s.mem ∧ NullOr s.mem (ptrAns g₀ (q.add 8) (arrCells q bs)) ∧
    NullCmpFree s (ptrAns g₀ (q.add 8) (arrCells q bs)) ∧
    ((ptrAns g₀ (q.add 8) (arrCells q bs)).addr? s.mem).isSome = true) g₀ (fun s h => hG s h.1)
    (hp := fun _ h => h.2.2.2.2.1.val)]
  all_goals simp_all


/-- The pointer stored: block 7, offset 4, with the root of a parameter of an ended activation. -/
def stored : Ptr := ⟨7, 4#64, [.arg 2 1 .all]⟩

/-- The block's bytes: 8 data bytes, then the fragments of `stored`. -/
def ptrBytes : List Byte := List.replicate 8 (.bits 0 0) ++ encode .ptr (.ptr (.val stored))

/-- A global block of 16 bytes, aligned to 8, holding `ptrBytes`. -/
def ptrBlk : GBlock := { size := 16, align := 8, bytes := ptrBytes }

/-- The memory of that block. -/
def ptrMem : Mem := globalsMem [ptrBlk]

/-- The state: the memory, nothing active. -/
def s₁ : St := { mem := ptrMem }

/-- **The answer is the stored pointer, its root kept**, over the memory's contents. -/
theorem ptrAns_stored :
    ptrAns (globOf ptrMem) ((gptr 0).add 8) (fun l => ptrMem.contents[l]?) = .val stored :=
  (ptrAns_of_load (m := ptrMem) (r := (gptr 0).add 8) (al := 8) (nx := .val stored)
    (by decide +kernel) (fun h => PPtr.noConfusion h)).2.2

/-- **The answer over the block's bytes owned** (`arrCells`, the values `ltripleL_loadPtr_ownArr`
reads) is the stored pointer too, its root kept, over any global part: its fragments are in
order (`ptrAns_indep`). -/
theorem ptrAns_stored_arr (g : Glob) :
    ptrAns g ((gptr 0).add 8) (arrCells (gptr 0) ptrBytes) = .val stored := by
  rw [ptrAns_indep (globOf ptrMem) _ _ _ (.inl (by decide +kernel))]
  decide +kernel

/-- The field's access guard. -/
theorem field_accessOK : AccessOK (globOf ptrMem) ((gptr 0).add 8) 8 8 .read := by decide +kernel

/-- **`ltripleL_loadPtr_ownArr` applies at `s₁`**: the block's bytes owned in full. -/
theorem loadPtr_ownArr_applies :
    Applies (ltripleL_loadPtr_ownArr (q := gptr 0) (π := Perm.full) (bs := ptrBytes)
      (d := 8) (a := 8) (fun s => s.mem = ptrMem) (globOf ptrMem)
      (fun s h => by rw [h]; exact field_accessOK) emp (fun _ _ _ _ => False) DivPost.total
      (by decide) (by decide) (fun _ _ => ⟨_, ptrAns_stored_arr _⟩)) s₁ := by
  intro _ _
  exact ⟨globalsMem_wf _ _, own_pure_and rfl (own_sep_emp (own_ownArr_of_holds (by decide +kernel)))⟩

/-- **`ltripleL_loadPtr_ownCells` applies at `s₁`**: the field's cells and its block's record owned
in full, with what the memory holds. -/
theorem loadPtr_ownCells_applies :
    Applies (ltripleL_loadPtr_ownCells (π := Perm.full) (f := fun l => ptrMem.contents[l]?)
      (r := (gptr 0).add 8) (a := 8) (fun s => s.mem = ptrMem) (globOf ptrMem)
      (fun s h => by rw [h]) emp (fun _ _ _ _ => False) DivPost.total
      ⟨field_accessOK, fun _ h => h, rfl⟩ (fun _ _ => by rw [ptrAns_stored]; exact nofun)) s₁ := by
  intro _ _
  obtain ⟨k, hk, hs, hl⟩ : ∃ k, ptrMem.meta? 1 = some k ∧ k.size = 16 ∧ k.live = .alive := by
    cases h : ptrMem.meta? 1 with
    | none => exact absurd h (by decide +kernel)
    | some k =>
      have e : (ptrMem.meta? 1).map (fun k => (k.size, k.live)) = some (16, .alive) := by
        decide +kernel
      rw [h] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      exact ⟨k, rfl, e.1, e.2⟩
  refine ⟨globalsMem_wf _ _, own_pure_and rfl (own_sep_emp (own_ownCells (fun l hl => ?_)
    (fun b hb => ⟨k, by rw [← hb]; exact hk, hl⟩)))⟩
  obtain ⟨h1, -, h3⟩ := hl
  refine ⟨h1.symm, k, by rw [h1]; exact hk, ?_⟩
  rw [hs]
  have : ((gptr 0).add 8).off.toNat = 8 := by decide
  omega

end

end LLVM2Lean.Tests.IR.Own.PtrLoad

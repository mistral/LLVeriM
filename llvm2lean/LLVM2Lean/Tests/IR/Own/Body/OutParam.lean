import LLVM2Lean.Tests.IR.Logic.Nested
import LLVM2Lean.Tests.IR.Own.Initializes
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyWalk

/-!
# An `initializes` out-parameter in body mode

`mkpt` (`LLVM2Lean/Tests/IR/Logic/Nested.lean`, Clang `-O1`) stores its two `i32` arguments through its
`initializes((0, 8))` out-parameter `%p`, one block. Walked by `llvm_bwalk` in body mode: each
store's effect check moves the facts from `OutInv` with its bytes unmarked to `OutInv` with them
marked (`body_checkStore_polTo`), each store fills its cells of the guarded destination
(`body_store_ownOutAt`), the exit finalises (`body_finalizeInit_kept`) and pops
(`body_popFrame_keptG`). The contract is `mk_body`'s statement, proved again from the body.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp LLVM2Lean.Tests.IR.Logic.Nested

namespace LLVM2Lean.Tests.IR.Own.Body.OutParam

local instance : Who := Who.main

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

/-- The cut map: the entry, nothing marked, the destination owned whatever it holds. -/
abbrev cutO (s₀ : St) (m₀ : Mem) (p : Ptr) (x y : BitVec 32) (f : BlockId × Nat → Option Byte)
    (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)]) ∧
    Body stL R [ownOutG m₀ 32 p 4 2 f] (MI s₀ p []) s

/-- The cells after both stores. -/
abbrev cells2 (p : Ptr) (x y : BitVec 32) (f : BlockId × Nat → Option Byte) :
    BlockId × Nat → Option Byte :=
  storeCells (p.add 4) (.int 32) (.int 32 (.val y)) (storeCells p (.int 32) (.int 32 (.val x)) f)

attribute [local irreducible] Ptr.add in
/-- **`mkpt`'s block in body mode**, at the frame `R`. -/
theorem blk0 (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) (R : LProp) :
    ⦃fun _ s _ => Body stL R [ownOutG m₀ 32 p 4 2 f] (MI s₀ p []) s⦄
      fnBody {} mkMod (Module.call {} mkMod) 0 mkMod.f0
        (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret .unit ∧ KeptG s₀ s) ∧ ownOutG m₀ 32 p 4 2 (cells2 p x y f) r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)])⌝ ⊓
        cutO s₀ m₀ p x y f R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  have ho' : (p.add 4).off.toNat = p.off.toNat + 4 := py_off p hnw
  have hs : (Ty.int 32).storeSize = 4 := rfl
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
  llvm_bwalk [LTriple.bodySpec0 (body_checkStore_polTo 0 (MI s₀ p []) (MI s₀ p (mkM1 p))
      DivPost.total) R [ownOutG m₀ 32 p 4 2 f],
    LTriple.bodySpecAtLit (body_store_ownOutAt (r := p) (v := .int 32 (.val x)) rfl
      (MI s₀ p (mkM1 p)) hG1 (OutInv.keep 0 s₀ 0 p _ (mkM1 p)) (by simp [Ty.admits]) rfl
      ⟨Nat.le_refl _, by omega⟩ DivPost.total) R
      [ownOutG m₀ 32 p 4 2 f] [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)]
      [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkStore_polTo 4 (MI s₀ p (mkM1 p)) (MI s₀ p (mkM2 p))
      DivPost.total) R [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)],
    LTriple.bodySpecAtLit (body_store_ownOutAt (r := p.add 4) (v := .int 32 (.val y)) rfl
      (MI s₀ p (mkM2 p)) hG2 (OutInv.keep 0 s₀ 0 p _ (mkM2 p)) (by simp [Ty.admits])
      (Ptr.add_blk p _) ⟨by rw [ho']; omega, by rw [ho', hs]; omega⟩ DivPost.total) R
      [ownOutG m₀ 32 p 4 2 (storeCells p (.int 32) (.int 32 (.val x)) f)]
      [ownOutG m₀ 32 p 4 2 (cells2 p x y f)] [] [] rfl rfl,
    LTriple.bodySpec0 (body_finalizeInit_kept 0 (MI s₀ p (mkM2 p))
      (fun _ h => h.finalizeQuiet (mkM2_covers p hnw)) DivPost.total) R
      [ownOutG m₀ 32 p 4 2 (cells2 p x y f)],
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (MI s₀ p (mkM2 p)) (fun _ h => h.inG)
      DivPost.total) R [ownOutG m₀ 32 p 4 2 (cells2 p x y f)]]
    using hroom, OutInv.top
  all_goals rename_i hb
  case vc1 => exact ⟨p, rfl, hpol1 _ hb.facts⟩
  case vc2 => exact hroom _ hb.facts (hb.head_fact fun _ h => h.1)
  case vc3 => exact ⟨_, rfl, hpol2 _ hb.facts⟩
  case vc4 => exact hb.toPost1 rfl

/-- **`mkpt`'s body over owned memory** (`mk_body`'s statement), from its block in body mode. -/
theorem mk_bodyB (s₀ : St) (m₀ : Mem) (hK₀ : GuardsKept m₀ s₀.mem) (p : Ptr)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) (hnw : p.off.toNat + 8 < 2 ^ 63) (x y : BitVec 32)
    (f : BlockId × Nat → Option Byte) :
    LTriple stL (runBM (fnBody {} mkMod (Module.call {} mkMod) 0 mkMod.f0)
        (0, #[.ptr (.val p), .int 32 (.val x), .int 32 (.val y)]))
      (fun _ s _ r => MI s₀ p [] s ∧ ownOutG m₀ 32 p 4 2 f r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
        ownIntsG m₀ 32 p Perm.full .write 4 [x, y] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (LTriple.runBM_body (L := stL) (Q := fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧
      ownOutG m₀ 32 p 4 2 (cells2 p x y f) r) (cutO s₀ m₀ p x y f) μ _
    (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩).conseq
    (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  · cases hj
    exact (blk0 s₀ m₀ hK₀ p hb₀ hnw x y f R).le_wp o s hi hb
  · rintro _ _ _ _ _ ⟨hv, hok, hr⟩
    refine ⟨hv, hok, ?_⟩
    change ownOut p (2 * (Ty.int 32).storeSize) (storeCells (py p) (.int 32) (.int 32 (.val y))
      (storeCells p (.int 32) (.int 32 (.val x)) f)) _ at hr
    rw [show 2 * (Ty.int 32).storeSize = (intBytes 32 [x, y]).length by simp [length_intBytes],
      ownOut_eq_ownArr (storeCells_i32_pair p hnw x y f)] at hr
    exact hr

/-- **The entry by the library lemma**: `mk_enter` (`Nested.lean`) from `OutInv.ofEntered`. -/
example (p : Ptr) (x y : BitVec 32) (s₀ : St) (hb : p.blk ≠ 0) (hc : s₀.CallerPasses p true)
    (hroot : rootsNeeded {} mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] = true) :
    MI s₀ (mkArg p s₀) []
      (enterR {} 0 mkMod.f0 {} [.ptr (.val p), .int 32 (.val x), .int 32 (.val y)] s₀).2 :=
  OutInv.ofEntered (EnteredR.enter (f := 0) s₀ hroot) (by rw [enterR_mem]; rfl) hc
    (p := mkArg p s₀) (acts := mkActs s₀) (fun _ hc => List.mem_cons_of_mem _ hc) rfl rfl (by root_simp [hb])
    (mk_shadow_params p hb x y s₀)

/-- **`mk_bodyB` applies at the concrete entry**: its statement is `mk_body`'s, so `mk_body`'s
`Applies` at `Initializes.lean`'s entry state is `mk_bodyB`'s too (checked by elaboration). -/
example : FVM.Memory.Applies (mk_bodyB LLVM2Lean.Tests.IR.Own.Initializes.s₁
      LLVM2Lean.Tests.IR.Own.Initializes.outMem (.refl _) (mkArg LLVM2Lean.Tests.IR.Own.Initializes.d
        LLVM2Lean.Tests.IR.Own.Initializes.s₁) (by decide) (by decide) 6 7
      fun l => LLVM2Lean.Tests.IR.Own.Initializes.outE.contents[l]?)
    (enterR {} 0 mkMod.f0 {} [.ptr (.val LLVM2Lean.Tests.IR.Own.Initializes.d), .int 32 (.val 6),
      .int 32 (.val 7)] LLVM2Lean.Tests.IR.Own.Initializes.s₁).2 :=
  LLVM2Lean.Tests.IR.Own.Initializes.mk_body_applies

#print axioms mk_bodyB

end LLVM2Lean.Tests.IR.Own.Body.OutParam

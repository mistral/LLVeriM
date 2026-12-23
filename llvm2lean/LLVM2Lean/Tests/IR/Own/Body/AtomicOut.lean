import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own
import LLVM2Lean.IR.Own.Atomic
import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.Concrete

/-!
# Atomics through a marked `initializes` parameter, off the fast path

`seta` receives `%p` as `initializes((0, 4))` (an `-O1` entry: rooted, a shadow of the parameter,
nothing marked). It stores `0` there (a plain store, which marks the four bytes), then `1` with an
atomic store, then adds one with an `atomicrmw`, both `monotonic`. In body mode:

* the plain store's check marks the bytes (`body_checkStore_polTo`, `ArgMark.polW`);
* the atomic store's check passes because its bytes are marked: the read verdict of marked bytes
  (`ArgMarked.polR`) says no unmarked `initializes` byte is read, and the write verdict marks them
  again (`atomPass_store_of`);
* the read-modify-write's check passes as its read of the marked bytes, then its write
  (`atomPass_rmw_of`);
* the destination is owned as a one-element `i32` slot at offset 0 (`slotI`), so the stores and
  the read-modify-write are the slot's specifications; the exit finalises nothing (every byte
  marked) and pops.

An atomic store before the plain one would have no verdict (`atomPass_store_unmarked`). The contract
applies at the state the call's entry makes (`seta_body_applies`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MemModel MProp

set_option experimental.vcgen true

namespace Tests.IR.Own.Body.AtomicOut

local instance : Who := Who.main

ll_def setaMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define void @seta(ptr noundef initializes((0, 4)) %p) {
entry:
  store i32 0, ptr %p, align 4
  store atomic i32 1, ptr %p monotonic, align 4
  %o = atomicrmw add ptr %p, i32 1 monotonic, align 4
  ret void
}
"

/-- The measure: one block, no jump. -/
def μ (_ : Label × Env) : Nat := 0

/-- The parameter's `initializes` range. -/
abbrev R4 (p : Ptr) : List (Nat × Nat) := [(p.off.toNat, 4)]

/-- The marks with `p`'s four bytes added once more. -/
abbrev mk (p : Ptr) (iv : List (Nat × Nat)) : List (Nat × Nat) :=
  (p.off.toNat, p.off.toNat + 4) :: iv

/-- **The facts of `seta`'s body**: inside the call from `s₀` with the out-parameter `p` marked
`iv` (`OutInv`), the top activation reading `p` as it is (no `writeonly`), `p`'s guards. -/
def OI (s₀ : St) (p : Ptr) (iv : List (Nat × Nat)) (s : St) : Prop :=
  OutInv 0 s₀ 0 p (R4 p) iv s ∧ (∀ a ∈ s.acts.head?, a.readsArg 0 = true) ∧
    AccessOK (glob (stL.get s)) p 4 4 .write ∧ AccessOK (glob (stL.get s)) p 4 4 .read

theorem OI.keep (s₀ : St) (p : Ptr) (iv : List (Nat × Nat)) :
    ∀ s m, OI s₀ p iv s → glob m = glob (stL.get s) → OI s₀ p iv (stL.set m s) :=
  fun s m ⟨h, hr, hw, hrd⟩ hg => ⟨OutInv.keep 0 s₀ 0 p _ iv s m h hg, hr,
    by show AccessOK (glob m) p 4 4 .write; rw [hg]; exact hw,
    by show AccessOK (glob m) p 4 4 .read; rw [hg]; exact hrd⟩

/-- A marked store keeps the facts, its bytes added to the marks. -/
theorem OI.mark {s₀ : St} {p : Ptr} {iv : List (Nat × Nat)} {s : St} (h : OI s₀ p iv s)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) : OI s₀ p (mk p iv) (s.markWriteAt p 4) := by
  obtain ⟨hm, -, -, -⟩ := markWriteAt_fields s p 4
  refine ⟨h.1.markWriteAt (by simp) hb₀ rfl rfl 4, ?_, ?_, ?_⟩
  · rw [markWriteAt_eq_via]; exact St.readsArg_markWriteVia h.2.1 _ 0 4
  · show AccessOK (glob (s.markWriteAt p 4).mem) p 4 4 .write; rw [hm]; exact h.2.2.1
  · show AccessOK (glob (s.markWriteAt p 4).mem) p 4 4 .read; rw [hm]; exact h.2.2.2

/-- **A store through `p` passes the policy**, marking its bytes. -/
theorem OI.polW {s₀ : St} {p : Ptr} {iv : List (Nat × Nat)} {s : St} (h : OI s₀ p iv s)
    (hb₀ : (s₀.mem.meta? p.blk).isSome = true) : PolPass (OI s₀ p (mk p iv)) s p 4 true :=
  h.1.mark.1.polW rfl rfl 4 (h.mark hb₀)

theorem ivMem_mk (p : Ptr) (iv : List (Nat × Nat)) (j : Nat) (hj : j < 4) :
    ivMem (p.off.toNat + j) (mk p iv) = true := by
  simp [ivMem]; omega

/-- **A read of `p`'s marked bytes passes the policy**, the state and any fact `Φ` unchanged. -/
theorem OI.polR {s₀ : St} {p : Ptr} {iv : List (Nat × Nat)} {s : St} (h : OI s₀ p (mk p iv) s)
    {Φ : St → Prop} (hΦ : Φ s) : PolPass Φ s p 4 false :=
  h.1.mark.polR h.2.1 rfl rfl (ivMem_mk p iv) hΦ

/-- **The atomic store's verdict**: its bytes marked, the atomic write passes. -/
theorem OI.atomStore {s₀ : St} {p : Ptr} {iv : List (Nat × Nat)} {s : St}
    (h : OI s₀ p (mk p iv) s) (hb₀ : (s₀.mem.meta? p.blk).isSome = true) :
    AtomPass (OI s₀ p (mk p (mk p iv))) s p 4 .store := by
  obtain ⟨_, _, _, hr, _⟩ := h.polR (Φ := fun _ => True) trivial
  exact atomPass_store_of (hr rfl).2 (h.polW hb₀)

/-- **The read-modify-write's verdict**: its read of the marked bytes, then its write. -/
theorem OI.atomRmw {s₀ : St} {p : Ptr} {iv : List (Nat × Nat)} {s : St}
    (h : OI s₀ p (mk p iv) s) (hb₀ : (s₀.mem.meta? p.blk).isSome = true) :
    AtomPass (OI s₀ p (mk p (mk p iv))) s p 4 .rmw :=
  atomPass_rmw_of (h.polR (h.polW hb₀))

theorem syncOK_monotonic (sc : SyncScope) (s : St) : SyncOK ⟨.monotonic, sc⟩ s := by
  simp [SyncOK, Atomic.maySync]

/-- The marks after the three accesses cover the range: the exit finalises nothing. -/
theorem covers3 (p : Ptr) (hnw : p.off.toNat + 4 ≤ 2 ^ 64) :
    ∀ r ∈ R4 p, r.1 + r.2 ≤ 2 ^ 64 ∧
      ∀ y, r.1 ≤ y → y < r.1 + r.2 → ivMem y (mk p (mk p (mk p []))) = true := by
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact ⟨hnw, fun y h1 h2 => by simp [ivMem]; omega⟩

/-- The cut map: the entry, nothing marked, the destination holding `y`. -/
abbrev cutA (s₀ : St) (p : Ptr) (y : BitVec 32) (R : LProp) : Label × Env → SemM.Assn St Event :=
  fun j _ s _ => j = (0, #[.ptr (.val p)]) ∧ Body stL R [slotI 32 p y] (OI s₀ p []) s

/-- **`seta`'s block in body mode**, at the frame `R`. -/
theorem blk0 (s₀ : St) (p : Ptr) (hb₀ : (s₀.mem.meta? p.blk).isSome = true)
    (hnw : p.off.toNat + 4 ≤ 2 ^ 64) (y : BitVec 32) (R : LProp) :
    ⦃fun _ s _ => Body stL R [slotI 32 p y] (OI s₀ p []) s⦄
      fnBody {} setaMod (Module.call {} setaMod) 0 setaMod.f0 (0, #[.ptr (.val p)])
    ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
        (v = .ret .unit ∧ KeptG s₀ s) ∧ slotI 32 p (1#32 + 1#32) r) (stL.get s);
      (fun j' => ⌜μ j' < μ (0, #[.ptr (.val p)])⌝ ⊓ cutA s₀ p y R j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧
          FVM.Memory.own (R ∗ fun _ => False) (stL.get s), DivPost.total))⦄ := by
  llvm_bwalk [LTriple.bodySpec0 (body_checkStore_polTo 0 (OI s₀ p []) (OI s₀ p (mk p []))
      DivPost.total) R [slotI 32 p y],
    LTriple.bodySpecAtLit (body_storeInt_slot (wd := 32) (by decide) y 0#32 (by decide)
      (OI s₀ p (mk p [])) (fun _ h => h.2.2.1) (OI.keep s₀ p _) DivPost.total) R
      [slotI 32 p y] [slotI 32 p 0#32] [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkInstEffect_atom _ _ (OI s₀ p (mk p []))
      (OI s₀ p (mk p (mk p []))) DivPost.total) R [slotI 32 p 0#32],
    LTriple.bodySpecAtLit (body_storeInt_slot (wd := 32) (by decide) 0#32 1#32 (by decide)
      (OI s₀ p (mk p (mk p []))) (fun _ h => h.2.2.1) (OI.keep s₀ p _) DivPost.total) R
      [slotI 32 p 0#32] [slotI 32 p 1#32] [] [] rfl rfl,
    LTriple.bodySpec0 (body_checkInstEffect_atom _ _ (OI s₀ p (mk p (mk p [])))
      (OI s₀ p (mk p (mk p (mk p [])))) DivPost.total) R [slotI 32 p 1#32],
    LTriple.bodySpecAtLit (body_rmwInt_slot (wd := 32) (a := 4) (by decide) 1#32 (by decide)
      (.int 32 (.val 1#32)) (some (1#32 + 1#32))
      (fun rs => rmwIntUpd_int (op := .add) (by decide) 32 1#32 1#32 rs)
      (OI s₀ p (mk p (mk p (mk p [])))) (fun _ h => h.2.2.1) (OI.keep s₀ p _) DivPost.total) R
      [slotI 32 p 1#32] [slotI 32 p (1#32 + 1#32)] [] [] rfl rfl,
    LTriple.bodySpec0 (body_finalizeInit_kept 0 (OI s₀ p (mk p (mk p (mk p []))))
      (fun _ h => h.1.finalizeQuiet (covers3 p hnw)) DivPost.total) R [slotI 32 p (1#32 + 1#32)],
    LTriple.bodySpec0 (body_popFrame_keptG s₀ (OI s₀ p (mk p (mk p (mk p [])))) (fun _ h => h.1.inG)
      DivPost.total) R [slotI 32 p (1#32 + 1#32)]]
    using OutInv.top
  all_goals rename_i hb
  case vc1 => exact ⟨p, rfl, hb.facts.polW hb₀⟩
  case vc2 => exact atomAt_of_atomPass rfl rfl (syncOK_monotonic _ _) (hb.facts.atomStore hb₀)
  case vc3 => exact atomAt_of_atomPass rfl rfl (syncOK_monotonic _ _) (hb.facts.atomRmw hb₀)
  case vc4 => exact hb.toPost1 rfl

/-- **`seta`'s body inside the call from `s₀`**: from the out-parameter with nothing marked and
its four bytes holding `y` (a slot at offset 0), the plain store marks them, the atomic store and
the read-modify-write pass the `initializes` rule, the bytes hold `2`, and the caller gets
`KeptG`; no UB, no divergence. -/
theorem seta_body (s₀ : St) (p : Ptr) (hb₀ : (s₀.mem.meta? p.blk).isSome = true)
    (hnw : p.off.toNat + 4 ≤ 2 ^ 64) (y : BitVec 32) :
    LTriple stL (runBM (fnBody {} setaMod (Module.call {} setaMod) 0 setaMod.f0)
        (0, #[.ptr (.val p)]))
      (fun _ s _ r => OI s₀ p [] s ∧ slotI 32 p y r)
      (fun v _ s _ r => (v = .ret .unit ∧ KeptG s₀ s) ∧ slotI 32 p (1#32 + 1#32) r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cutA s₀ p y) μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  cases hj
  exact (blk0 s₀ p hb₀ hnw y R).le_wp o s hi hb

/-! ## The entry -/

/-- The activations the entry prunes the argument's roots over. -/
abbrev setaActs (s₀ : St) : List Act := (setaMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

/-- The pointer `seta`'s body receives for the caller's `p`. -/
abbrev setaArg (p : Ptr) (s₀ : St) : Ptr :=
  { p.pruneRoots (setaActs s₀) with
    tags := .arg s₀.nextAct 0 .all :: (p.pruneRoots (setaActs s₀)).tags }

theorem seta_rootVals (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals {} setaMod.f0 {} [.ptr (.val p)] s₀ = [.ptr (.val (setaArg p s₀))] := by
  root_simp [hb, setaActs]

/-! ## The contract applies at the state the call enters -/

/-- A memory with one writable global block of two `i32`s, `[5, 7]`, aligned to 4. -/
def arrMem : Mem := globalsMem [.ints 32 [5, 7] 4]

/-- The block's start. -/
def a : Ptr := gptr 0

/-- The caller: that memory, no active function, no activation. -/
def s₁ : St := { mem := arrMem }

theorem hroot : rootsNeeded {} setaMod.f0 {} [.ptr (.val a)] = true := by
  root_simp [show a.blk ≠ 0 by decide]

/-- The state the call of `seta` from `s₁` enters: a frame pushed, `seta`'s activation with the
shadow of `%p` pushed, `%p` rooted. -/
abbrev sE : St := (enterR {} 0 setaMod.f0 {} [.ptr (.val a)] s₁).2

theorem sE_mem : sE.mem = pushMem {} 0 arrMem := by rw [enterR_mem]; rfl

/-- **The entered state is off the fast path** (the entry made a root). -/
theorem sE_not_fast : sE.accessFree = false := by
  rw [show sE = _ from congrArg Prod.snd (enterR_of_rooted s₁ hroot)]; rfl

/-- The entered activation's shadow of `%p`: on `a`'s block, over `[a, a + 4)`, nothing marked. -/
theorem seta_shadow :
    ∀ pr ∈ (rootAct {} setaMod.f0 {} [.ptr (.val a)] s₁).params,
      pr.idx = 0 → pr.blk = a.blk ∧ pr.inits = [(a.off.toNat, 4)] ∧ pr.marked = [] := by
  root_simp [show a.blk ≠ 0 by decide, a.off.isLt]

theorem oi_sE : OI s₁ (setaArg a s₁) [] sE := by
  have he := EnteredR.enter (f := 0) s₁ hroot
  refine ⟨OutInv.ofEntered he (by rw [enterR_mem]; rfl) (q := a) (p := setaArg a s₁) (keep := .all)
      (.of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl true)
      (acts := setaActs s₁) (fun _ h => List.mem_cons_of_mem _ h) rfl rfl
      (by root_simp [show a.blk ≠ 0 by decide]) seta_shadow, ?_, ?_, ?_⟩
  · intro x hx
    rw [he.acts] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    root_simp [show a.blk ≠ 0 by decide]
    rfl
  · show AccessOK (glob sE.mem) _ 4 4 .write
    rw [sE_mem]; decide +kernel
  · show AccessOK (glob sE.mem) _ 4 4 .read
    rw [sE_mem]; decide +kernel

/-- **`seta_body` applies at the state its call enters**, off the fast path, the destination
holding `5`. -/
theorem seta_body_applies :
    Applies (seta_body s₁ (setaArg a s₁) (by decide) (by decide) 5#32) sE :=
  fun _ _ => ⟨show sE.mem.Wf by
      rw [sE_mem]; exact (keptRel_pushMem (cfg := {}) (f := 0) (globalsMem_wf _ _) trivial).2.2,
    own_mono (fun _ h => ⟨oi_sE, rfl, h⟩)
      (show own (ownArr (setaArg a s₁) Perm.full (intBytes 32 [5#32])) sE.mem by
        rw [sE_mem]; exact own_ownArr_of_holds (by decide +kernel))⟩

/-- **An atomic store before the plain one has no verdict at the entered state**: its bytes are
not marked yet (`atomPass_store_unmarked`). -/
theorem atomic_first_no_verdict (Ψ : St → Prop) : ¬ AtomPass Ψ sE (setaArg a s₁) 4 .store :=
  atomPass_store_unmarked (by
    rw [show sE = _ from congrArg Prod.snd (enterR_of_rooted s₁ hroot)]; decide +kernel)

#print axioms seta_body
#print axioms seta_body_applies
#print axioms atomic_first_no_verdict

end Tests.IR.Own.Body.AtomicOut

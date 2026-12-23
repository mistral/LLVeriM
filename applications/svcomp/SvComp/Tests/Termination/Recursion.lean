import SvComp.TotalRules
import SvComp.Canonical
import LLVM2Lean.IR.Own.BodySlots

/-!
# Termination: a recursion on a nondeterministic argument

`void f(int n) { if (n > 0) f(n - 1); }`, called from `main` with `__VERIFIER_nondet_int()`.

Every block is walked over owned memory (`llvm_bwalk`). Each activation of `f` and `main` owns one
`i32` slot (`%2`, `%1`); the slots' facts are upstream's for a body inside a call
(`SlotsU`, `IR/Own/BodySlots.lean`: inside the call from `s₀`, the caller's blocks' guards kept)
with a bound on the alive blocks (`SF`: `AliveG`, the global part's `Mem.AliveWithin`), so that
every `alloca` finds an address (`oom` is a bad end for termination). A function that allocates
gives its caller back its stack and the guards of its blocks (`KeptA`), which keeps the caller's
slot across the call (`SlotsU.keptA`).

`f`'s contract (`f_call`) is proved once by the recursion rule on calls
(`SvComp.ltripleL_call_rec_keep_wf`) with the measure `n.toInt.toNat`: the recursive call's
argument `n - 1` (no signed overflow, `n > 0`) is smaller, a VC at the call site. The call asks for
room below the address bound: `k` alive blocks and `k + budget n ≤ 2 ^ 33`, one more block per
level of the recursion. `main`'s contract and the canonical target follow
(`bigStepTerminates_of_ltripleL`).
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
open MemModel

set_option experimental.vcgen true

namespace SvComp.Tests.Termination.Recursion

svcomp_def recMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"
define dso_local void @f(i32 noundef %0) {
  %2 = alloca i32, align 4
  store i32 %0, ptr %2, align 4
  %3 = load i32, ptr %2, align 4
  %4 = icmp sgt i32 %3, 0
  br i1 %4, label %5, label %8
5:
  %6 = load i32, ptr %2, align 4
  %7 = sub nsw i32 %6, 1
  call void @f(i32 noundef %7)
  br label %8
8:
  ret void
}
define dso_local i32 @main() {
  %1 = alloca i32, align 4
  store i32 0, ptr %1, align 4
  %2 = call i32 @__VERIFIER_nondet_int()
  call void @f(i32 noundef %2)
  ret i32 0
}
declare i32 @__VERIFIER_nondet_int()"

/-- The depth budget of a call of `f n`: one `alloca` per level of the recursion (`n` levels below
this one when `n > 0`, and this one). -/
def budget (n : BitVec 32) : Nat := n.toInt.toNat + 1

/-- The size each `alloca` asks. -/
abbrev n4 : Nat := (1#32).toNat * (Ty.int 32).allocSize

/-- What a function that allocates gives its caller back: its stack and the guards of its
blocks. -/
abbrev KeptA (s₀ s : St) : Prop := St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem

section
variable [Who]

/-- **The facts of a body's `i32` slots, with room for more**, inside the call of `g` from `s₀`:
upstream's slots' facts off the fast path (`SlotsU`), no activation restricting an untagged
pointer (`untaggedFree`, which every call made from the body asks), and at most `N` alive blocks
of positive size, each of at most 4 bytes (`AliveG`, the global part's `Mem.AliveWithin`). -/
def SF (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) (s : St) : Prop :=
  SlotsU g s₀ ps s ∧ s.untaggedFree = true ∧ AliveG N 4 (glob (stL.get s))

end

section
variable {w : Who}

/-- A bound on the alive blocks holds for every larger count. -/
theorem AliveG.count_mono {n n' S : Nat} {g : Glob} (h : AliveG n S g) (hn : n ≤ n') :
    AliveG n' S g :=
  ⟨Nat.le_trans h.1 hn, h.2⟩

theorem SF.mono {g : FnId} {s₀ : St} {N N' : Nat} {ps : List Ptr} {s : St} (h : SF g s₀ N ps s)
    (hN : N ≤ N') : SF g s₀ N' ps s :=
  ⟨h.1, h.2.1, AliveG.count_mono h.2.2 hN⟩

/-- A memory whose global part has the same frames and blocks keeps the slots' facts. -/
theorem SF.keepG {g : FnId} {s₀ : St} {N : Nat} {ps : List Ptr} {s : St} {m : Mem}
    (h : SF g s₀ N ps s) (hf : m.frames = s.mem.frames)
    (hb : (glob m).blocks = (glob (stL.get s)).blocks) : SF g s₀ N ps (stL.set m s) := by
  refine ⟨h.1.keepG hf hb, h.2.1, ?_⟩
  have ho : occG (glob (stL.get (stL.set m s))) = occG (glob (stL.get s)) := by
    show occG (glob m) = _; simp only [occG, hb]
  have h2 := h.2.2
  unfold AliveG at h2 ⊢
  rw [ho]; exact h2

/-- An oracle draw keeps the slots' facts. -/
theorem SF.bump {g : FnId} {s₀ : St} {N : Nat} {ps : List Ptr} {s : St} (c : ChoiceKind)
    (h : SF g s₀ N ps s) : SF g s₀ N ps (HasTicks.bump s c) :=
  ⟨h.1.bump c, h.2.1, h.2.2⟩

/-- The room an `alloca` of an `i32` slot needs below the address bound, with at most `N` alive
blocks. -/
theorem room32 {N : Nat} (hN : N ≤ 2 ^ 40) :
    max (alignOr (Ty.int 32) 4) 1 * ((1#32).toNat * (Ty.int 32).allocSize + 4 + 1) * (N + 1) +
      (1#32).toNat * (Ty.int 32).allocSize < Mem.layout.top := by
  have h1 : max (alignOr (Ty.int 32) 4) 1 * ((1#32).toNat * (Ty.int 32).allocSize + 4 + 1) = 36 := by
    decide
  have h2 : (1#32).toNat * (Ty.int 32).allocSize = 4 := by decide
  have h3 : Mem.layout.top = 2 ^ 47 := by decide
  rw [h1, h2, h3]; omega

/-- `chooseInt` under the slots' facts. -/
theorem body_chooseInt_f (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => (SF g s₀ N ps s ∧ True) ∧ F r)
      (fun _ _ s _ r => SF g s₀ N ps s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseInt (SF g s₀ N ps) (fun _ h => h.bump _) D F

/-- An environment answer under the slots' facts. -/
theorem body_chooseEnv_f (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) (D : DivPost Event)
    (F : LProp) :
    LTriple stL (chooseEnv : M Nat) (fun _ s _ r => (SF g s₀ N ps s ∧ True) ∧ F r)
      (fun _ _ s _ r => SF g s₀ N ps s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseEnv (SF g s₀ N ps) (fun _ h => h.bump _) D F

/-- The stack charge under the slots' facts (no stack budget in `semCfg`). -/
theorem body_stackCharge_f (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) {n : Nat}
    (D : DivPost Event) (F : LProp) :
    LTriple stL (stackWrite (Stack.charge semCfg.budget n) : M Unit)
      (fun _ s _ r => (SF g s₀ N ps s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ SF g s₀ N ps s) ∧ F r) (fun _ _ _ _ => False) D :=
  body_stackCharge (B := semCfg.budget) (SF g s₀ N ps) (SF g s₀ N ps) (fun _ _ _ h => nomatch h)
    (fun _ _ h hg => h.keepG (congrArg Glob.frames hg) (by rw [hg]; rfl)) D F

/-- **An `i32` slot's `alloca` that finds an address**: the new slot in front, one more alive block;
no `oom` (`triple_alloca_ok`, the room from `N ≤ 2 ^ 40`). -/
theorem body_allocaSlot_f (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) {c : Nat}
    (hN : N ≤ 2 ^ 40) (D : DivPost Event) (F : LProp) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca ((1#32).toNat * (Ty.int 32).allocSize)
        (alignOr (Ty.int 32) 4) false c) : M Ptr)
      (fun _ s _ r => (SF g s₀ N ps s ∧ True) ∧ F r)
      (fun p _ s _ r => SF g s₀ (N + 1) (p :: ps) s ∧
        (slotU p ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun _ _ _ r => False ∧ F r) D :=
  (ltripleL_noErr (body_allocaSlot (by decide) (SF g s₀ N ps) (fun p => SF g s₀ (N + 1) (p :: ps))
    (fun _ h => h.1.frames)
    (fun p s m' h hA => ⟨h.1.alloca (by decide) (by decide) (by decide) p s m' hA, h.2.1,
      h.2.2.allocaG hA (by decide)⟩) D F)
    (Φ := SF g s₀ N ps) ⟨fun o s hi h =>
      (triple_alloca_ok (by decide) (room32 hN)).le_wp o s hi ⟨h.1.frames, aliveG_iff.1 h.2.2⟩⟩).pre
    fun _ _ _ _ h => ⟨h, h.1.1⟩

/-- **The first store into an `i32` slot** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slotU_f {g : FnId} {s₀ : St} {N : Nat} {ps : List Ptr} {q : Ptr}
    (x : BitVec 32) (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SF g s₀ N ps s ∧ q ∈ ps) ∧
        (slotU q ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SF g s₀ N ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SF g s₀ N ps)
      (fun _ h => (h.1.acc q hq).1)
      (fun _ _ h hg => h.keepG (congrArg Glob.frames hg) (congrArg Glob.blocks hg)) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A load from an `i32` slot holding `x`** under the slots' facts (`q ∈ ps`). -/
theorem body_loadInt32_slot_f {g : FnId} {s₀ : St} {N : Nat} {ps : List Ptr} {q : Ptr}
    (x : BitVec 32) (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4)
      (fun _ s _ r => (SF g s₀ N ps s ∧ q ∈ ps) ∧ (slotI 32 q x ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val x) ∧ SF g s₀ N ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SF g s₀ N ps)
      (fun _ h => (h.1.acc q hq).2) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **The `ret`'s frame pop inside a call that allocated**, with the alive-blocks bound: the
caller's stack and its blocks' guards (`triple_popFrame_keptA`), and the bound kept (the pop frees
the frame's blocks). -/
theorem triple_popFrame_keptAW {g : FnId} (s₀ : St) (N : Nat) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit)
      (fun _ s _ => InCallR g s₀ s ∧ GuardsKept s₀.mem s.mem ∧ s.mem.AliveWithin N 4)
      (fun _ _ s _ => KeptA s₀ s ∧ s.mem.AliveWithin N 4) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h ⟨hs, hg, ha⟩ => ?_⟩
  apply (Spec.popFrame (fun _ _ s' _ => KeptA s₀ s' ∧ s'.mem.AliveWithin N 4)
    (fun _ _ _ => True, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  have hne : s.mem.frames ≠ [] := by
    intro he; have := hs.usedAt; rw [he] at this; cases this
  obtain ⟨m', hm⟩ : ∃ m', s.mem.popFrame = .ok m' := by
    unfold Mem.popFrame
    cases hf : s.mem.frames with
    | nil => exact absurd hf hne
    | cons fr frs => exact ⟨_, rfl⟩
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  exact ⟨⟨hs.exit hm, hg.trans (GuardsKept.popFrame hm)⟩, ha.popFrame hm⟩

/-- **The `ret`'s pop of the slots `ps`** (their atoms `Ds`) under their facts: the records freed,
the slots dropped, and the caller gets `KeptA s₀` with the alive-blocks bound. -/
theorem body_popFrame_f (g : FnId) (s₀ : St) (N : Nat) (ps : List Ptr) (Ds : List LProp)
    (hD : SlotsRec Ds (ps.map Ptr.blk)) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ r => (SF g s₀ N ps s ∧ True) ∧ (sepList Ds ∗ F) r)
      (fun _ _ s _ r => (KeptA s₀ s ∧ s.mem.AliveWithin N 4) ∧ ((fun _ => True) ∗ F) r)
      (fun _ _ _ _ => False) D :=
  ((body_popFrame_slots Ds (ps.map Ptr.blk) (SF g s₀ N ps) (fun _ => True)
    (fun _ h => sepL_slots_recsPt hD h.1.nodup) (fun _ h => h.1.owns) (fun _ _ _ _ _ => trivial)
    D F).andTriple (D' := D) (triple_popFrame_keptAW (g := g) s₀ N D)).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨⟨h, hr⟩, h.1.1.inCall, h.1.1.guards, aliveG_iff.1 h.1.2.2⟩)
    (fun _ _ _ _ _ ⟨⟨_, hr⟩, hk⟩ => ⟨hk, hr⟩) (fun _ _ _ _ h => h)

/-- **The slots' facts at a body's entry**, no slot yet: entered with no `memory(...)` attribute
from a state with no activation restricting an untagged pointer and at most `N` alive blocks. -/
theorem sf_enter (g : FnId) (a : FnAttrs) (ha : a.mem = {}) {s₀ : St} {N : Nat}
    (hu : s₀.untaggedFree = true) (haw : s₀.mem.AliveWithin N 4) :
    SF g s₀ N [] (enterSt semCfg g a s₀) := by
  have hu' := untaggedFree_enterSt (cfg := semCfg) (f := g) hu a ha
  refine ⟨⟨⟨⟨rfl, rfl, rfl, id, rfl, rfl⟩, rfl, Nat.le_refl _⟩, GuardsKept.of_blocks rfl,
    passesStack_of_untaggedFree hu' _, ⟨_, _, rfl, rfl⟩, List.nodup_nil, (fun _ h => nomatch h),
    (fun _ h => nomatch h)⟩, hu', aliveG_iff.2 (haw.of_blocks rfl)⟩

end

/-! ## `f`'s contract -/

/-- A logical call `f(n)`: its argument, the alive blocks `k` of the caller, the call site's
types. -/
structure Arg where
  n : BitVec 32
  k : Nat
  tys : List Ty

/-- The call of a logical call. -/
abbrev tgt (a : Arg) : CallTarget := ⟨.fn 0, [.int 32 (.val a.n)], a.tys, {}⟩

/-- The caller's facts at a call `f(n)` with `k` alive blocks: the active functions the module's,
no activation restricting an untagged pointer, room below the address bound for the recursion. -/
def Pre (a : Arg) (s : St) : Prop :=
  activeOK recMod s ∧ s.untaggedFree = true ∧ s.mem.AliveWithin a.k 4 ∧ a.k + budget a.n ≤ 2 ^ 33

/-- What the call leaves its caller: its stack, its blocks' guards, at most `k + budget n` alive
blocks. -/
def RelF (n : BitVec 32) (k : Nat) (s₀ s : St) : Prop :=
  KeptA s₀ s ∧ s.mem.AliveWithin (k + budget n) 4

/-- Blocks in order: entry, the recursive call, the exit. -/
def μb : Label × Env → Nat
  | (0, _) => 2
  | (1, _) => 1
  | _ => 0

section
variable [Who]

/-- `f n`'s cut map inside the call from `s₀` (`k` alive blocks there), at the frame `R`: the
entry, no slot; the block of the recursive call (`n > 0`, the slot of `%2` holding `n`, one more
alive block); the exit (the slot holding some value, at most `k + budget n` alive blocks). The
last atom is the callee's empty resource. -/
def cut (s₀ : St) (n : BitVec 32) (k : Nat) (R : LProp) : Label × Env → SemM.Assn St Event
  | (0, ρ), _, s, _ => ρ = #[.int 32 (.val n)] ∧ Body stL R [MProp.emp] (SF 0 s₀ k []) s
  | (1, ρ), _, s, _ => ∃ q c, ρ = #[.int 32 (.val n), .ptr (.val q), .unit, .int 32 (.val n), c] ∧
      0 < n.toInt ∧ Body stL R [slotI 32 q n, MProp.emp] (SF 0 s₀ (k + 1) [q]) s
  | (2, _), _, s, _ => ∃ q x,
      Body stL R [slotI 32 q x, MProp.emp] (SF 0 s₀ (k + budget n) [q]) s
  | _, _, _, _ => False

/-- A block of `f n` in body mode, from `P`: it returns `void` with `RelF n k s₀`, or jumps into the
cut map with the measure down; no error, no divergence. -/
abbrev BB (s₀ : St) (n : BitVec 32) (k : Nat) (R : LProp) (P : SemM.Assn St Event) (l : Label)
    (ρ : Env) : Prop :=
  ⦃P⦄ fnBody semCfg recMod (call termConfig recMod) 0 recMod.f0 (l, ρ)
  ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
      (v = .ret .unit ∧ RelF n k s₀ s) ∧ MProp.emp r) (stL.get s);
    (fun j' => ⌜μb j' < μb (l, ρ)⌝ ⊓ cut s₀ n k R j',
      (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
        DivPost.total))⦄

end

section
variable {w : Who}

/-- Inside the call of `f` or `main`, the active functions are the module's. -/
theorem activeOK_in {g : FnId} (hg : g < 2) {s₀ s : St} {ps : List Ptr} (h : SlotsU g s₀ ps s)
    (ha : activeOK recMod s₀) : activeOK recMod s := fun g' hg' => by
  rw [h.inCall.active_eq] at hg'
  rcases List.mem_cons.mp hg' with rfl | hg'
  · exact hg
  · exact ha g' hg'

/-- `n - 1` for `n > 0`: no signed overflow, one less. -/
theorem sub_one {n : BitVec 32} (hn : 0 < n.toInt) :
    n.ssubOverflow 1#32 = false ∧ (n - 1#32).toInt = n.toInt - 1 := by
  have h1 : (1#32).toInt = 1 := by decide
  have hov : n.ssubOverflow 1#32 = false := by
    have : n.toInt < 2 ^ 31 := BitVec.toInt_lt
    simp only [BitVec.ssubOverflow, h1, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  exact ⟨hov, by rw [BitVec.toInt_sub_of_not_ssubOverflow (by simp [hov]), h1]⟩

/-- **The recursive call `f(n - 1)` in the body view's shape**: from the slots' facts with `k + 1`
alive blocks, by the contract assumed for the smaller argument, the slots' facts again with at most
`k + budget n` alive blocks. -/
theorem body_call_rec (s₀ : St) (n : BitVec 32) (k : Nat) (q : Ptr) (hn : 0 < n.toInt)
    (ha : activeOK recMod s₀) (hk : k + budget n ≤ 2 ^ 33)
    (hC : ∀ tys, CallSpec (call termConfig recMod (tgt ⟨n - 1#32, k + 1, tys⟩))
      (fun s => (n - 1#32).toInt.toNat < n.toInt.toNat ∧ Pre ⟨n - 1#32, k + 1, tys⟩ s)
      (fun v => v = .ret .unit) (RelF (n - 1#32) (k + 1)) MProp.emp (fun _ => MProp.emp)
      DivPost.total)
    (tys : List Ty) (s₁ : St) (h₁ : SF 0 s₀ (k + 1) [q] s₁) (_ : True) :
    LTriple stL (call termConfig recMod ⟨.fn 0, [.int 32 (.val (n - 1#32))], tys, {}⟩ : M Ret)
      (fun _ s _ r => s = s₁ ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ SF 0 s₀ (k + budget n) [q] s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  obtain ⟨-, hsub⟩ := sub_one hn
  have hb : budget (n - 1#32) + 1 = budget n := by simp only [budget, hsub]; omega
  refine (hC tys s₁).conseq (fun _ s _ _ ⟨hs, hr⟩ => ?_) (fun _ _ s _ _ ⟨⟨hv, hk', haw⟩, hr⟩ => ?_)
    (fun _ _ _ _ h => h)
  · subst hs
    exact ⟨⟨rfl, by rw [hsub]; omega, activeOK_in (by decide) h₁.1 ha, h₁.2.1,
      aliveG_iff.1 h₁.2.2, by dsimp only; omega⟩, hr⟩
  · refine ⟨⟨hv, h₁.1.keptA hk', (keptA_untaggedFree hk').trans h₁.2.1, aliveG_iff.2 ?_⟩, hr⟩
    exact haw.mono (by omega) (Nat.le_refl _)

end

section
variable {w : Who}

/-! ### `f`'s blocks -/

/-- The entry: the slot of `%2` allocated (one more alive block), `n` stored, loaded back, the test
`n > 0`, to the recursive block or the exit. -/
theorem blk0 (s₀ : St) (n : BitVec 32) (k : Nat) (R : LProp) (hk : k + budget n ≤ 2 ^ 33) :
    BB s₀ n k R (fun _ s _ => Body stL R [MProp.emp] (SF 0 s₀ k []) s) 0 #[.int 32 (.val n)] := by
  have hk40 : k ≤ 2 ^ 40 := by unfold budget at hk; omega
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_f 0 s₀ _ _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_f 0 s₀ _ _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_f (w := w) 0 s₀ k _ hk40 DivPost.total) R _ _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h.elim),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_f (g := 0) (s₀ := s₀) n DivPost.total) R
      [slotU _ n4, MProp.emp] [slotI 32 _ n, MProp.emp] [] [MProp.emp] rfl rfl,
    LTriple.bodySpecAtLit (body_loadInt32_slot_f (g := 0) (s₀ := s₀) n DivPost.total) R
      [slotI 32 _ n, MProp.emp] [slotI 32 _ n, MProp.emp] [] [MProp.emp] rfl rfl]
  all_goals rename_i hb
  all_goals first
    | exact hb.facts.1.effectOK (by simp) rfl _
    | (simp [μb]; done)
    | skip
  case vc6 =>
    rename_i hB
    refine ⟨_, Val.int 1 (ICmpPred.sgt.eval false (.val n) (.val 0#32)), ?_, ?_, hB⟩
    · simp only [Env.jump, List.append_nil]; rfl
    · simpa [BitVec.slt_iff_toInt_lt] using hb
  case vc8 =>
    rename_i hB
    exact ⟨_, _, hB.wf, hB.own, hB.facts.mono (by simp only [budget]; omega)⟩

/-- The recursive block: `n` loaded back, `n - 1` (`sub nsw`: no overflow for `n > 0`), the call
`f(n - 1)` through the contract assumed for the smaller argument (`body_call_rec`), to the exit. -/
theorem blk1 (s₀ : St) (n : BitVec 32) (k : Nat) (R : LProp) (q : Ptr) (c : Val) (hn : 0 < n.toInt)
    (ha : activeOK recMod s₀) (hk : k + budget n ≤ 2 ^ 33)
    (hC : ∀ tys, CallSpec (call termConfig recMod (tgt ⟨n - 1#32, k + 1, tys⟩))
      (fun s => (n - 1#32).toInt.toNat < n.toInt.toNat ∧ Pre ⟨n - 1#32, k + 1, tys⟩ s)
      (fun v => v = .ret .unit) (RelF (n - 1#32) (k + 1)) MProp.emp (fun _ => MProp.emp)
      DivPost.total) :
    BB s₀ n k R (fun _ s _ => Body stL R [slotI 32 q n, MProp.emp] (SF 0 s₀ (k + 1) [q]) s) 1
      #[.int 32 (.val n), .ptr (.val q), .unit, .int 32 (.val n), c] := by
  have hov := (sub_one hn).1
  llvm_bwalk [LTriple.bodySpecAtLit (body_loadInt32_slot_f (g := 0) (s₀ := s₀) n DivPost.total) R
      [slotI 32 q n, MProp.emp] [slotI 32 q n, MProp.emp] [] [MProp.emp] rfl rfl,
    LTriple.bodySpecCallAtLit (body_call_rec s₀ n k q hn ha hk hC _) R
      [slotI 32 q n, MProp.emp] [slotI 32 q n, MProp.emp] [slotI 32 q n] [] rfl rfl _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h)]
    using hov, fun vs => fn_late (m := recMod) (f := 0) vs rfl
  all_goals rename_i hb
  all_goals first
    | exact hb.facts.1.effectOK (by simp) rfl _
    | (simp [μb]; done)
    | exact ⟨q, n, hb⟩

/-- The exit: `ret void`, the slot popped; the caller gets its stack, its blocks' guards and at most
`k + budget n` alive blocks. -/
theorem blk2 (s₀ : St) (n : BitVec 32) (k : Nat) (R : LProp) (q : Ptr) (x : BitVec 32) (ρ : Env) :
    BB s₀ n k R (fun _ s _ => Body stL R [slotI 32 q x, MProp.emp] (SF 0 s₀ (k + budget n) [q]) s)
      2 ρ := by
  llvm_bwalk [LTriple.bodySpecDropLit (body_popFrame_f 0 s₀ (k + budget n) [q] [slotI 32 q x]
      ⟨slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 q x, MProp.emp] [MProp.emp] [] [MProp.emp] rfl rfl]
  rename_i hb; exact hb.toPost1 rfl

end

section
variable {w : Who}

/-- **`f`'s body inside the call from `s₀`** (`k` alive blocks there), given the contract of the
call on `n - 1`: it returns, gives the caller its stack and its blocks' guards back, with at most
`k + budget n` alive blocks. In body mode (`LTriple.runBM_body`). -/
theorem f_body (s₀ : St) (n : BitVec 32) (k : Nat) (ha : activeOK recMod s₀)
    (hk : k + budget n ≤ 2 ^ 33)
    (hC : ∀ tys, CallSpec (call termConfig recMod (tgt ⟨n - 1#32, k + 1, tys⟩))
      (fun s => (n - 1#32).toInt.toNat < n.toInt.toNat ∧ Pre ⟨n - 1#32, k + 1, tys⟩ s)
      (fun v => v = .ret .unit) (RelF (n - 1#32) (k + 1)) MProp.emp (fun _ => MProp.emp)
      DivPost.total) :
    LTriple stL (runBM (fnBody semCfg recMod (call termConfig recMod) 0 recMod.f0)
        (0, #[.int 32 (.val n)]))
      (fun _ s _ r => SF 0 s₀ k [] s ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ RelF n k s₀ s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (cut s₀ n k) μb _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ => subst hρ; exact (blk0 s₀ n k R hk).le_wp o s hi hb
  | 1, ⟨q, c, hρ, hn, hb⟩ => subst hρ; exact (blk1 s₀ n k R q c hn ha hk hC).le_wp o s hi hb
  | 2, ⟨q, x, hb⟩ => exact (blk2 s₀ n k R q x ρ).le_wp o s hi hb

/-- **`f`'s contract at every argument**, by the recursion rule on calls with the measure
`n.toInt.toNat` (`SvComp.ltripleL_call_rec_keep_wf`): from a caller state whose active functions
are the module's, with no activation restricting an untagged pointer and at most `k` alive blocks,
with `k + budget n ≤ 2 ^ 33`, the call `f(n)` returns and gives the caller its stack and its blocks'
guards back, with at most `k + budget n` alive blocks; no error (no `oom`, no UB), no divergence. -/
theorem f_call : ∀ a : Arg, CallSpec (call termConfig recMod (tgt a)) (Pre a)
    (fun v => v = .ret .unit) (RelF a.n a.k) MProp.emp (fun _ => MProp.emp) DivPost.total :=
  ltripleL_call_rec_keep_wf (InvImage.wf (fun a : Arg => a.n.toInt.toNat) Nat.lt_wfRel.wf)
    termConfig recMod tgt id Pre (fun _ v => v = .ret .unit) (fun a => RelF a.n a.k)
    (fun _ => MProp.emp) (fun _ _ => MProp.emp)
    fun ⟨n, k, tys⟩ hC s₀ => by
      dsimp only at hC ⊢
      refine ltripleL_call_of_body (cfg := termConfig) rfl (f := 0) (fn := recMod.f0) rfl rfl
        (unmonitored_term _ _) (A := fun s => s = s₀ ∧ Pre ⟨n, k, tys⟩ s)
        (fun _ ⟨_, ha, _⟩ => ⟨NorecOK.of_module rfl ha, .cons (Or.inl rfl) (.nil _ _), trivial⟩) ?_
      rintro s₁ ⟨rfl, ha, hu, haw, hk⟩
      rw [enterR_of_unrooted s₁ rfl]
      exact (f_body s₁ n k ha hk fun tys' => hC ⟨n - 1#32, k + 1, tys'⟩).pre
        fun _ _ _ _ ⟨hs, he⟩ => ⟨hs ▸ sf_enter 0 _ rfl hu haw, he⟩


/-! ## `main` -/

/-- **The call `f(x)` from `main`** in the body view's shape: from `main`'s slots' facts with one
alive block (its slot), by `f_call` at `k = 1` (room: `1 + budget x ≤ 2 ^ 33` for every `x`), the
slots' facts again with at most `1 + budget x` alive blocks. -/
theorem body_call_main (s₀ : St) (ha : activeOK recMod s₀) (x : BitVec 32) (tys : List Ty)
    (p : Ptr) (s₁ : St) (h₁ : SF 1 s₀ 1 [p] s₁) (_ : True) :
    LTriple stL (call termConfig recMod ⟨.fn 0, [.int 32 (.val x)], tys, {}⟩ : M Ret)
      (fun _ s _ r => s = s₁ ∧ MProp.emp r)
      (fun v _ s _ r => (v = .ret .unit ∧ SF 1 s₀ (1 + budget x) [p] s) ∧ MProp.emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hb : 1 + budget x ≤ 2 ^ 33 := by
    have : x.toInt < 2 ^ 31 := BitVec.toInt_lt
    simp only [budget]; omega
  refine (f_call ⟨x, 1, tys⟩ s₁).conseq (fun _ s _ _ ⟨hs, hr⟩ => ?_)
    (fun _ _ s _ _ ⟨⟨hv, hk', haw⟩, hr⟩ => ?_) (fun _ _ _ _ h => h)
  · subst hs
    exact ⟨⟨rfl, activeOK_in (by decide) h₁.1 ha, h₁.2.1, aliveG_iff.1 h₁.2.2, hb⟩, hr⟩
  · exact ⟨⟨hv, h₁.1.keptA hk', (keptA_untaggedFree hk').trans h₁.2.1, aliveG_iff.2 haw⟩, hr⟩

/-- **`main`'s one block** inside the call from `s₀`: the slot of `%1` allocated and set to 0, the
nondet input `x` (`Spec.call_nondet_wp`, its answer `body_chooseEnv_f`), the call `f(x)`
(`body_call_main`), the `ret`. -/
theorem main_blk (s₀ : St) (ha : activeOK recMod s₀) (R : LProp)
    (J : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s _ => Body stL R [MProp.emp] (SF 1 s₀ 0 []) s⦄
      fnBody semCfg recMod (call termConfig recMod) 1 recMod.f1 (0, #[])
    ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => True) (stL.get s);
      (fun j' => ⌜0 < 0⌝ ⊓ J j',
        (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
          DivPost.total))⦄ := by
  llvm_bwalk [LTriple.bodySpec0V (body_chooseInt_f 1 s₀ _ _ DivPost.total) R _,
    LTriple.bodySpec0 (body_stackCharge_f 1 s₀ _ _ DivPost.total) R _,
    LTriple.bodySpecNew (body_allocaSlot_f (w := w) 1 s₀ 0 _ (by decide) DivPost.total) R _ _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h.elim),
    LTriple.bodySpecAtLit (body_storeInt32_slotU_f (g := 1) (s₀ := s₀) 0 DivPost.total) R
      [slotU _ n4, MProp.emp] [slotI 32 _ 0, MProp.emp] [] [MProp.emp] rfl rfl,
    Spec.call_nondet_wp (wd := 32),
    LTriple.bodySpec0V (body_chooseEnv_f 1 s₀ _ _ DivPost.total) R _,
    LTriple.bodySpecCallAtLit (body_call_main s₀ ha _ _ _) R
      [slotI 32 _ 0, MProp.emp] [slotI 32 _ 0, MProp.emp] [slotI 32 _ 0] [] rfl rfl _
      (fun _ _ _ _ => False) (fun _ _ _ _ h => h),
    LTriple.bodySpecDropLit (body_popFrame_f 1 s₀ _ [_] [slotI 32 _ 0]
      ⟨slotI_rec _ _ _, trivial⟩ DivPost.total) R
      [slotI 32 _ 0, MProp.emp] [MProp.emp] [] [MProp.emp] rfl rfl]
    using nondet_late (m := recMod) (d := 0) rfl, fun vs => fn_late (m := recMod) (f := 0) vs rfl
  all_goals first
    | rfl
    | (rename_i hb; exact hb.facts.1.effectOK (by simp) rfl _)
    | (simp; done)
    | (rename_i hb; exact ⟨hb.wf, own_mono (sep_mono fun _ _ => trivial) hb.own⟩)

/-- **`main`'s body inside the call from `s₀`**, in body mode: it returns; no error (no `oom`, no
UB), no divergence. -/
theorem main_body (s₀ : St) (ha : activeOK recMod s₀) :
    LTriple stL (runBM (fnBody semCfg recMod (call termConfig recMod) 1 recMod.f1) (0, #[]))
      (fun _ s _ r => SF 1 s₀ 0 [] s ∧ MProp.emp r) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ => False) DivPost.total := by
  refine LTriple.runBM_body (fun R j _ s _ => j = (0, #[]) ∧ Body stL R [MProp.emp] (SF 1 s₀ 0 []) s)
    (fun _ => 0) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre1 h⟩) fun R j => ⟨fun o s hi ⟨hj, hb⟩ => ?_⟩
  subst hj
  exact (main_blk s₀ ha R _).le_wp o s hi hb

/-- **The canonical termination target for a recursion on a nondeterministic argument**:
`f(n)` calls `f(n - 1)` while `n > 0`, every oracle's choice of `n` terminates. -/
theorem rec_terminates :
    CanonicalProperty { property := .termination, target := "" } recMod :=
  canonicalProperty_of_bigStepTerminates rfl
    (bigStepTerminates_of_ltripleL (I := InitNoGlobals) (admit_of_toOption (by decide +kernel))
      (init_noGlobals rfl rfl)
      (ltripleL_main_of_body (cfg := termConfig) rfl recMod.get_f1 rfl rfl rfl
        (fun _ hs => by simp [hs.active])
        fun s₀ hs₀ => (main_body s₀ (fun g hg => by rw [hs₀.active] at hg; cases hg)).pre
          fun _ s _ r ⟨hs, hr⟩ => ⟨hs ▸ sf_enter 1 _ rfl
            (by simp [StG.untaggedFree, hs₀.acts])
            (hs₀.alive.mono (Nat.le_refl _) (by decide)), hr⟩))

end

end SvComp.Tests.Termination.Recursion

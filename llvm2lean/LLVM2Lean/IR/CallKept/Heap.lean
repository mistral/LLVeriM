import LLVM2Lean.IR.CallKept.Logic
import LLVM2Lean.IR.Spec.MemModel.Split
import LLVM2Lean.IR.Memory.Model.HeapSep

/-!
# What a whole call keeps, over the heap and the thread's stack; the call rule through `heapL`

The instance's global part is the heap's (`HGlob`, `IR/Memory/Model/Heap.lean`), and
the frames, `used`, `peak` and `copies` are the thread's stack (docs: what LLVM2Lean takes from FVM,
"A stack per thread beside the shared part"). `CallKept` (`IR/CallKept/Defs.lean`) relates
the global parts of the whole memory at a call's start and end; over the split it is a relation on
the heap's global part and the stack (`CallKeptH`, `callKept_iff`):

* of the heap: the rely `HGRel`, and the visible blocks stay visible;
* of the stack: the frames and `used` come back, and `peak` grows. `GRel.unowned` follows from
  the frames coming back (the owned blocks are the same), so it is not a clause.

`Module.call_kept` gives `CallKeptH` for every call: a call keeps every `CallStableH` fact
(`Module.call_stableH`). **The call rule through `heapL`** (`Module.call_rule_heap`): a local triple
of a call through the heap lens carries a fact on the heap's global part and the thread's stack
that `CallKeptH` keeps (`CallStableH`); its two instances are the access guard
(`Module.call_rule_heap_accessOK`, on the heap alone) and `alloca`'s guard
(`Module.call_rule_heap_frames_ne_nil`, on the stack alone).

**From `stL` to `heapL`** (`LTriple.heapL_of_stL`): a local triple through the whole memory's lens
is one through the heap lens, with the joint invariant `HJ` of the heap and the thread's stack
added to its assertions: `Mem.Wf` of the memory is the heap invariant and `HJ` (`wf_iff_split`),
and the two instances see the same cells and records. So every triple of the sequential logic,
a call's included, gives one for the call rule over the heap (`Module.call_rule_heap_of_stL`).

These are statements about one thread's run of a call, as `Module.call_kept` is: in a pool, other
threads' steps interleave with a call's, and what they may do to the heap is the pool's rely
(docs: threads and GPU launches, "The pool logic on LLVM threads"), not stated here.
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR
variable {w : Who}

/-- The heap's global part and the stack of a memory's global part. -/
def Glob.hglob (g : Glob) : HGlob := ⟨g.blocks⟩

/-- The stack held in a memory's global part. -/
def Glob.stack (g : Glob) : Stack := ⟨g.frames, g.used, g.peak, g.copies⟩

@[simp] theorem toGlob_hglob_stack (g : Glob) : g.hglob.toGlob g.stack = g := rfl

/-- **What a whole call keeps, over the heap and the stack** (module docstring). -/
structure CallKeptH (g : HGlob) (k : Stack) (g' : HGlob) (k' : Stack) : Prop where
  /-- The rely of the heap. -/
  grel : HGRel g g'
  /-- The callee popped exactly the frames it pushed. -/
  frames : k'.frames = k.frames
  /-- `popFrame` restored the stack bytes charged. -/
  used : k'.used = k.used
  /-- The high-water mark only grows. -/
  peak : k.peak ≤ k'.peak
  /-- A visible block stays visible. -/
  visible : ∀ b, (g.toGlob k).Visible b → (g'.toGlob k').Visible b

/-- **`CallKept` is `CallKeptH` of the heap's global part and the stack.** -/
theorem callKept_iff {g g' : HGlob} {k k' : Stack} :
    CallKept (g.toGlob k) (g'.toGlob k') ↔ CallKeptH g k g' k' := by
  constructor
  · intro h
    exact ⟨⟨h.grel.count, h.grel.static⟩, h.frames, h.used, h.grel.peak, h.visible⟩
  · intro h
    refine ⟨⟨h.grel.count, h.grel.static, h.peak, fun b _ hb => ?_⟩, h.frames, h.used, h.visible⟩
    simpa only [Glob.owned, HGlob.toGlob, h.frames] using hb

end LLVM2Lean.IR.MemInst

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

/-- **A fact on the heap's global part and the thread's stack that a whole call keeps.** -/
def CallStableH (Φ : HGlob → Stack → Prop) : Prop :=
  ∀ g k g' k', CallKeptH g k g' k' → Φ g k → Φ g' k'

/-- A `CallStableH` fact, read on the whole memory's global part, is `CallStable`. -/
theorem CallStableH.callStable {Φ : HGlob → Stack → Prop} (hΦ : CallStableH Φ) :
    CallStable fun g => Φ g.hglob g.stack :=
  fun g g' h hg =>
    hΦ _ _ _ _ ((callKept_iff (g := g.hglob) (k := g.stack) (g' := g'.hglob) (k' := g'.stack)).mp h) hg

/-- The access guard, a fact on the heap alone, is `CallStableH`. -/
theorem callStableH_accessOK (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    CallStableH fun g _ => AccessOK (g.toGlob {}) q n a acc :=
  fun g k g' k' h hA => (callKept_iff.mpr h).accessOK (g := g.toGlob k) (g' := g'.toGlob k') hA

/-- `alloca`'s guard, a fact on the stack alone, is `CallStableH`. -/
theorem callStableH_frames_ne_nil : CallStableH fun _ k => k.frames ≠ [] :=
  fun _ _ _ _ h hf => by show _ ≠ []; rw [h.frames]; exact hf

theorem CallStableH.and {Φ Ψ : HGlob → Stack → Prop} (hΦ : CallStableH Φ) (hΨ : CallStableH Ψ) :
    CallStableH fun g k => Φ g k ∧ Ψ g k :=
  fun g k g' k' h ⟨h₁, h₂⟩ => ⟨hΦ g k g' k' h h₁, hΨ g k g' k' h h₂⟩

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Memory MemInst CallKept

variable {w : Who}

variable {cfg : SemCfg} {m : Module}

/-! ## From the whole memory's lens to the heap lens -/

section Bridge
open Std.WP MProp

variable {α : Type} {x : M α} {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {Q : α → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
  {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}

/-- Owning `R ∗ (P ∧ c)`, for a fact `c` on no resource, is owning `R ∗ P` with `c`. -/
theorem own_sep_and {μ : Type} {Γ : Type} {Op : Type → Type}
    [MemModel μ BlockId (BlockId × Nat) (Option Byte) Live Γ Op Outcome]
    {R P : MProp BlockId (BlockId × Nat) (Option Byte) Live} {c : Prop} {mm : μ} :
    own (R ∗ fun r => P r ∧ c) mm ↔ own (R ∗ P) mm ∧ c :=
  ⟨fun ⟨b, d, hj, r₁, r₂, hr, hR, hP, hc⟩ => ⟨⟨b, d, hj, r₁, r₂, hr, hR, hP⟩, hc⟩,
    fun ⟨⟨b, d, hj, r₁, r₂, hr, hR, hP⟩, hc⟩ => ⟨b, d, hj, r₁, r₂, hr, hR, hP, hc⟩⟩

/-- **A local triple through `stL` is one through `heapL`**, with the joint invariant `HJ` of the
heap and the thread's stack added to its pre- and postconditions: `Mem.Wf` of the memory is the
heap invariant and `HJ` (`wf_iff_split`), and the two instances see the same cells and records
(`cellOf_eq_hcellOf`, `infoOf_eq_hinfoOf`), so they own the same resources. -/
theorem LTriple.heapL_of_stL (h : LTriple stL x P Q QE D) :
    LTriple heapL x (fun o s hi r => P o s hi r ∧ HJ (heapL.get s) (stackL.get s))
      (fun v o s hi r => Q v o s hi r ∧ HJ (heapL.get s) (stackL.get s))
      (fun e s hi r => QE e s hi r ∧ HJ (heapL.get s) (stackL.get s)) D := by
  intro R
  refine ⟨fun o s hi ⟨hwf, hown⟩ => ?_⟩
  obtain ⟨hown, hj⟩ := own_sep_and.mp hown
  have := (h R).le_wp o s hi ⟨wf_iff_split.mpr ⟨hwf, hj⟩, hown⟩
  exact wp_mono (fun v o s hi ⟨hw, ho⟩ => ⟨(wf_iff_split.mp hw).1,
      own_sep_and.mpr ⟨ho, (wf_iff_split.mp hw).2⟩⟩)
    (fun e s hi ⟨hw, ho⟩ => ⟨(wf_iff_split.mp hw).1, own_sep_and.mpr ⟨ho, (wf_iff_split.mp hw).2⟩⟩)
    this

end Bridge

/-- **A call keeps `CallKeptH`** from its start to its return or unwinding (`Module.call_kept`
read through `callKept_iff`). -/
theorem Module.call_stableH (cfg : SemCfg) (m : Module) {Φ : HGlob → Stack → Prop}
    (hΦ : CallStableH Φ) (c : CallTarget) :
    KT (fun s => Φ (hglobOf (heapL.get s)) (stackL.get s)) (Module.call cfg m c)
      (fun _ s => Φ (hglobOf (heapL.get s)) (stackL.get s)) :=
  Module.call_stable cfg m hΦ.callStable c

/-- **The call rule through the heap lens**: a local triple of a call through `heapL` carries a
`CallStableH` fact on the heap's global part and the thread's stack from its precondition to its
return. The owned memory, the frame, the errors and the divergence are the triple's
(`LTriple.andTriple`, as `Module.call_rule`). -/
theorem Module.call_rule_heap {Φ : HGlob → Stack → Prop} (hΦ : CallStableH Φ)
    {c : CallTarget} {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple heapL (Module.call cfg m c) P Q QE D) :
    LTriple heapL (Module.call cfg m c)
      (fun o s hi r => P o s hi r ∧ Φ (hglobOf (heapL.get s)) (stackL.get s))
      (fun v o s hi r => Q v o s hi r ∧ Φ (hglobOf (heapL.get s)) (stackL.get s)) QE D :=
  h.andTriple (D' := DivPost.partial) (Module.call_stableH cfg m hΦ c)

/-- **The access guard across a call**, through the heap lens. -/
theorem Module.call_rule_heap_accessOK {c : CallTarget}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple heapL (Module.call cfg m c) P Q QE D) (q : Ptr) (n a : Nat) (acc : Mem.Access) :
    LTriple heapL (Module.call cfg m c)
      (fun o s hi r => P o s hi r ∧ AccessOK ((hglobOf (heapL.get s)).toGlob {}) q n a acc)
      (fun v o s hi r => Q v o s hi r ∧ AccessOK ((hglobOf (heapL.get s)).toGlob {}) q n a acc)
      QE D :=
  Module.call_rule_heap (callStableH_accessOK q n a acc) h

/-- **The call rule over the heap, from a triple of the sequential logic**: a local
triple of a call through `stL` gives one through `heapL` (`LTriple.heapL_of_stL`), which carries
every `CallStableH` fact (`Module.call_rule_heap`). -/
theorem Module.call_rule_heap_of_stL {Φ : HGlob → Stack → Prop} (hΦ : CallStableH Φ)
    {c : CallTarget} {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple stL (Module.call cfg m c) P Q QE D) :
    LTriple heapL (Module.call cfg m c)
      (fun o s hi r => (P o s hi r ∧ HJ (heapL.get s) (stackL.get s)) ∧
        Φ (hglobOf (heapL.get s)) (stackL.get s))
      (fun v o s hi r => (Q v o s hi r ∧ HJ (heapL.get s) (stackL.get s)) ∧
        Φ (hglobOf (heapL.get s)) (stackL.get s))
      (fun e s hi r => QE e s hi r ∧ HJ (heapL.get s) (stackL.get s)) D :=
  Module.call_rule_heap hΦ (LTriple.heapL_of_stL h)

/-- **`alloca`'s guard across a call**, on the thread's stack. -/
theorem Module.call_rule_heap_frames_ne_nil {c : CallTarget}
    {P : SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (h : LTriple heapL (Module.call cfg m c) P Q QE D) :
    LTriple heapL (Module.call cfg m c)
      (fun o s hi r => P o s hi r ∧ (stackL.get s).frames ≠ [])
      (fun v o s hi r => Q v o s hi r ∧ (stackL.get s).frames ≠ []) QE D :=
  Module.call_rule_heap callStableH_frames_ne_nil h

end LLVM2Lean.IR

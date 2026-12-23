import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.PolicyCall
import LLVM2Lean.IR.Own.Guarded

/-!
# `alloca` slots off the fast path, and what an allocating callee leaves its caller

The prototype's slot kit (`IR/Own/BodyAlloca.lean`, `SlotsΦ`) asks the fast path
(`StG.accessFree`): no activation restricts memory and no root exists anywhere in the run. A body
entered with roots (`-O1`, `enterR`) is off the fast path; its slots' accesses still pass every
activation's check through the own-`alloca` exemption (`EffectOK.stack`): a slot's pointer is
untagged, its block is of kind `stack`, and it was made while each restricting activation ran
(`Act.passesStack`: the activation is lax, or its mark is at most the block and it has no exact
`noalias` shadow). This module gives the kit for that case, inside a call:

* **the facts** (`SlotsU f s₀ ps s`): inside the call of `f` from `s₀` (`InCallR`), the caller's
  blocks' static fields and `hidden` flags kept (`GuardsKept s₀.mem s.mem`, which the block table's
  growth keeps), every activation letting a stack block made from now on pass (`marks`), the
  innermost frame owning exactly the `i32` slots `ps` (newest first), distinct, each untagged, of
  kind `stack`, passing every activation (`slot`), with its access guards. An owned store, the stack
  charge, an oracle draw and an `alloca` keep them (`SlotsU.keep`, `.charge`, `.bump`, `.alloca`),
  and so does a call that leaves `St.StackKept ∧ GuardsKept` (`SlotsU.keptA`). Under
  `untaggedFree` every activation is lax, so `marks` and the slots' passing hold for any block
  (`passesStack_of_untaggedFree`);
* **the effect checks**: a slot's load or store passes `EffectOK` by `EffectOK.stack`
  (`SlotsU.effectOK`), the VC the walk leaves at `Spec.checkInstEffect_load_ok`/`_store_ok`;
* **the steps in the body view's shape**: `body_chooseInt_u`, `body_stackCharge_u`,
  `body_allocaSlot_u`, `body_storeInt32_slotU_u`, `body_storeInt32_slot_u`,
  `body_loadInt32_slot_u`, each the `_k` step of `BodyAlloca` with `SlotsU` for `SlotsΦ`;
* **the return** (`body_popFrame_slots_u`): the slots' records freed and dropped, and the caller
  gets `St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem` (`triple_popFrame_keptA`).

**What an allocating callee's contract says.** `St.KeptR s₀` (blocks and contents equal) and
`KeptG s₀` (the global part's blocks equal) are false once the block table grows: the slots' blocks
stay, freed. The whole-state relation that holds is the modifies clause `St.WritesOnlyR W s₀`
(`InCallWR.exit_fresh`, `IR/Own/BodyAlloca.lean`), but a body cannot carry `InCallWR` across its
steps: their keep hook sees only the global part, and an `alloca` changes the innermost frame. What
a body reaches is the conjunction the return gives: the caller's stack (`St.StackKept`: frames,
activations, active functions, the stack usage, the root flag and the next activation id) and the
guards of every block the caller had (`GuardsKept`), so the caller's guarded atoms (`ownStoredG m₀
…`, `ownIntsG m₀ …`, from any `m₀` its state keeps), its `St.StackKept`-stable facts
(`keptA_guards`, `keptA_untaggedFree`) and its own slots' facts (`SlotsU.keptA`, through
`body_call_keep`) survive the call; its owned bytes are the frame rule's. It says nothing of the
bytes of blocks the caller does not own, which `St.KeptR` does.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **The facts of a body's `i32` slots off the fast path**, inside the call of `f` from `s₀`:
the state inside the call (`InCallR`), the caller's blocks' guards kept (`GuardsKept`), every
activation letting a stack block made from now on pass (`marks`), the innermost frame owning
exactly the slots' blocks (newest first), distinct, each slot untagged, passing every activation
and of kind `stack` (`slot`, what `EffectOK.stack` reads), with their access guards. -/
structure SlotsU (f : FnId) (s₀ : St) (ps : List Ptr) (s : St) : Prop where
  inCall : InCallR f s₀ s
  guards : GuardsKept s₀.mem s.mem
  marks : s.acts.all (Act.passesStack (glob (stL.get s)).blocks.size) = true
  owns : FrameOwns (ps.map (·.blk)) s
  nodup : (ps.map (·.blk)).Nodup
  slot : ∀ p ∈ ps, p.tags = [] ∧ s.acts.all (Act.passesStack p.blk) = true ∧
    ∃ k, (glob (stL.get s)).blocks[p.blk]? = some k ∧ k.kind = .stack
  acc : ∀ p ∈ ps, AccessOK (glob (stL.get s)) p 4 4 .write ∧ AccessOK (glob (stL.get s)) p 4 4 .read

end

section
variable {w : Who}

/-- **An activation that lets a stack block pass lets every later one pass**: its mark is at most
the block (`Act.passesStack`). -/
theorem passesStack_mono {b b' : BlockId} (hb : b ≤ b') {a : Act} (h : a.passesStack b = true) :
    a.passesStack b' = true := by
  simp only [Act.passesStack, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨Nat.le_trans h1 hb, h2⟩

theorem passesStack_all_mono {b b' : BlockId} (hb : b ≤ b') {as : List Act}
    (h : as.all (Act.passesStack b) = true) : as.all (Act.passesStack b') = true :=
  List.all_eq_true.2 fun a ha => passesStack_mono hb (List.all_eq_true.1 h a ha)

/-- **Under `untaggedFree` every activation lets every stack block pass**: each is lax. -/
theorem passesStack_of_untaggedFree {s : St} (h : s.untaggedFree = true) (b : BlockId) :
    s.acts.all (Act.passesStack b) = true := by
  rw [St.untaggedFree_eq] at h
  exact List.all_eq_true.2 fun a ha => by
    simp [Act.passesStack, List.all_eq_true.1 h a ha]

theorem SlotsU.frames {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} (h : SlotsU f s₀ ps s) :
    s.mem.frames ≠ [] := by
  obtain ⟨fr, frs, hf, -⟩ := h.owns; rw [hf]; exact List.cons_ne_nil _ _

/-- A memory whose global part has the same frames and blocks keeps the slots' facts. -/
theorem SlotsU.keepG {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} {m : Mem}
    (h : SlotsU f s₀ ps s) (hf : m.frames = s.mem.frames)
    (hb : (glob m).blocks = (glob (stL.get s)).blocks) : SlotsU f s₀ ps (stL.set m s) := by
  have hi := h.inCall
  obtain ⟨fr, frs, h1, h2⟩ := h.owns
  refine ⟨⟨⟨?_, hi.acts, hi.active, hi.tagged, ?_, hi.errno⟩, hi.top, hi.nextAct⟩,
    h.guards.trans (GuardsKept.of_blocks hb), ?_, ⟨fr, frs, hf.trans h1, h2⟩, h.nodup,
    fun p hp => ?_, fun p hp => ⟨AccessOK.congr (h.acc p hp).1 hb, AccessOK.congr (h.acc p hp).2 hb⟩⟩
  · show m.frames.tail = _; rw [hf]; exact hi.frames
  · show m.frames.head?.map _ = _; rw [hf]; exact hi.usedAt
  · show s.acts.all (Act.passesStack (glob m).blocks.size) = true
    rw [hb]; exact h.marks
  · obtain ⟨ht, hpa, k, hk, hks⟩ := h.slot p hp
    refine ⟨ht, hpa, k, ?_, hks⟩
    show (glob m).blocks[p.blk]? = some k
    rw [hb]; exact hk

/-- **An owned store keeps the slots' facts** (it keeps the global part). -/
theorem SlotsU.keep {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} {m : Mem} (h : SlotsU f s₀ ps s)
    (hg : glob m = glob (stL.get s)) : SlotsU f s₀ ps (stL.set m s) :=
  h.keepG (congrArg Glob.frames hg) (congrArg Glob.blocks hg)

/-- **The stack charge keeps the slots' facts.** -/
theorem SlotsU.charge {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} {m : Mem} {n : Nat}
    (h : SlotsU f s₀ ps s) (hg : glob m = chargedG (glob (stL.get s)) n) :
    SlotsU f s₀ ps (stL.set m s) := by
  have hf : m.frames = s.mem.frames := congrArg Glob.frames hg
  have hb : (glob m).blocks = (glob (stL.get s)).blocks := by rw [hg]; rfl
  exact h.keepG hf hb

/-- The block table's growth keeps every existing block's guards. -/
theorem GuardsKept.push {m m' : Mem} {k : BlockMeta}
    (h : (globOf m').blocks = (globOf m).blocks.push k) : GuardsKept m m' := fun b k₀ hk => by
  have hlt : b < (globOf m).blocks.size := (Array.getElem?_eq_some_iff.1 hk).1
  refine ⟨k₀, ?_, rfl, rfl⟩
  rw [h, Array.getElem?_push]
  simp only [show b ≠ (globOf m).blocks.size from Nat.ne_of_lt hlt, ↓reduceIte]
  exact hk

/-- **An `alloca` adds its slot** in front: the new block (fresh, so distinct; untagged), its guards
from `AllocaG`, the old guards kept, the state inside the call kept (the innermost frame registers
the block; its stack mark stays). -/
theorem SlotsU.alloca {f : FnId} {s₀ : St} {ps : List Ptr} {size align : Nat} (hsz : 4 ≤ size)
    (ha : 0 < align) (ha4 : align % 4 = 0) (p : Ptr) (s : St) (m' : Mem) (h : SlotsU f s₀ ps s)
    (hA : AllocaG size align .alive p (glob (stL.get s)) (glob m')) :
    SlotsU f s₀ (p :: ps) (stL.set m' s) := by
  have hw := hA.accessOK_new .write hsz ha ha4
  have hr := hA.accessOK_new .read hsz ha ha4
  have hold : ∀ q ∈ ps, q.blk < (glob (stL.get s)).blocks.size := fun q hq => by
    obtain ⟨-, k, hk, -⟩ := (h.acc q hq).1
    exact (Array.getElem?_eq_some_iff.1 hk).1
  have hacc' : ∀ q ∈ ps, AccessOK (glob m') q 4 4 .write ∧ AccessOK (glob m') q 4 4 .read :=
    fun q hq => ⟨hA.accessOK_old (h.acc q hq).1, hA.accessOK_old (h.acc q hq).2⟩
  have hi := h.inCall
  obtain ⟨fr', frs', h1, h2⟩ := h.owns
  obtain ⟨rfl, -, x, fr, frs, hfr, hg⟩ := hA
  have hfr' : s.mem.frames = fr :: frs := hfr
  rw [h1] at hfr'
  cases hfr'
  have hfm : m'.frames = { fr' with blks := (glob (stL.get s)).blocks.size :: fr'.blks } :: frs' :=
    congrArg Glob.frames hg
  have hbm : (glob m').blocks = (glob (stL.get s)).blocks.push
      (normLive (newMeta size align x .stack .alive)) := congrArg Glob.blocks hg
  refine ⟨⟨⟨?_, hi.acts, hi.active, hi.tagged, ?_, hi.errno⟩, hi.top, hi.nextAct⟩, ?_, ?_,
    ⟨_, frs', hfm, by rw [h2]; rfl⟩, ?_, ?_, ?_⟩
  · show m'.frames.tail = _
    have := hi.frames; rw [h1] at this; rw [hfm]; exact this
  · show m'.frames.head?.map _ = _
    have := hi.usedAt; rw [h1] at this; rw [hfm]; exact this
  · exact h.guards.trans (GuardsKept.push (m := s.mem) (m' := m') (congrArg Glob.blocks hg))
  · show s.acts.all (Act.passesStack (glob m').blocks.size) = true
    rw [hbm, Array.size_push]
    exact passesStack_all_mono (Nat.le_succ _) h.marks
  · refine List.nodup_cons.2 ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨q, hq, hqb⟩ := List.mem_map.1 hm
    have := hold q hq
    rw [hqb] at this
    exact Nat.lt_irrefl _ this
  · refine List.forall_mem_cons.2 ⟨⟨rfl, h.marks, normLive (newMeta size align x .stack .alive),
      ?_, rfl⟩, fun q hq => ?_⟩
    · show (glob m').blocks[(glob (stL.get s)).blocks.size]? = _
      rw [hbm, Array.getElem?_push_size]
    · obtain ⟨ht, hpa, k, hk, hks⟩ := h.slot q hq
      refine ⟨ht, hpa, k, ?_, hks⟩
      show (glob m').blocks[q.blk]? = _
      rw [hbm, Array.getElem?_push]
      simp only [Nat.ne_of_lt (hold q hq), ↓reduceIte]
      exact hk
  · exact List.forall_mem_cons.2 ⟨⟨hw, hr⟩, hacc'⟩

/-- **A slot's access passes its effect check** (`EffectOK`, the VC of the walk's
`Spec.checkInstEffect_load_ok`/`_store_ok`): its pointer is untagged, its block of kind `stack`,
made while every activation ran (`EffectOK.stack`, the own-`alloca` exemption). -/
theorem SlotsU.effectOK {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} (h : SlotsU f s₀ ps s)
    {q : Ptr} (hq : q ∈ ps) {ρ : Env} {lvl : Nat} (hρ : ρ[lvl]? = some (.ptr (.val q)))
    (wr : Bool) : EffectOK ρ lvl s wr := by
  obtain ⟨ht, hpa, k, hk, hks⟩ := h.slot q hq
  change (globOf s.mem).blocks[q.blk]? = some k at hk
  simp only [globOf, Array.getElem?_map] at hk
  obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.1 hk
  exact EffectOK.stack hρ ht (k := k₀) hk₀ hks hpa wr (St.errnoAt_of_stack hk₀ hks)

/-- **Every activation lets a slot's access pass**, the policy state unchanged (`StG.passesPtr`,
`St.passesAt_stack`): what the policy's verdicts on a slot read off the fast path. -/
theorem SlotsU.passesPtr {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} (h : SlotsU f s₀ ps s)
    {q : Ptr} (hq : q ∈ ps) (wr : Bool) : s.passesPtr q wr = true := by
  obtain ⟨ht, hpa, k, hk, hks⟩ := h.slot q hq
  change (globOf s.mem).blocks[q.blk]? = some k at hk
  simp only [globOf, Array.getElem?_map] at hk
  obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.1 hk
  rw [St.passesPtr_of_meta hk₀ wr (St.errnoAt_of_stack hk₀ hks), ht]
  exact St.passesAt_stack hks hpa wr

/-! ## The steps in the body view's shape -/

/-- An oracle draw keeps the slots' facts (it changes the tick counters only). -/
theorem SlotsU.bump {f : FnId} {s₀ : St} {ps : List Ptr} {s : St} (h : SlotsU f s₀ ps s)
    (c : ChoiceKind) : SlotsU f s₀ ps (HasTicks.bump s c) :=
  ⟨⟨⟨h.inCall.frames, h.inCall.acts, h.inCall.active, h.inCall.tagged, h.inCall.usedAt,
    h.inCall.errno⟩,
    h.inCall.top, h.inCall.nextAct⟩, h.guards, h.marks, h.owns, h.nodup, h.slot, h.acc⟩

/-- `chooseInt` under the slots' facts. -/
theorem body_chooseInt_u (f : FnId) (s₀ : St) (ps : List Ptr) (D : DivPost Event) (F : LProp) :
    LTriple stL (chooseInt : M Nat) (fun _ s _ r => (SlotsU f s₀ ps s ∧ True) ∧ F r)
      (fun _ _ s _ r => SlotsU f s₀ ps s ∧ F r) (fun _ _ _ _ => False) D :=
  body_chooseInt (SlotsU f s₀ ps) (fun _ h => h.bump _) D F

/-- The stack charge (no budget) under the slots' facts. -/
theorem body_stackCharge_u (f : FnId) (s₀ : St) (ps : List Ptr) {n : Nat} (D : DivPost Event)
    (F : LProp) :
    LTriple stL (stackWrite (Stack.charge none n) : M Unit)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = () ∧ SlotsU f s₀ ps s) ∧ F r) (fun _ _ _ _ => False) D :=
  body_stackCharge (B := none) (SlotsU f s₀ ps) (SlotsU f s₀ ps) (fun _ _ _ h => nomatch h)
    (fun _ _ h hg => h.charge hg) D F

/-- **An `i32` slot's `alloca`** under the slots' facts: the new slot in front,
`SlotsU f s₀ (p :: ps)` after (`LTriple.bodySpecNew`), or `oom`. -/
theorem body_allocaSlot_u (f : FnId) (s₀ : St) (ps : List Ptr) {c : Nat} (D : DivPost Event)
    (F : LProp) :
    LTriple stL (LHeap.access (H := Mem) w (.alloca ((1#32).toNat * (Ty.int 32).allocSize)
        (alignOr (Ty.int 32) 4) false c) : M Ptr)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ True) ∧ F r)
      (fun p _ s _ r => SlotsU f s₀ (p :: ps) s ∧
        (slotU p ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun e _ _ r => e = .oom ∧ F r) D :=
  body_allocaSlot (by decide) (SlotsU f s₀ ps) (fun p => SlotsU f s₀ (p :: ps))
    (fun _ h => h.frames)
    (fun p s m' h hA => h.alloca (by decide) (by decide) (by decide) p s m' hA) D F

/-- **The first store into an `i32` slot** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slotU_u {f : FnId} {s₀ : St} {ps : List Ptr} {q : Ptr} (x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ q ∈ ps) ∧
        (slotU q ((1#32).toNat * (Ty.int 32).allocSize) ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsU f s₀ ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slotU (wd := 32) (by decide) x (by decide) (SlotsU f s₀ ps)
      (fun _ h => (h.acc q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A store into an `i32` slot holding `y`** under the slots' facts (`q ∈ ps`). -/
theorem body_storeInt32_slot_u {f : FnId} {s₀ : St} {ps : List Ptr} {q : Ptr} (y x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (memWrite (·.store (.int 32) (.val q) (.int 32 (.val x)) 4) : M Unit)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ q ∈ ps) ∧ (slotI 32 q y ∗ F) r)
      (fun u _ s _ r => (u = () ∧ SlotsU f s₀ ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_storeInt_slot (wd := 32) (by decide) y x (by decide) (SlotsU f s₀ ps)
      (fun _ h => (h.acc q hq).1) (fun _ _ h hg => h.keep hg) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-- **A load from an `i32` slot holding `x`** under the slots' facts (`q ∈ ps`). -/
theorem body_loadInt32_slot_u {f : FnId} {s₀ : St} {ps : List Ptr} {q : Ptr} (x : BitVec 32)
    (D : DivPost Event) (F : LProp) :
    LTriple stL (loadInt 32 (.val q) 4)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ q ∈ ps) ∧ (slotI 32 q x ∗ F) r)
      (fun v _ s _ r => (v = .int 32 (.val x) ∧ SlotsU f s₀ ps s) ∧ (slotI 32 q x ∗ F) r)
      (fun _ _ _ _ => False) D := by
  by_cases hq : q ∈ ps
  · exact (body_loadInt_slot (wd := 32) (by decide) x (by decide) (SlotsU f s₀ ps)
      (fun _ h => (h.acc q hq).2) D F).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨⟨h, trivial⟩, hr⟩) (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
  · exact LTriple.of_false fun _ _ _ _ ⟨⟨_, h⟩, _⟩ => hq h

/-! ## The return of a body that allocated -/

/-- The frame pop keeps every block's guards: it ends the frame's blocks (dead), which changes
their lifecycle only. -/
theorem GuardsKept.popFrame {m m' : Mem} (h : m.popFrame = .ok m') : GuardsKept m m' := by
  obtain ⟨fr, frs, -, rfl⟩ := popFrame_ok h
  intro b k hk
  have hm : (globOf m).blocks[b]? = (m.meta? b).map normLive := by
    simp only [globOf, Array.getElem?_map]; rfl
  rw [hm] at hk
  obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hm' : (globOf (popped m fr frs)).blocks[b]? = ((m.endAll fr.blks).meta? b).map normLive := by
    simp only [globOf, Array.getElem?_map]; rfl
  refine ⟨normLive (if b ∈ fr.blks then { k₀ with live := .dead } else k₀), ?_, ?_, ?_⟩
  · rw [hm', Mem.meta?_endAll, hk₀]; rfl
  · split <;> rfl
  · split <;> rfl

/-- **The `ret`'s frame pop inside a call that allocated** gives the caller its stack
(`St.StackKept`, `InCallR.exit`) and the guards of its blocks (`GuardsKept`). -/
theorem triple_popFrame_keptA {f : FnId} (s₀ : St) (D : DivPost Event) :
    Triple (IR.popFrame : M Unit)
      (fun _ s _ => InCallR f s₀ s ∧ GuardsKept s₀.mem s.mem)
      (fun _ _ s _ => St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem) (fun _ _ _ => True, D) := by
  refine ⟨fun o s h ⟨hs, hg⟩ => ?_⟩
  apply (Spec.popFrame (fun _ _ s' _ => St.StackKept s₀ s' ∧ GuardsKept s₀.mem s'.mem)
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
  exact ⟨hs.exit hm, hg.trans (GuardsKept.popFrame hm)⟩

/-- **The `ret`'s pop of the slots `ps`** (their atoms `Ds`, in the same order) under their facts:
the records freed, the slots dropped (`LTriple.bodySpecDrop`), and the caller gets
`St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem`. -/
theorem body_popFrame_slots_u (f : FnId) (s₀ : St) (ps : List Ptr) (Ds : List LProp)
    (hD : SlotsRec Ds (ps.map Ptr.blk)) (D : DivPost Event) (F : LProp) :
    LTriple stL (IR.popFrame : M Unit)
      (fun _ s _ r => (SlotsU f s₀ ps s ∧ True) ∧ (sepList Ds ∗ F) r)
      (fun _ _ s _ r => (St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem) ∧
        ((fun _ => True) ∗ F) r) (fun _ _ _ _ => False) D :=
  ((body_popFrame_slots Ds (ps.map Ptr.blk) (SlotsU f s₀ ps) (fun _ => True)
    (fun _ h => sepL_slots_recsPt hD h.nodup) (fun _ h => h.owns) (fun _ _ _ _ _ => trivial)
    D F).andTriple (D' := D) (triple_popFrame_keptA (f := f) s₀ D)).conseq
    (fun _ _ _ _ ⟨h, hr⟩ => ⟨⟨h, hr⟩, h.1.inCall, h.1.guards⟩)
    (fun _ _ _ _ _ ⟨⟨_, hr⟩, hk⟩ => ⟨hk, hr⟩) (fun _ _ _ _ h => h)

/-! ## What the caller keeps -/

/-- **The caller's guarded atoms survive the call**: a snapshot `m₀` whose guards the caller's
state kept is kept by the state after the call. -/
theorem keptA_guards {s₀ s : St} {m₀ : Mem} (h : St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem)
    (h₀ : GuardsKept m₀ s₀.mem) : GuardsKept m₀ s.mem :=
  h₀.trans h.2

/-- Every block of a memory whose guards `m` keeps is a block of `m`. -/
theorem GuardsKept.size_le {m₀ m : Mem} (h : GuardsKept m₀ m) :
    (globOf m₀).blocks.size ≤ (globOf m).blocks.size := by
  rcases Nat.eq_zero_or_pos (globOf m₀).blocks.size with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨k, hk⟩ : ∃ k, (globOf m₀).blocks[(globOf m₀).blocks.size - 1]? = some k :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨k', hk', -⟩ := h _ k hk
    have := (Array.getElem?_eq_some_iff.1 hk').1
    omega

/-- **A body's slots' facts survive a call that leaves `St.StackKept ∧ GuardsKept`** (an
allocating callee's return, `body_popFrame_slots_u`), the facts to keep across it in
`body_call_keep`. -/
theorem SlotsU.keptA {f : FnId} {s₀ : St} {ps : List Ptr} {s s' : St} (h : SlotsU f s₀ ps s)
    (hk : St.StackKept s s' ∧ GuardsKept s.mem s'.mem) : SlotsU f s₀ ps s' := by
  obtain ⟨hs, hg⟩ := hk
  obtain ⟨fr, frs, h1, h2⟩ := h.owns
  refine ⟨h.inCall.kept hs, h.guards.trans hg, ?_, ⟨fr, frs, hs.frames.trans h1, h2⟩, h.nodup,
    fun p hp => ?_, fun p hp => ⟨hg.accessOK (h.acc p hp).1, hg.accessOK (h.acc p hp).2⟩⟩
  · rw [hs.acts]; exact passesStack_all_mono hg.size_le h.marks
  · obtain ⟨ht, hpa, k, hk, hks⟩ := h.slot p hp
    obtain ⟨k', hk', hf, -⟩ := hg _ _ hk
    refine ⟨ht, by rw [hs.acts]; exact hpa, k', hk', ?_⟩
    rw [← hks]; exact congrArg Fixed.kind hf

/-- **The caller's activations restrict after the call what they restricted before**
(`untaggedFree`). -/
theorem keptA_untaggedFree {s₀ s : St} (h : St.StackKept s₀ s ∧ GuardsKept s₀.mem s.mem) :
    s.untaggedFree = s₀.untaggedFree :=
  h.1.toGlobKept.untaggedFree

end

end LLVM2Lean.IR.Own

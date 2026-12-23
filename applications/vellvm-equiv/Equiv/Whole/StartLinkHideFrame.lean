import Equiv.Whole.StartLinkStepKit
import Equiv.Sim.LCfg
import Equiv.Whole.StartLinkStepEnv

/-!
# `hideFrame` under the renaming

A `tail` call hides the caller's frame (`hideFrame fn ρ true`, Step.lean:769) and its return reveals it
(`hideFrame fn ρ false`): `Mem.setFrameHidden` flags the innermost frame's blocks `hidden`, and
`markNoModRef` flags `noModRef` on the frame's `alloca`s (`Stack.tailAllocas`, at a hide) or on every
block of the frame (`Stack.topBlks`, at a reveal). For a function without `byval` parameter the
memory becomes `St.hideMem` (`Equiv.Sim.L.run_hideFrame`).

* `MemRen.modifyMeta_ren`, `MemRen.foldl_modifyMeta_ren`: a metadata update keeping `AddrRel`
  (the `hidden` and `noModRef` flags, `AddrRel.hidden`/`AddrRel.noModRef`) at blocks and their images.
* `MemRen.setFrameHidden_ren`: the same hide on both sides (the linked innermost frame is the renamed
  unlinked one, or the start frame, which owns no block).
* `MemRen.setNoModRef_ren`: marks at `bs` and at `bs.map ren`.
* `hideMem_ren`, `StRen.hideMem`: `St.hideMem` on both sides. The reveal needs nothing; the hide
  needs the start activation (the last linked one, `StRen.acts`) to have made no `va_start` area
  (`hva`), since `Stack.tailAllocas` leaves out a block that is a `va_start` area of any activation.
* `rrAt_hideFrame`: `hideFrame` related at `StRen` states, for a function without `byval` parameter.
* `StartActNoVa_stmt` (named Prop, in `StartActPlain_stmt`'s form, StepEnvKit:209): the
  start activation has no `va_start` area at every reached linked configuration. It discharges `hva`
  at the hide (proof: the start function is not varargs and calls no `va_start`).
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkHideFrame
set_option autoImplicit false

section Mem
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **A metadata update keeps the relation** when it keeps `AddrRel`: the update at a block and at
its image (`MemRen.setLive`'s proof, for any such update). -/
theorem MemRen.modifyMeta_ren (h : MemRen ren δ extra Z mU mL) (b : BlockId)
    (f : BlockMeta → BlockMeta) (hf : ∀ k kL, AddrRel k kL → AddrRel (f k) (f kL)) :
    MemRen ren δ extra Z (mU.modifyMeta b f) (mL.modifyMeta (ren b) f) where
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := by simpa using h.next
  «meta» b' := by
    simp only [Mem.meta?_modifyMeta, h.ren_injective.eq_iff]
    split
    · have hm := h.meta b'
      generalize mU.meta? b' = oU at hm ⊢
      generalize mL.meta? (ren b') = oL at hm ⊢
      cases hm with
      | none => exact .none
      | some hk => exact .some (hf _ _ hk)
    · exact h.meta b'
  bytes := h.bytes
  zcell := h.zcell
  keys := h.keys
  cover b' hb' := by
    simp only [Mem.size_modifyMeta] at hb' ⊢
    exact h.cover b' hb'
  extra_img := h.extra_img
  extra_alive b' he := by
    simp only [Mem.meta?_modifyMeta, h.extra_img b b' he, ite_false]
    exact h.extra_alive b' he
  extra_frame := h.extra_frame
  frames := h.frames
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins

theorem AddrRel.hidden {k kL : BlockMeta} (h : AddrRel k kL) (v : Bool) :
    AddrRel { k with hidden := v } { kL with hidden := v } := by
  unfold AddrRel at *
  rw [← h]

theorem AddrRel.noModRef {k kL : BlockMeta} (h : AddrRel k kL) (v : Bool) :
    AddrRel { k with noModRef := v } { kL with noModRef := v } := by
  unfold AddrRel at *
  rw [← h]

/-- A fold of metadata updates keeping `AddrRel`, at `bs` and at `bs.map ren`. -/
theorem MemRen.foldl_modifyMeta_ren (f : BlockMeta → BlockMeta)
    (hf : ∀ k kL, AddrRel k kL → AddrRel (f k) (f kL)) :
    ∀ (bs : List BlockId) {mU mL : Mem}, MemRen ren δ extra Z mU mL →
      MemRen ren δ extra Z (bs.foldl (fun m b => m.modifyMeta b f) mU)
        ((bs.map ren).foldl (fun m b => m.modifyMeta b f) mL)
  | [], _, _, h => h
  | b :: bs, _, _, h => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    exact MemRen.foldl_modifyMeta_ren f hf bs (MemRen.modifyMeta_ren h b f hf)

/-- **`setNoModRef` under the renaming**: marks at `bs` and at the renamed blocks. -/
theorem MemRen.setNoModRef_ren (h : MemRen ren δ extra Z mU mL) (bs : List BlockId) (v : Bool) :
    MemRen ren δ extra Z (mU.setNoModRef bs v) (mL.setNoModRef (bs.map ren) v) :=
  MemRen.foldl_modifyMeta_ren _ (fun _ _ hk => AddrRel.noModRef hk v) bs h

/-- **`setFrameHidden` under the renaming**: the linked innermost frame is the renamed unlinked one
(its blocks renamed), or, with no unlinked frame, the start frame, which owns no block. -/
theorem MemRen.setFrameHidden_ren (h : MemRen ren δ extra Z mU mL) (v : Bool) :
    MemRen ren δ extra Z (mU.setFrameHidden v) (mL.setFrameHidden v) := by
  obtain ⟨sf, hsb, -, hf⟩ := h.frames
  unfold Mem.setFrameHidden
  cases hU : mU.frames with
  | nil =>
    rw [hU] at hf
    simp only [List.map_nil, List.nil_append] at hf
    simp only [hf, hsb, List.foldl_nil]
    exact h
  | cons fr frs =>
    rw [hU] at hf
    simp only [List.map_cons, List.cons_append] at hf
    simp only [hf, renFrame]
    exact MemRen.foldl_modifyMeta_ren _ (fun _ _ hk => AddrRel.hidden hk v) fr.blks h

end Mem

/-! ## The frames and copies are kept by the flags -/

theorem frames_foldl_modifyMeta (f : BlockMeta → BlockMeta) :
    ∀ (bs : List BlockId) (m : Mem), (bs.foldl (fun m b => m.modifyMeta b f) m).frames = m.frames
  | [], _ => rfl
  | b :: bs, m => by
    rw [List.foldl_cons, frames_foldl_modifyMeta f bs]; rfl

theorem copies_foldl_modifyMeta (f : BlockMeta → BlockMeta) :
    ∀ (bs : List BlockId) (m : Mem), (bs.foldl (fun m b => m.modifyMeta b f) m).copies = m.copies
  | [], _ => rfl
  | b :: bs, m => by
    rw [List.foldl_cons, copies_foldl_modifyMeta f bs]; rfl

theorem frames_setFrameHidden (m : Mem) (v : Bool) : (m.setFrameHidden v).frames = m.frames := by
  unfold Mem.setFrameHidden
  split
  · rfl
  · exact frames_foldl_modifyMeta _ _ _

theorem copies_setFrameHidden (m : Mem) (v : Bool) : (m.setFrameHidden v).copies = m.copies := by
  unfold Mem.setFrameHidden
  split
  · rfl
  · exact copies_foldl_modifyMeta _ _ _

/-! ## The marked blocks correspond -/

section Marks
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}

theorem topBlks_ren {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) :
    mL.stack.topBlks = mU.stack.topBlks.map ren := by
  obtain ⟨sf, hsb, -, hf⟩ := h.frames
  simp only [Mem.stack, Stack.topBlks]
  cases hU : mU.frames with
  | nil => rw [hU] at hf; simp [hf, hsb]
  | cons fr frs => rw [hU] at hf; simp [hf, renFrame]

theorem beq_ren (hi : Function.Injective ren) (a b : BlockId) : (ren a == ren b) = (a == b) := by
  by_cases e : a = b
  · subst e; simp
  · have e' : ren a ≠ ren b := fun h => e (hi h)
    rw [beq_false_of_ne e', beq_false_of_ne e]

theorem vaHas_renAct (hi : Function.Injective ren) (a : Act) (b : BlockId) :
    (renAct ren a).vaHas (ren b) = a.vaHas b := by
  unfold Act.vaHas renAct
  cases a.va with
  | none => rfl
  | some r => simp only [Option.map_some, Option.any_some, renPtr_blk, beq_ren hi]

theorem copiesAt_ren {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) :
    (mL.stack.copiesAt mL.stack.frames.length).isEmpty =
      (mU.stack.copiesAt mU.stack.frames.length).isEmpty := by
  obtain ⟨sf, -, -, hf⟩ := h.frames
  simp only [Mem.stack, Stack.copiesAt, hf, h.copies, List.length_append, List.length_map,
    List.length_singleton, List.isEmpty_map, List.filter_map]
  congr 1

/-- **The `alloca`s a hide marks correspond**, when no linked activation but the renamed ones has a
`va_start` area (`hva`, on the start activation `sa`). -/
theorem tailAllocas_ren {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) (actsU : List Act) (sa : Act)
    (hva : sa.va = none) :
    mL.stack.tailAllocas (actsU.map (renAct ren) ++ [sa]) =
      (mU.stack.tailAllocas actsU).map ren := by
  have hc := copiesAt_ren h
  obtain ⟨sf, hsb, -, hf⟩ := h.frames
  unfold Stack.tailAllocas
  rw [hc]
  split
  · simp only [Mem.stack]
    cases hU : mU.frames with
    | nil => rw [hU] at hf; simp [hf, hsb]
    | cons fr frs =>
      rw [hU] at hf
      simp only [hf, List.map_cons, List.cons_append, renFrame]
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro b _
      have hsa : sa.vaHas (ren b) = false := by simp [Act.vaHas, hva]
      have hbe : ∀ x : BlockId × Nat, (ren x.1 == ren b) = (x.1 == b) := fun x =>
        beq_ren h.ren_injective x.1 b
      simp only [Function.comp_def, List.any_map, List.any_append, List.any_cons, List.any_nil, hsa,
        Bool.or_false, vaHas_renAct h.ren_injective, hbe]
  · rfl

end Marks

/-! ## `St.hideMem` and `hideFrame` -/

section St
variable {c : Cut} {k : Off} {δ : Nat} {startFn : FnId}

/-- **`St.hideMem` under the renaming**: a reveal (`v = false`) always; a hide when the start
activation made no `va_start` area (`hva`). -/
theorem hideMem_ren {Z : List (BlockId × Nat)} {sU sL : St} (hs : StRen c k δ Z startFn sU sL)
    (v : Bool) (hva : v = true → ∀ a ∈ sL.acts.getLast?, a.va = none) :
    MemRen c.ren δ c.extra Z (sU.hideMem v) (sL.hideMem v) := by
  have h1 := MemRen.setFrameHidden_ren hs.mem v
  unfold St.hideMem
  cases v with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [topBlks_ren h1]
    exact MemRen.setNoModRef_ren h1 _ false
  | true =>
    simp only [ite_true]
    obtain ⟨sa, hsa⟩ := hs.acts
    have hv : sa.va = none := hva rfl sa (by rw [hsa]; simp)
    rw [hsa, tailAllocas_ren h1 sU.acts sa hv]
    exact MemRen.setNoModRef_ren h1 _ true

/-- **`StRen` after `St.hideMem` on both sides** (`StRen.setMem`, the same `Z`). -/
theorem StRen.hideMem {Z : List (BlockId × Nat)} {sU sL : St} (hs : StRen c k δ Z startFn sU sL)
    (v : Bool) (hva : v = true → ∀ a ∈ sL.acts.getLast?, a.va = none) :
    StRen c k δ Z startFn (sU.setMem (sU.hideMem v)) (sL.setMem (sL.hideMem v)) :=
  StRen.setMem hs (hideMem_ren hs v hva) fun _ hx => hx

variable [Who] {oU oL : Orc}

/-- **`hideFrame` at `StRen` states** for a function without `byval` parameter (`hb`): both sides
are quiet and end in `St.hideMem`-related states; the hide (`v = true`) under `hva`. -/
theorem rrAt_hideFrame {fn : Func} (hb : fn.paramAttrs.all (·.byval.isNone) = true)
    (ρU ρL : Env) (v : Bool) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) (hva : v = true → ∀ a ∈ sL.acts.getLast?, a.va = none) :
    RRAt SInv.top c k δ startFn oU oL (fun _ _ => True)
      (hideFrame fn ρU v : M Unit) (hideFrame fn ρL v) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [Equiv.Sim.L.run_hideFrame hb] at hx
    cases hx
    exact ⟨Z, .ok (), _, Equiv.Sim.L.run_hideFrame hb sL, trivial, StRen.hideMem hs v hva, trivial⟩
  · rw [Equiv.Sim.L.run_hideFrame hb] at hx; cases hx

end St

/-! ## The named Prop discharging `hva` -/

open Equiv.Whole.StartLinkStepEnv (Hyp oL) in
/-- **The linked start function's activation has no `va_start` area** at every reached linked
configuration (the last activation, `StRen.acts`'s `sa`): `hva` of `hideMem_ren`, `StRen.hideMem` and
`rrAt_hideFrame` at a hide. A `Prop`, in `StartActPlain_stmt`'s form; proved separately. -/
def StartActNoVa_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o →
  ∀ xL, ReachL lm (Start.startFn lm) (pure []) (oL m lm file o) xL →
    ∀ a ∈ xL.2.acts.getLast?, a.va = none

end Equiv.Whole.StartLinkHideFrame

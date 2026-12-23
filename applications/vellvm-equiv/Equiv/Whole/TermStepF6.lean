import Equiv.Whole.RelF6Lock
import Equiv.Corr.FactsF6
import Equiv.Sim.TermF5Edge
import Equiv.Sim.TermF5EdgeSlot
import Equiv.Sim.OpdF5
import Equiv.Whole.RelF4Lock
import Equiv.Whole.RelF6LivePres
import Equiv.Whole.RelF6FrameCover
import Equiv.Whole.WildPairsF6Jump
import Equiv.Whole.WildPairsF6Const
import Equiv.Whole.RelF6AdCarry

/-!
# F6's terminator step (`RelF6Lock.TermStep6`)

`termStep6` proves `RelF6Lock.TermStep6`, the terminator step of F6's block lock, from `CorrWith`
and `InF6`, using F5's `atTerm_step5` for `MemF6`/`InvF6`/`R_F6R` and F6's machine
(`VStep6`, `OracleFrom6`).

* **ret** (`atTerm_ret6`): LLVM2Lean pops the frame (`Mem.popFrame`), Vellvm frees it
  (`VState.pop`). `MemF6` after the pop takes `MemF3.pop`'s fields, the lock (`lockF6_pop`: Vellvm
  only deletes bytes, LLVM2Lean keeps every byte and block size), `AddrAgreeNoArgv`
  (`RelF6LivePres.AddrAgreeNoArgv.popFrame`), `StackOwned`
  (`RelF6LivePres.StackOwned.popFrame`), `VFrameCover` (`RelF6FrameCover.VFrameCover.pop`) and
  `LiveAgree` (`liveAgree_pop`, from `MemF6.vcover`).
* **jump**: one `VStep6` step (a terminator head has empty code, so `NoLibHead`/`CallPin` hold
  vacuously and a standard `Rq` (`F6.RqStd Rq`, e.g. `Rq6`) is `[]` there, `termStep6Rq`);
  `R_F6R` at the successor's entry with the counter unchanged.
* **UB** in the terminator: `StepF6G`'s alternative 2.

**The pop side of (e).** Vellvm liveness agrees with LLVM2Lean's `alive` after a frame
pop: `liveAgree_pop` proves it from `MemF6` and its field `vcover : VFrameCover σ`, so that needs no
hypothesis.

**The returned value (CallDef6 (c)).** F6's `StepF6` asks a return for `RetValOk6 w` (no
provenance-free pointer) and `RetK6`'s `RetLive6` (the value may be bound in the caller).
`atTerm_ret6` takes both for the LLVM2Lean run's final state, and `termStep6` takes them as one named
premise, `RetProd6`. Beyond it, `termStep6` needs only `CorrWith` and `InF6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 AtBlockF6 MidBlockF6 LockF6 LiveAgree AddrAgree AddrAgreeNoArgv
  StackOwned VFrameCover)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 R_F6R ExcusedV6 AtTermF6 RetK6 RetValOk6 RetValOkAt6 RetLive6 UnnamedOk6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (TermStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.TermStepF6

/-! ## The frame pop -/

/-- **A frame pop keeps the lock**: Vellvm's pop only deletes bytes (`read_free_frame_memory`), and
LLVM2Lean's keeps every byte and block size (`meta?_popFrame`). -/
theorem lockF6_pop {μ : MemMap} {σ σ' : Equiv.Bridge.VState} {m m' : Mem} {wild : Bool}
    (h : LockF6 μ σ m wild)
    (hL : m.popFrame = .ok m') (hV : Equiv.Bridge.VState.pop σ = some σ') : LockF6 μ σ' m' wild := by
  obtain ⟨hB, hF, hPF⟩ := h
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  have hrV : ∀ x v, read_byte_raw_mem (Equiv.Ops.memV σ') x = some v →
      read_byte_raw_mem (Equiv.Ops.memV σ) x = some v := by
    intro x v hr
    unfold Equiv.Bridge.VState.pop at hV
    split at hV
    · cases hV
    cases hV
    have hr' := hr
    simp only [Equiv.Ops.memV] at hr'
    rw [Equiv.Bridge.read_free_frame_memory] at hr'
    split at hr'
    · cases hr'
    · exact hr'
  have hByte : ∀ b o, m'.byteAt b o = m.byteAt b o := by
    intro b o
    have hp' := hL
    unfold LLVM2Lean.IR.Mem.popFrame at hp'; rw [hf] at hp'
    simp only [Except.ok.injEq] at hp'; subst hp'
    simp [LLVM2Lean.IR.Mem.byteAt]
  have hMeta : ∀ b k, m'.meta? b = some k →
      ∃ k0, m.meta? b = some k0 ∧ k.size = k0.size ∧ (k.live = .alive → k0.live = .alive) := by
    intro b k hk
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk
    cases hk0 : m.meta? b with
    | none => rw [hk0] at hk; cases hk
    | some k0 =>
      rw [hk0] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      refine ⟨k0, rfl, ?_, ?_⟩
      · split at hk <;> (subst hk; rfl)
      · intro hl
        split at hk
        · subst hk; simp at hl
        · subst hk; exact hl
  refine ⟨?_, fun b k o q j as hk hby => ?_, ?_⟩
  · cases wild
    · exact fun x p i aid e hr hb => hB x p i aid e (hrV _ _ hr) hb
    · exact fun x p i aid e hr hb => hB x p i aid e (hrV _ _ hr) hb
  · obtain ⟨k0, hk0, hs, -⟩ := hMeta b k hk
    rw [hs]; exact hF b k0 o q j as hk0 (by rw [← hByte]; exact hby)
  · cases wild
    · intro x p i aid b base k hr hb hk hl
      obtain ⟨k0, hk0, -, hl0⟩ := hMeta b k hk
      obtain ⟨q, j, as, hq⟩ := hPF x p i aid b base k0 (hrV _ _ hr) hb hk0 (hl0 hl)
      exact ⟨q, j, as, by rw [hByte]; exact hq⟩
    · intro x p i aid b base k hr hb hk hl
      obtain ⟨k0, hk0, -, hl0⟩ := hMeta b k hk
      obtain ⟨h1, h2⟩ := hPF x p i aid b base k0 (hrV _ _ hr) hb hk0 (hl0 hl)
      refine ⟨fun hn => ?_, fun hn => by rw [hByte]; exact h2 hn⟩
      obtain ⟨q, j, as, hq⟩ := h1 hn
      exact ⟨q, j, as, by rw [hByte]; exact hq⟩

/-! ## Liveness across a frame pop, from Vellvm's frame cover -/

/-- **Liveness agrees after a frame pop**, from `MemF6` and
Vellvm's frame cover before the pop. A block of the popped LLVM2Lean frame `fr` that was alive has
positive size (its byte is in range: `bytesV`, and a stack block is not `.func`), so `FrameRel.toV`
names a pointer of Vellvm's popped frame `f` with its allocation, and `VFrameCover` puts all of
that allocation's bytes at `f`'s addresses, which the pop deletes. Conversely an allocation whose
block survives the pop has a byte outside `f`'s addresses: a byte at a pointer of `f` belongs to
`f`'s allocation (`VFrameBytes`), which `FrameRel.toL` maps into `fr` (or is Vellvm-only). -/
theorem liveAgree_pop {μ : MemMap} {σ σ' : Equiv.Bridge.VState} {m m' : Mem} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (h : MemF6 μ σ m wild Ad)
    (hc : VFrameCover σ) (hL : m.popFrame = .ok m') (hV : Equiv.Bridge.VState.pop σ = some σ') :
    LiveAgree μ.ι σ' m' := by
  have hR := h.inv.rel
  have hw := h.inv.wf
  have hv := h.inv.vframes
  obtain ⟨fr, frs, hf, -, -, -, -, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  have hmeta := LLVM2Lean.IR.Mem.meta?_popFrame hf hL
  obtain ⟨fs, g, h6a, h6b, -⟩ := hR.frames
  rw [hf] at h6b
  cases h6b with
  | @cons f _ fs' _ hfr hrest =>
  obtain ⟨st', hst, -⟩ := Equiv.Bridge.framesV_snoc (rest := fs' ++ [g]) h6a (by simp)
  have hfV : f ∈ Equiv.Bridge.framesV (Memory_stack_frame_stack (state_memory_stack σ)) := by
    rw [h6a]; simp
  -- Vellvm's memory after the pop
  have hrd : ∀ a, read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ')) a =
      if ∃ p ∈ f, p.1 = a then none
      else read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a := by
    intro a
    unfold Equiv.Bridge.VState.pop at hV
    rw [hst] at hV
    cases hV
    exact Equiv.Bridge.read_free_frame_memory _ _ a
  intro aid b base hι
  have hlive := h.live aid b base hι
  constructor
  · rintro ⟨a, mb, hr⟩
    simp only [F6.vmem] at hr
    rw [hrd] at hr
    split at hr
    · cases hr
    rename_i hna
    obtain ⟨k, hk, hka⟩ := hlive.1 ⟨a, mb, hr⟩
    have hb : b ∉ fr.blks := by
      intro hb
      obtain ⟨k0, hk0, hst0, -, -⟩ := hw.owned fr (by simp [hf]) b hb
      have hkk : k = k0 := Option.some.inj (hk.symm.trans hk0)
      subst hkk
      obtain ⟨aid0, b0, base0, k1, e1, e2, e3, -, -, e6, -, -⟩ :=
        hR.bytesV' a mb aid hr (Equiv.Bridge.VOnly.not_mapped hι)
      cases e1
      rw [hι] at e2; cases e2
      have hkk : k1 = k := Option.some.inj (e3.symm.trans hk0)
      subst hkk
      have hsz : 0 < k1.size := by
        have := e6 hka
        split at this
        · omega
        · rw [hst0] at this; cases this
      obtain ⟨p, hp, aid', base', ha', hι'⟩ := hfr.toV b hb ⟨_, hk0, hsz⟩
      have : aid' = aid := hR.inj.2 aid' aid b base' base hι' hι
      subst this
      exact hna (hc f hfV p hp aid' ha' a mb hr)
    refine ⟨k, ?_, hka⟩
    rw [hmeta, hk]; simp [hb]
  · rintro ⟨k', hk', hl⟩
    have hb : b ∉ fr.blks ∧ m.meta? b = some k' := by
      rw [hmeta] at hk'
      by_cases hb : b ∈ fr.blks
      · cases hm : m.meta? b <;> rw [hm] at hk' <;> simp [hb] at hk'
        subst hk'; cases hl
      · cases hm : m.meta? b <;> rw [hm] at hk' <;> simp [hb] at hk'
        exact ⟨hb, hk' ▸ rfl⟩
    obtain ⟨a, mb, hr⟩ := hlive.2 ⟨k', hb.2, hl⟩
    simp only [F6.vmem] at hr
    refine ⟨a, mb, ?_⟩
    simp only [F6.vmem]
    rw [hrd]
    split
    rotate_left; · exact hr
    rename_i hex; obtain ⟨p, hp, hpa⟩ := hex
    exfalso
    obtain ⟨aid₀, mb₀, ha₀, hr₀⟩ := hv.bytes f hfV p hp
    rw [hpa, hr] at hr₀
    cases hr₀
    rcases hfr.toL p hp with ⟨aid₁, ha₁, hvo⟩ | ⟨aid₁, b₁, base₁, ha₁, hι₁, hb₁⟩
    · rw [ha₀] at ha₁; cases ha₁; rw [hvo.2] at hι; cases hι
    rw [ha₀] at ha₁; cases ha₁
    rw [hι] at hι₁; cases hι₁
    exact hb.1 hb₁

/-- **`MemF6` across a frame pop**: `LiveAgree` by
`liveAgree_pop` from the `vcover` field, the other fields by their pop lemmas. -/
theorem MemF6.pop {μ : MemMap} {σ σ' : Equiv.Bridge.VState} {m m' : Mem} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    (h : MemF6 μ σ m wild Ad) (hL : m.popFrame = .ok m') (hV : Equiv.Bridge.VState.pop σ = some σ')
    (hI : Equiv.Ops.MemInv μ σ' m') : MemF6 μ σ' m' wild Ad where
  inv := hI
  sb := Equiv.Ops.LiveBound.SizeBound.pop h.sb hL
  nc := Equiv.Ops.LiveBound.NoCopy.pop h.nc hL
  lock := lockF6_pop h.lock hL hV
  vab := h.vab.popFrame hL hV
  padG := Equiv.Ops.MemF3.padG_popFrame h.padG hL
  addr := Equiv.Whole.RelF6.AdCarry.popFrame h.addr hL
  live := liveAgree_pop h h.vcover hL hV
  owned := Equiv.Whole.RelF6.StackOwned.popFrame h.owned hL
  vcover := Equiv.Whole.RelF6.VFrameCover.pop h.vcover hV
  place := h.place.popFrame hL
  glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_popFrame h.glue.1 hL,
    h.glue.2.fixedKept h.inv.rel.mapped (Equiv.Whole.GlueF6NullBlk.fixedKept_popFrame hL)⟩
  heap := h.heap.popFrame hL
  stackSz := h.stackSz.popFrame hL

section PtrOrigin5
open Equiv.Corr (mentionsD mentionsDL atomD5 atomD5L)
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)
open Equiv.Whole.RelF3 (dvPtrs dvAids)

mutual
/-- **Where a pointer leaf of an F5 atom's value comes from** (`RelF3.ptrOrigin_atomT3` at F5):
`null`'s (or a `zeroinitializer`'s), the genv pointer of a global `@g` named in the atom (in `gl`,
by `atomD5`), or a local the atom mentions. A floating-point literal has no pointer leaf. -/
theorem ptrOrigin_atomVal5 {gl : List global_id} (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (t : Option dtyp) (e : exp dtyp) (v : dvalue)
    (ha : atomD5 gl e = true) (h : atomVal5 l genv t e = some v) :
    ∀ p ∈ dvPtrs v, p.2 = some [] ∨
      (∃ g gv, g ∈ gl ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  cases e with
  | EXP_Struct es =>
    rw [atomVal5.eq_1, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Array es =>
    rw [atomVal5.eq_2, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Vector es =>
    rw [atomVal5.eq_3, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p
      (Equiv.Whole.RelF3.dvPtrs_canon hp) with h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Cstring es =>
    rw [atomVal5.eq_4, Option.map_eq_some_iff] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    intro p hp
    simp only [dvPtrs] at hp
    rcases ptrOrigin_atomVal5L l genv es vs (by simpa [atomD5] using ha) hvs p hp with
      h | h | ⟨y, v', hy, hl, hp⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨y, v', by simpa [mentionsD] using hy, hl, hp⟩)
  | EXP_Float f =>
    cases t with
    | none => simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] at h
    | some dt =>
      rw [atomVal5.eq_5] at h
      intro p hp
      split at h
      · rename_i w hw
        cases h
        unfold denote_float_syntax_as_float at hw
        split at hw <;> (try split at hw) <;> cases hw <;> simp [dvPtrs] at hp
      all_goals cases h
  | EXP_Null =>
    intro p hp
    rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
    simp only [Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at h
    subst h
    simp only [dvPtrs, List.mem_singleton] at hp
    subst hp; exact .inl rfl
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [atomVal5.eq_6] at h
      have hg : g ∈ gl := by simpa [atomD5] using ha
      exact fun p hp => .inr (.inl ⟨g, v, hg, h, hp⟩)
    | ID_Local y =>
      intro p hp
      rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
        (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
      rcases Equiv.Whole.RelF3.ptrOrigin_atomVal2 l t _ v (by simpa [Equiv.Sim.InstrF3.atomVal3] using h)
        (fun fs => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩) p hp with h | h
      · exact .inl h
      · exact .inr (.inr h)
  | _ =>
    intro p hp
    rw [atomVal5.eq_7 _ _ _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ _ h; cases h)] at h
    rcases Equiv.Whole.RelF3.ptrOrigin_atomVal2 l t _ v (by simpa [Equiv.Sim.InstrF3.atomVal3] using h)
      (fun fs => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩) p hp with h | h
    · exact .inl h
    · exact .inr (.inr h)
/-- `ptrOrigin_atomVal5` on the fields of an aggregate literal. -/
theorem ptrOrigin_atomVal5L {gl : List global_id} (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (es : List (dtyp × exp dtyp))
    (vs : List dvalue) (ha : atomD5L gl es = true) (h : atomVal5L l genv es = some vs) :
    ∀ p ∈ dvPtrs.dvPtrsL vs, p.2 = some [] ∨
      (∃ g gv, g ∈ gl ∧ Maps.lookup g genv = some gv ∧ p ∈ dvPtrs gv) ∨
      ∃ y v', mentionsDL y es = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  match es, ha, h with
  | [], _, h =>
    simp only [atomVal5L, Option.some.injEq] at h; subst h
    intro p hp; simp [dvPtrs.dvPtrsL] at hp
  | (t, e) :: es, ha, h =>
    simp only [atomD5L, Bool.and_eq_true] at ha
    rw [atomVal5L] at h
    split at h
    · rename_i v vs' hv hvs
      cases h
      intro p hp
      simp only [dvPtrs.dvPtrsL, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases ptrOrigin_atomVal5 l genv (some t) e v ha.1.2 hv p hp with h | h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩)
      · rcases ptrOrigin_atomVal5L l genv es vs' ha.2 hvs p hp with h | h | ⟨y, v', hy, hl, hp⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨y, v', by simp [mentionsDL, hy], hl, hp⟩)
    · cases h
end

end PtrOrigin5


section TermJump5
open Equiv.Corr (mentionsD mentionsDL atomD5 atomD5L)
open Equiv.Sim.TermF5 (atomValT5 phiVals5)
open Equiv.Sim.OpdF5 (atomVal5 atomVal5L)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Sim.LocalsLive4 (GlobalPtr)

/-- `RelF4.phiVals4_mem` over `phiVals5`. -/
theorem phiVals5_mem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : List ((local_id × phi dtyp) × List (metadata dtyp))) (vs : List (local_id × dvalue)),
    phiVals5 l genv f ps = some vs → ∀ iv ∈ vs, ∃ fm dt args md k e,
      ((iv.1, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧ atomValT5 l genv (some dt) e = some iv.2
  | [], vs, h, iv, hiv => by cases h; cases hiv
  | ((id, Phi fm dt args), md) :: ps, vs, h, iv, hiv => by
    unfold phiVals5 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        rcases List.mem_cons.1 hiv with rfl | hiv
        · obtain ⟨k, hk⟩ := Equiv.Whole.RelF3.assoc_mem _ _ _ hop
          exact ⟨fm, dt, args, md, k, op, List.mem_cons_self .., hk, hv⟩
        · obtain ⟨fm', dt', args', md', k, e, hm, hk, he⟩ := phiVals5_mem l genv f ps vs' hvs iv hiv
          exact ⟨fm', dt', args', md', k, e, List.mem_cons_of_mem _ hm, hk, he⟩
      · cases h
    · cases h

/-- `RelF4.phiVals4_fst` over `phiVals5`. -/
theorem phiVals5_fst (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : Equiv.Corr.VPhis) (vs : List (local_id × dvalue)), phiVals5 l genv f ps = some vs →
      vs.map Prod.fst = Equiv.Corr.phiIds ps
  | [], vs, h => by cases h; rfl
  | ((id, Phi fm dt args), md) :: ps, vs, h => by
    unfold phiVals5 at h
    split at h
    · split at h
      · rename_i v vs' _ hvs
        cases h
        simp [Equiv.Corr.phiIds, phiVals5_fst l genv f ps vs' hvs]
      · cases h
    · cases h

/-- `RelF4.phiVals4_getElem` over `phiVals5`. -/
theorem phiVals5_getElem (l : Vellvm.Semantics.Handlers.local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (f : block_id) :
    ∀ (ps : Equiv.Corr.VPhis) (vs : List (local_id × dvalue)), phiVals5 l genv f ps = some vs →
      ∀ (i : Nat) x fm dt args md, ps[i]? = some ((x, Phi fm dt args), md) →
      ∃ e v, Vellvm.Utils.Assoc.assoc f args = some e ∧ vs[i]? = some (x, v) ∧
        atomValT5 l genv (some dt) e = some v
  | [], vs, h, i, _, _, _, _, _, hi => by simp at hi
  | ((id, Phi fm dt args), md) :: ps, vs, h, i, x, fm', dt', args', md', hi => by
    unfold phiVals5 at h
    split at h
    · rename_i op hop
      split at h
      · rename_i v vs' hv hvs
        cases h
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq, phi.Phi.injEq] at hi
          obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hi
          exact ⟨op, v, hop, rfl, hv⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hi ⊢
          exact phiVals5_getElem l genv f ps vs' hvs i x fm' dt' args' md' hi
      · cases h
    · cases h

/-- `RelF4.ptr_of_phis4` over `phiVals5`: a pointer leaf of a φ-extended local is `null`'s, a source
local's, or a leaf of the genv value of a global in `gl` named anywhere in the φ operand (`hat`,
`atomD5`); `hgl` gives such a leaf the property `P`. -/
theorem ptr_of_phis5 {P : Equiv.Bridge.VPtr → Prop} {gl : List global_id}
    {l : Vellvm.Semantics.Handlers.local_env}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hφ : phiVals5 l genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv, P p)
    {i : raw_id} {v : dvalue} (hv : Maps.lookup i (addAll l vs) = some v) :
    Maps.lookup i l = some v ∨ ∀ p ∈ dvPtrs v, p.2 = some [] ∨ P p ∨
      ∃ y v' fm dt args md k e, ((i, Phi fm dt args), md) ∈ ps ∧ (k, e) ∈ args ∧
        mentionsD y e = true ∧ Maps.lookup y l = some v' ∧ p ∈ dvPtrs v' := by
  rcases Equiv.Whole.RelF3.lookup_addAll_cases i v vs l hv with hm | hl
  · obtain ⟨fm, dt, args, md, k, e, hps, hk, he⟩ := phiVals5_mem l genv f ps vs hφ (i, v) hm
    refine .inr fun p hp => ?_
    rcases ptrOrigin_atomVal5 l genv (some dt) e v (hat i fm dt args md hps (k, e) hk) he p hp with
      h | ⟨g, gv, hg, hlk, hp'⟩ | ⟨y, v', hy, hl, hp'⟩
    · exact .inl h
    · exact .inr (.inl (hgl g gv hg hlk p hp'))
    · exact .inr (.inr ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩)
  · exact .inl hl

/-- **`LiveF6` across an F5 jump** (`WalkCallF5.liveF4_jump5` at `LiveF6`): a φ value's pointer leaf
is `null`'s, a source local's, or a leaf of a global's genv value (`hgl`, from `GlobalsLive4`),
whose block is `global`/`const`, alive, visible and unpadded (`GlobalPtr`). -/
theorem liveF6_jump5 {μ : MemMap} {ex : Option local_id} {x x' : VPos} {ρ' : Env} {ρ : Env}
    {mem : Mem} {gl : List global_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {f : block_id} {wild : Bool}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hL : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) (hφ : phiVals5 (locals x.st) genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv, GlobalPtr μ mem p)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hN : Equiv.Whole.RelF6.NoprovOk6 wild ρ')
    (hlog : x'.log = x.log) (hst : locals x'.st = addAll (locals x.st) vs)
    (hvm : Equiv.Whole.F6.vmem x'.st.1 = Equiv.Whole.F6.vmem x.st.1) :
    Equiv.Whole.RelF6.LiveF6 μ ex x' ρ' mem wild := by
  obtain ⟨⟨hL0, -, hL1, hLM⟩, hSL, hHL, hAO, hPG, hAI, hMP⟩ := hL
  refine ⟨⟨fun i v hv p hp => ?_, hN, fun i v hv aid ha => ?_, fun aid le h => hLM aid le (hlog ▸ h)⟩,
    fun aid b base k h1 h2 h3 => hlog ▸ hSL aid b base k h1 h2 h3,
    fun aid b base k fam h1 h2 h3 => hlog ▸ hHL aid b base k fam h1 h2 h3, fun i v hv hi aid ha hgc => ?_,
    hPG, ⟨hAI.1, hlog ▸ hAI.2.1, hlog ▸ hAI.2.2⟩, hMP.congr hvm hlog⟩
  · rw [hst] at hv
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact hL0 i v hv p hp
    · rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · cases wild
        · exact .inr h
        · exact .inr (.inl h)
      · obtain ⟨addr, aid, -, -, -, rfl, -⟩ := hP; cases wild <;> exact .inl ⟨aid, rfl⟩
      · exact hL0 y v' hl p hp'
  · rw [hst] at hv
    rw [hlog]
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact (hL1 i v hv aid ha).imp_right (Or.imp_left (Equiv.Whole.RelF4.heapAid_of_log hlog))
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', -, -, -, -, -, -, -, -, -, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, hkind, -⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · exact (hL1 y v' hl aid (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')).imp_right
          (Or.imp_left (Equiv.Whole.RelF4.heapAid_of_log hlog))
  · rw [hst] at hv
    rcases ptr_of_phis5 hφ hat hgl hv with hv | h
    · exact hAO i v hv hi aid ha hgc
    · obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      rcases h p hp with h | hP | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · obtain ⟨addr, aid', b, base, k, rfl, hb, hk, -, hlv, hh, hpad⟩ := hP
        obtain rfl : aid' = aid := by simpa using hpa
        exact ⟨b, base, k, hb, hk, hlv, hh, hpad⟩
      · refine hAO y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp') hgc
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this

/-- **`LocalsInLogG`/`MemInLogG` across an F5 jump** (`RelF4.localsInLogG_jump` with `phiVals5`):
the φs write locals only, from a source local's value (not `argv`'s: `hxa`), `null`'s or a leaf of
a global's genv value (`hgl`); memory, globals and the log are unchanged. -/
theorem localsInLogG_jump5 {q : mcfg dtyp} {ex : Option local_id} {x x' : VPos}
    {gl : List global_id} {genv : Vellvm.Semantics.Handlers.Global.global_env} {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)}
    (hLG : Equiv.Whole.RelF4.LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hφ : phiVals5 (locals x.st) genv f ps = some vs)
    (hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true)
    (hgl : ∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv,
      ∀ aid ∈ dvAids (DVALUE_Base (DVALUE_Pointer p)), (GlueF4.logG q x aid).isSome = true)
    (hxa : ∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false)
    (hlog : x'.log = x.log) (hglob : globals x'.st = globals x.st) (hmem : x'.st.1 = x.st.1)
    (hst : locals x'.st = addAll (locals x.st) vs) :
    Equiv.Whole.RelF4.LocalsInLogG q x' ex ∧ GlueF4.MemInLogG q x' := by
  have hL : GlueF4.logG q x' = GlueF4.logG q x := by
    funext aid; simp only [GlueF4.logG, GlueF4.globalLogE, hlog, hglob]
  refine ⟨fun i v hv hi aid ha => ?_, fun a mb aid0 hr h0 aid ha => ?_⟩
  · rw [hL]
    rw [hst] at hv
    obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
    rcases ptr_of_phis5 hφ hat hgl hv with hl | h
    · exact hLG i v hl hi aid ha
    · rcases h p hp with h | hP | ⟨y, v', fm, dt, args, md, k, e, hps, hk, hy, hl, hp'⟩
      · rw [hpa] at h; cases h
      · exact hP aid (by obtain ⟨a', o'⟩ := p; simp only at hpa; subst hpa
                         simp [dvAids, Equiv.Bridge.VPtr.aid?])
      · refine hLG y v' hl (fun hey => ?_) aid
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs hpa hp')
        have := hxa y hey i fm dt args md hps (k, e) hk
        rw [hy] at this; cases this
  · rw [hL] at h0 ⊢
    rw [hmem] at hr
    exact hMLG a mb aid0 hr h0 aid ha

end TermJump5


section TermRoots5
open Equiv.Sim.TermF5 (atomValT5 phiVals5)

/-- **`RootsF4` across an F5 jump** (`RelF4.rootsF4_jump` with `phiVals5`): inherited slots keep
their values, and a φ that defines a root copies a root local (`rootPhi_args`). -/
theorem rootsF4_jump5 {m : Module} {w : FnWit} {d : VDef} {fn : Func} (hR : Equiv.Corr.FuncRel m w d fn)
    {μ : MemMap} {s : St} {sc : Equiv.Corr.Scope} {dead : List local_id}
    {l : Vellvm.Semantics.Handlers.local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {ρ ρ' : Env} {src : block_id} {k : Nat} {vbt : VBlock} {vs : List (local_id × dvalue)}
    (hvbt : vbt ∈ d.df_instrs.blks) (hlen : sc.length = ρ.size)
    (hn : (sc.filterMap id).Nodup)
    (hnd : ((sc.take k).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup)
    (hφ : phiVals5 l genv src vbt.blk_phis = some vs)
    (hJ : Equiv.Sim.TermF4Edge.JumpSrc (Equiv.Whole.RelF4.maskSc dead sc) ρ src k vbt.blk_phis ρ')
    (hRoots : Equiv.Whole.RelF4.RootsF4 μ d sc l ρ s) :
    Equiv.Whole.RelF4.RootsF4 μ d (sc.take k ++ (Equiv.Corr.phiIds vbt.blk_phis).map some)
      (addAll l vs) ρ' s := by
  obtain ⟨ws, rfl, hwl, hsrc⟩ := hJ
  have hfst := phiVals5_fst l genv src _ vs hφ
  have hpn : (Equiv.Corr.phiIds vbt.blk_phis).Nodup := (List.nodup_append.1 hnd).2.1
  have htl : (sc.take k).length = min k ρ.size := by rw [List.length_take, hlen]
  intro x hx v q hv hq
  simp only [Equiv.Whole.RelF4.llF4] at hq
  cases hi : (sc.take k ++ (Equiv.Corr.phiIds vbt.blk_phis).map some).idxOf? (some x) with
  | none => rw [hi] at hq; cases hq
  | some n =>
    rw [hi] at hq
    have hsl := Equiv.Whole.RelF4.slot_of_idxOf? hi
    dsimp only at hq
    rw [LLVM2Lean.IR.Env.getElem?_jump] at hq
    by_cases hlt : n < (sc.take k).length
    · -- an inherited slot
      rw [List.getElem?_append_left hlt, List.getElem?_take] at hsl
      have hnk : n < k := by rw [List.length_take] at hlt; omega
      rw [if_pos hnk] at hsl
      rw [if_pos (by omega)] at hq
      have hxs : x ∉ Equiv.Corr.phiIds vbt.blk_phis := fun hm =>
        (List.nodup_append.1 hnd).2.2 x (List.mem_filterMap.2 ⟨some x, by
          rw [List.mem_iff_getElem?]; exact ⟨n, by rw [List.getElem?_take, if_pos hnk]; exact hsl⟩,
          rfl⟩) x hm rfl
      have hl : Maps.lookup x (addAll l vs) = Maps.lookup x l :=
        Equiv.Sim.Term.lookup_addAll_not x vs l (by rw [hfst]; exact hxs)
      have hv' : Equiv.Whole.RelF4.lvF4 l x = some v := by
        simpa only [Equiv.Whole.RelF4.lvF4, hl] using hv
      refine hRoots x hx v q hv' ?_
      simp only [Equiv.Whole.RelF4.llF4, Equiv.Whole.RelF4.idxOf?_of_slot hn hsl]; exact hq
    · -- a φ slot
      have hge : (sc.take k).length ≤ n := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hge, List.getElem?_map] at hsl
      rw [if_neg (by omega)] at hq
      obtain ⟨j, hj⟩ : ∃ j, n - (sc.take k).length = j := ⟨_, rfl⟩
      have hj' : n - min k ρ.size = j := by rw [← hj, htl]
      rw [hj'] at hq
      rw [hj] at hsl
      cases hpj : (Equiv.Corr.phiIds vbt.blk_phis)[j]? with
      | none => rw [hpj] at hsl; cases hsl
      | some x' =>
        rw [hpj] at hsl
        simp only [Option.map_some, Option.some.injEq] at hsl
        subst hsl
        simp only [Equiv.Corr.phiIds, List.getElem?_map] at hpj
        cases hp : vbt.blk_phis[j]? with
        | none => rw [hp] at hpj; cases hpj
        | some p =>
          rw [hp] at hpj
          obtain ⟨⟨x0, ph⟩, md⟩ := p
          obtain ⟨fm, dt, args⟩ := ph
          simp only [Option.map_some, Option.some.injEq] at hpj
          subst hpj
          obtain ⟨e, v0, hae, hvj, hav⟩ := phiVals5_getElem l genv src _ vs hφ j x0 fm dt args md hp
          obtain ⟨kk, hke⟩ := Equiv.Whole.RelF3.assoc_mem _ _ _ hae
          have hpm : ((x0, Phi fm dt args), md) ∈ vbt.blk_phis := List.mem_of_getElem? hp
          obtain ⟨y, hye, hyr⟩ := Equiv.Whole.RelF4.rootPhi_args hR hvbt hpm hx _ hke
          simp only at hye; subst hye
          obtain ⟨lvl, hsy, hwj⟩ := hsrc j x0 fm dt args md y hp hae
          have hsy' := (Equiv.Whole.RelF4.maskSc_getElem? hsy).1
          have hlx : Maps.lookup x0 (addAll l vs) = Maps.lookup y l := by
            rw [Equiv.Sim.Term.lookup_addAll_mem x0 v0 vs l (by rw [hfst]; exact hpn)
              (List.mem_of_getElem? hvj)]
            simpa [atomValT5, Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3,
              Equiv.Sim.InstrF2.atomVal2, atomVal] using hav.symm
          have hv' : Equiv.Whole.RelF4.lvF4 l y = some v := by
            simpa only [Equiv.Whole.RelF4.lvF4, hlx] using hv
          refine hRoots y hyr v q hv' ?_
          simp only [Equiv.Whole.RelF4.llF4, Equiv.Whole.RelF4.idxOf?_of_slot hn hsy', ← hwj]
          exact hq

end TermRoots5


section TermRet6
open Equiv.Bridge (TyRel ValRel)
open Equiv.Ops (MemF3)
open Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (RunsTo)

/-- **`MemPtrsLive6` survives the callee frame's pop**: `popFrame`
only kills the frame's blocks, which are stack blocks (`Mem.Wf.owned`). Kinds, visibility and write
permission are unchanged, and a global/const block keeps its record, so every `AdmAid6` disjunct and
`ArgvOnly4`'s block facts move from `m` to `m'` (`TermStepF6Ret.liveValF6_pop`'s twin). -/
theorem memPtrsLive6_pop {μ : MemMap} {y : VPos} {m m' : Mem} {fr : LLVM2Lean.IR.Frame}
    {frs : List LLVM2Lean.IR.Frame} {wild : Bool} (hl : MemPtrsF6Defs.MemPtrsLive6 μ y m wild)
    (hw : m.Wf) (hf : m.frames = fr :: frs) (h : m.popFrame = .ok m') :
    MemPtrsF6Defs.MemPtrsLive6 μ y m' wild := by
  have hmeta : ∀ b k, m.meta? b = some k → m'.meta? b =
      some (if b ∈ fr.blks then { k with live := .dead } else k) := by
    intro b k hk
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h, hk]; rfl
  intro a mb o hr hn
  obtain ⟨h0, h1⟩ := hl a mb o hr hn
  refine ⟨h0, fun aid ha => ?_⟩
  obtain ⟨hA, hG⟩ := h1 aid ha
  refine ⟨?_, fun hg => ?_⟩
  · rcases hA with ⟨b, r, k, hb, hk, hkind⟩ | ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ |
      ⟨le, b, k, hlg, hb, hk, hh, hro, hs, hp⟩
    · exact .inl ⟨b, r, _, hb, hmeta b k hk, by split <;> exact hkind⟩
    · exact .inr (.inl ⟨b, r, _, fam, hb, hmeta b k hk, by split <;> exact hkind, hpad, hlog⟩)
    · refine .inr (.inr ⟨le, b, _, hlg, hb, hmeta b k hk, by split <;> exact hh, ?_,
        by split <;> exact hs, hp⟩)
      split <;> simpa [LLVM2Lean.IR.BlockMeta.readOnly] using hro
  · obtain ⟨b, r, k', hb, hk', hkind'⟩ := hg
    rw [LLVM2Lean.IR.Mem.meta?_popFrame hf h] at hk'
    obtain ⟨k, hk, hkk⟩ := Option.map_eq_some_iff.1 hk'
    have hkind : k.kind = .global ∨ k.kind = .const := by
      rw [← hkk] at hkind'; split at hkind' <;> exact hkind'
    obtain ⟨b2, r2, k2, hb2, hk2, hl2, hh2, hp2⟩ := hG ⟨b, r, k, hb, hk, hkind⟩
    rw [hb] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hk] at hk2; cases hk2
    have hnb : b ∉ fr.blks := by
      intro hbf
      obtain ⟨k3, hk3, hst, -⟩ := hw.owned fr (by rw [hf]; simp) b hbf
      rw [hk] at hk3; cases hk3
      rcases hkind with hg | hg <;> rw [hg] at hst <;> cases hst
    refine ⟨b, r, k, hb, ?_, hl2, hh2, hp2⟩
    rw [hmeta b k hk]; simp [hnb]

/-- **`ret`, F6** (`WalkCallF5.atTerm_ret5` at F6): a block that returns `w` on LLVM2Lean's side and
`v` on Vellvm's makes `StepF6G`'s alternative 1, at `μ' = μ` and `y = x`. `MemF6` after the pop is
`MemF6.pop`; popping the frame keeps the counter, so `RetK6`'s `OracleFrom6` is
`hO`. -/
theorem atTerm_ret6 {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} 
    {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {ex : Option local_id}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {w : Val} {wild : Bool}
    {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop}
    {New : N → Z → BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New] {Bx : VPos → Prop}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret)
    (hv : ValRel μ.ι dt v w)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hruns : RunsTo F (denote_terminator x.top.term) x.st (.inr v) st)
    (hcode : x.top.code = [])
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF6 μ st.1 s.mem wild Ad)
    (hInv : InvF6 μ ex x cl ρ s.mem wild) (hAd : s.addrs.globals = cl.s0.addrs.globals)
    (hMLG : GlueF4.MemInLogG q { x with st := st }) (hCG : GlueF4.ConstGlobals μ q genv s.mem)
    (hUO : UnnamedOk6 q μ st s.mem) (hMP : MemPtrsF6Defs.MemPtrsLive6 μ { x with st := st } s.mem wild)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret w))).run o s)
    (hO : OracleFrom6 (VStep6 q F) Rq o x (FVM.HasTicks.tick s .int))
    (hRP : ∀ s' : St, (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      RetValOkAt6 F x w wild ∧ RetLive6 q F μ x s'.mem wild)
    (hos : s.os.started = false) :
    StepF6 F m o q R μ x cv cl wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  letI : Who := Who.main
  obtain ⟨⟨fr, hfr⟩, hac, ⟨a, hxs⟩, hat, -, hAF, -⟩ := hFL
  obtain ⟨s', hlv, hm', h1, h2, h3, h4⟩ :=
    Equiv.Sim.L.leaveU_ret_F1 (fn := cl.fn) (o := o) (ρ := ρ) (v := w) hva hnr hpa hra hfr hac hxs
  have hp : s.mem.popFrame = .ok s'.mem := by
    rw [hm']; simp only [Mem.popFrame, hfr]
  have hs' : ((s.setMem s'.mem).setActive (s.setMem s'.mem).active.tail).setActs
      (s.setMem s'.mem).acts.tail = s' := by
    have hlv' := Equiv.Sim.L.run_leaveU_ret (fn := cl.fn) (ρ := ρ) (v := w) (o := o) hva hnr
      (Equiv.Sim.L.exitParams_plain _ _ hpa)
      (by rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl)
      (by rw [Equiv.Sim.L.capRestr_plain _ hpa]; rfl) hp
    rw [hlv'] at hlv
    exact (Prod.mk.inj (FVM.T.ret.inj hlv).2).2
  have hrunL : ∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s') := fun X => by
    rw [hL X]
    simp only [leaveB, FVM.blockStep_lift_bind, FVM.blockStep_pure]
    rw [run_bind_ret hlv]; rfl
  obtain ⟨hwk0, hRL⟩ := hRP s' hrunL
  have hwk := hwk0.apply hruns
  have hCK' : Equiv.Whole.RelF6.CalleeKeep6Os cl.s0 s' := by
    obtain ⟨hCa, hCg, hCv⟩ := hInv.2.2.2.1
    refine ⟨⟨?_, ?_, fun b k hk hst hh => ?_⟩, fun _ => by rw [← hs']; exact hos⟩
    · rw [← hs']; exact hAd
    · intro b k hk hg hl hh
      obtain ⟨k1, hk1, hkk, hl1, hh1⟩ := hCg b k hk hg hl hh
      have hnf : b ∉ fr.blks := by
        intro hb
        obtain ⟨k2, hk2, hst, -⟩ := hMF.inv.wf.owned fr (by rw [hfr]; simp) b hb
        have : k1 = k2 := by
          have := hk1; simp only [StG.setMem] at this; rw [this] at hk2; exact Option.some.inj hk2
        subst this; rw [hkk] at hst; rcases hg with hg | hg <;> rw [hg] at hst <;> cases hst
      refine ⟨k1, ?_, hkk, hl1, hh1⟩
      rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
      simp [hnf]
    · obtain ⟨k1, hk1, hh1⟩ := hCv b k hk hst hh
      refine ⟨if b ∈ fr.blks then { k1 with live := .dead } else k1, ?_, ?_⟩
      · rw [LLVM2Lean.IR.Mem.meta?_popFrame hfr hp, show s.mem.meta? b = some k1 by simpa using hk1]
        rfl
      · split <;> exact hh1
  have hAF' : s'.accessFree = true := by
    rw [← hs']
    -- `accessFree` asks the `errno` object's right too (`StG.accessFree`,
    -- `LLVM2Lean/IR/Sem/State.lean:1361-1367`); popping keeps `addrs` and drops an activation
    simp only [StG.accessFree, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.all_eq_true] at hAF ⊢
    exact ⟨hAF.1, ⟨hAF.2.1.1, fun a ha =>
      hAF.2.1.2 a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩,
      hAF.2.2.imp_right fun h a ha => h a (List.mem_of_mem_tail (show a ∈ s.acts.tail from ha))⟩
  have hdt : dt = cv.dt := Equiv.Sim.Instr.TyRel.inj hty hTy
  subst hdt
  obtain ⟨hRF, hg1, hg0⟩ := hFV
  refine .inl (.inl ⟨v, w, st, s', μ, hV, hRF, ?_, hrunL, ⟨h2, h3, h4.trans hat, h1⟩,
    Equiv.Bridge.MemMap.Le.refl μ, hv, hwk, fun fm hfs => ?_, ?_,
    Equiv.Whole.GlueF3.FixedKept.pop hInv.2.2.1 hfr hp, hCK', hAF', x, .refl x, rfl, hcode, hruns,
    Equiv.Whole.RunHypF3.LogExt.refl _, Equiv.Whole.RelF3.logMatch_popFrame hInv.1.1.2.2.2 hp,
    Equiv.Whole.RelF3.stackLogged_popFrame hInv.1.2.1 hp,
    Equiv.Whole.RelF3.alignInv_popFrame hInv.1.2.2.2.2.2.1 hp,
    ⟨⟨Equiv.Whole.RelF4.heapLogged_popFrame hInv.1.2.2.1 hp,
      fun v' st'' h => by obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h; exact hMLG,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        rw [hg1]; exact GlueF4.constGlobals_popFrame hCG hp,
      GlueF4.blockSane4_popFrame hInv.2.2.2.2 hp⟩, by rw [← hs']; exact hO, hRL,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        exact RelF6Unnamed.unnamedOk6_pop hUO hp,
      fun v' st'' h => by
        obtain ⟨-, rfl⟩ := Equiv.Whole.RunHypF3Reach.RunsTo.det hruns h
        exact memPtrsLive6_pop hMP hMF.inv.wf hfr hp⟩⟩)
  · simp only [globals] at hg1 hg0; rw [hg1, hg0]
  · obtain ⟨σ', hpop, hI⟩ := Equiv.Ops.MemInv.pop hMF.inv hp
    have hσ := Equiv.Ops.runMemE_pop_ret _ _ hpop
    rw [Equiv.Whole.RelF3.vpop_memAfter hfs] at hσ
    cases hσ
    exact MemF6.pop hMF hp (Equiv.Whole.RelF3.vpop_memAfter hfs) hI
  · exact Equiv.Whole.GlueF3.StackKept.pop hInv.2.1 hMF.inv.wf hfr hp

end TermRet6

/-! ## The terminator step -/

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The returned value's producer obligation, F6** (CallDef6 (c)): at a `Reach6` terminator position
whose LLVM2Lean block returns `v` with state `s'`, `v` has no provenance-free pointer (`RetValOk6`,
the caller's (L4)) and Vellvm's returned value may be bound in the caller (`RetLive6` at the popped
memory). It is a named premise of `termStep6`. At `wild`: from `AtTermF6 … wild`,
`RetValOkAt6 F x v wild ∧ RetLive6 … wild`. At `true` the first is `RetValOk6V v' v true` (`WildPairV`,
the pairing clause) for every value `v'` Vellvm's `ret` at `x` returns, and the second admits a wildcard
leaf; the default `wild := false` uses `RetValOk6 v`. -/
def RetProd6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := AddrAgreeNoArgv) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → Reach6 p F x →
    AtTermF6 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) x cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x) wild Ad →
    ∀ (v : Val) (s' : St), (∀ X, cl.run X = .ret [] (.ok (.inr (.ret v)), s')) →
      RetValOkAt6 F x v wild ∧ RetLive6 (Equiv.Corr.lower p) F μ x s'.mem wild

/-- **The terminator step, F6** (`RelF6Lock.TermStep6`; `WalkCallF5.atTerm_step5` at F6): return,
jump or UB. A terminator head has empty code, so it makes no request (`Rq6 x = []`) and its jump is
one `VStep6` step (`NoLibHead` and `CallPin` hold vacuously); the successor is entered with the
counter unchanged, and `Reach6` extends by that step. At any request map `Rq` that is standard
(`F6.RqStd Rq`): a terminator head has no malloc, so
`Rq x = Rq6 x = []`. `termStep6` is the instance at `Rq6` (`rqStd_rq6`). -/
theorem termStep6Rq {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {E : N → Prop} {New : N → Z → BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : VPos → Prop} (hRqS : Equiv.Whole.F6.RqStd Rq)
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hRP : RetProd6 p ws m F genv o wild (Rq := Rq) (Ad := Ad)) :
    TermStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hG hGLog hLib hRx hA
  have hRP' := hRP hH hRx hA
  letI : Who := Who.main
  obtain ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩ := hH
  obtain ⟨lb, b, vb, sc0, st, ρ, s, hb, hvb, hcur, hsc, hE, hV, hFV, hFL, hMF, hGL4, hAd, hPd, hInv, hrun,
    hS, hpos, hRoots, hActs, hLGx, hMLG, hCG, hUO, hosT, hO⟩ := hA
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  obtain ⟨d', w', hd', -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hd] at hd'; cases hd'
  obtain ⟨vb', hvb', sc0', -, -, -, -, hsc', hterm⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0 = sc0' := List.append_cancel_right (Option.some.inj hsc')
  subst e0
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  -- F6's fragment facts of `d` (`Corr.FactsF6`)
  obtain ⟨hpa0, hpa1, hfa⟩ := Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm
  have hokt : Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) vb.blk_term.1.2 = true :=
    Equiv.Corr.FactsF6.termOkD5_of_inF6 hp hdm hmem
  have hφall := Equiv.Corr.FactsF6.phiOkD5_of_inF6 hp hdm
  have hφP := Equiv.Corr.FactsF6.phiOpdPtrOk_of_inF6 hp hdm
  have hFP := Equiv.Corr.FactsF6.termOpdPtrOk_of_inF6 hp hdm hmem
  have hGl : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), Equiv.Sim.InstrF4Mem.GlobalOpd m (EXP_Ident (ID_Global g)) :=
    fun g hg => Equiv.Sim.TermF4Edge.globalOpd_of_mem hC hg
  have hva := hR.va
  have hra := hR.retAttrs_empty hpa0
  have hpa' : cl.fn.paramAttrs.all (· == {}) = true := by
    simpa [List.all_eq_true] using hR.paramAttrs_empty hpa1
  have hnr : cl.fn.attrs.noreturn = false := Equiv.Corr.inertAttrsL.noreturn (hR.attrs_inert hfa)
  have hLX : ∀ X, cl.run X =
      (blockStep (termB {} m (Module.call {} m) cl.f cl.fn ρ b.term)).run o s :=
    fun X => by rw [hrun X, Equiv.Whole.RelF1.termB_indep (Y := Module.call {} m) hterm]
  -- the terminator on the masked scope (D-0019)
  have hnd0 : (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, Equiv.Corr.termMentionsD y vb.blk_term.1.2 = false) ∧
      (∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d, ∀ b ∈ d.df_instrs.blks,
        Equiv.Whole.RelF4.phisMentionsD y b.blk_phis = false) := by
    refine ⟨fun y hy => ?_, fun y hy b hb => ?_⟩
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.2
    · have h' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hb
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff] at h'
      exact h'.1.1
  have hterm' := Equiv.Whole.RelF4.termRel_mask hnd0.1 hnd0.2 hterm
  -- `AtTermF6`'s memory invariant is `MemF6 … wild` (read at `wild`, no weakening)
  have hMFw : MemF6 μ st.1 s.mem wild Ad := hMF
  rcases Equiv.Sim.TermF5Edge.term_sim_edge5 (cfg := {}) (call := Module.call {} m) (f := cl.f)
      (iid := vb.blk_term.1.1) (md := vb.blk_term.2) (genv := genv) hE.toEnvRel hterm' hokt hFP hφall hφP hGl
      hra hfacts.term o s hGL4
      (fun _ _ hp => Equiv.Sim.TermF3.ptrAddr_of_memRel hMF.inv.rel hMF.inv.wf.nonnull hp) with
    ⟨dt, v, xv, hty, hv, hV', hL'⟩ | ⟨hvt0, hvoid, hV', ht⟩ | ⟨msg, why, hV', hL'⟩ |
    ⟨tgt, vbt, jj, tb, vs', ρ'', hft, hlab, htb, hV', hL', hφ', hEnv, hN4, hedge, hJS⟩
  · -- ret
    refine atTerm_ret6 hTy hty hv hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans (hV' r k _ rfl hFV.2.1)) ?_ hpcode hFV hFL hMFw
      hInv hAd (by rw [← hpst]; exact hMLG) hCG (by rw [← hpst]; exact hUO) (by rw [← hpst]; exact hInv.1.2.2.2.2.2.2) (fun X => (hLX X).trans hL') hO (hRP' _) hosT
    intro T O r hr k
    rw [hpt, hpst]
    exact hV' r k _ rfl hFV.2.1
  · -- ret void
    have hvt : vb.blk_term = ((vb.blk_term.1.1, TERM_Ret_void), vb.blk_term.2) := by
      rw [← hvt0]
    refine atTerm_ret6 hTy (hvoid ▸ Equiv.Bridge.TyRel.void) Equiv.Bridge.ValRel.none hva hnr hpa' hra
      (fun r hr k => (hV r hr k).trans ?_) ?_ hpcode hFV hFL hMFw hInv hAd (by rw [← hpst]; exact hMLG) hCG
      (by rw [← hpst]; exact hUO) (by rw [← hpst]; exact hInv.1.2.2.2.2.2.2) (fun X => by rw [hrun X, ht]; rfl) hO
      (hRP' _) hosT
    · rw [hvt, VRun_term_ret_void]; exact .refl _
    · intro T O r hr k
      rw [hpt, hpst, hvt, VRun_term_ret_void]; exact .refl _
  · -- UB in the terminator
    exact .inl (.inr (.inl ⟨msg, why, s, fun r hr _ _ k => (hV r hr k).trans (hV' r k _ rfl),
      fun X => (hLX X).trans hL'⟩))
  · -- jump: an `S5` step (`VStep.jump`), `R_F5` at the target's entry with the same `μ` and counter
    obtain ⟨tt, htt, hne, -, -, -, pl, hpl, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok hedge
    have htt' : cl.fn.blocks[jj.target]? = some tt := htt
    rw [htb] at htt'; cases htt'
    have hvbt : Equiv.Whole.Scope.vblockOf w d jj.target = some vbt := by
      simp [Equiv.Whole.Scope.vblockOf, hlab, hft]
    have hid : vbt.blk_id = tgt := by simpa [Equiv.Corr.findBlock] using List.find?_some hft
    obtain ⟨vb2, hvb2, hsc2⟩ := Equiv.Whole.Scope.jump_scope hR hW hsc htb hpl hdom
    rw [hvbt] at hvb2; cases hvb2
    obtain ⟨vb3, hvb3, sc3, hhead3, -⟩ := Equiv.Whole.Scope.blockRel_at hR htb
    rw [hvbt] at hvb3; cases hvb3
    simp only [hne, ↓reduceIte] at hhead3
    obtain ⟨-, -, -, -, -, hpp, -⟩ := hhead3
    have hnd := Equiv.Whole.Scope.jump_nodup hR hW hsc htb hvbt hpl hdom
    have hnd' : (((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code)).take
        tb.inherit).filterMap id ++ Equiv.Corr.phiIds vbt.blk_phis).Nodup := by
      rw [← Equiv.Whole.RelF4.maskSc_take]
      exact hnd.sublist ((Equiv.Whole.RelF4.maskSc_filterMap_sublist _ _).append_right _)
    have hEj := Equiv.Whole.RelF4.EnvRel.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (hEnv hpp hnd')
    rw [Equiv.Whole.Scope.jump_ctx hW htb hpl hdom] at hEj
    simp only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.RelF4.maskSc_idem] at hEj
    have hfind : RM.find tgt cv.bmap = some vbt := by
      rw [hbmap]; exact Equiv.Whole.Rel.find_ocfg_map hft
    have hφc : Equiv.Sim.TermF5.phiVals5 (locals st) (globals st) cv.cur vbt.blk_phis = some vs' := by
      rw [← hcur, hFV.2.1]; exact hφ'
    have hφg : Equiv.Sim.TermF5.phiVals5 (locals x.st) genv x.top.cur vbt.blk_phis = some vs' := by
      rw [hpst, hpc]; exact hφ'
    have hφx : Equiv.Sim.TermF5.phiVals5 (locals x.st) (globals x.st) x.top.cur vbt.blk_phis =
        some vs' := by
      rw [hpst, hFV.2.1, hpc]; exact hφ'
    have hvbt_mem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hft
    -- the φ operands of the target are F5 atoms over the module's globals
    have hat : ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ vbt.blk_phis →
        ∀ a ∈ args, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) a.2 = true := by
      intro i fm dt args md hps a ha
      have h := List.all_eq_true.1 (hφall vbt hvbt_mem) _ hps
      simp only [Equiv.Corr.phiOkD5, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨k0, e0⟩ := a
      exact h.2 _ ha
    -- and mention no `argv`
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y → ∀ i fm dt args md,
        ((i, Phi fm dt args), md) ∈ vbt.blk_phis → ∀ a ∈ args, Equiv.Corr.mentionsD y a.2 = false := by
      intro y hy i fm dt args md hps a ha
      have hnm := Equiv.Corr.argvUnusedD_of (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy
      rw [List.any_eq_false] at hnm
      have hb : Equiv.Corr.blockMentionsD y vbt = false := by
        cases h : Equiv.Corr.blockMentionsD y vbt
        · rfl
        · exact absurd h (by simpa using hnm vbt hvbt_mem)
      unfold Equiv.Corr.blockMentionsD at hb
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hb
      have h1 := hb.1.1 _ hps
      simp only [List.any_eq_true, not_exists, not_and] at h1
      cases hc : Equiv.Corr.mentionsD y a.2
      · rfl
      · exact absurd hc (h1 a ha)
    let x' : VPos := ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
      withLocals st (addAll (locals st) vs'), x.log⟩
    have hstep : Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F x x' := by
      have hfind' : RM.find tgt x.top.bmap = some vbt := by rw [← hS.1]; exact hfind
      have h := Equiv.Whole.RunHypF3.VStep.jump (q := Equiv.Corr.lower p) (F := F) x.top x.callers x.st x.st
        (withLocals x.st (addAll (locals x.st) vs')) x.log tgt vbt hpcode
        (fun r hr k => by rw [hpt]; exact hV' r k _ (by rw [hpst])) hfind'
        (fun r hr k => Equiv.Sim.TermF5.VRun_phis5 r _ _ k x.st vs' hφx)
      show Equiv.Whole.RunHypF3.VStep (Equiv.Corr.lower p) F ⟨x.top, x.callers, x.st, x.log⟩
        ⟨⟨x.top.bmap, x.top.va, tgt, vbt.blk_code, vbt.blk_term⟩, x.callers,
          withLocals st (addAll (locals st) vs'), x.log⟩
      rw [← hpst]; exact h
    have hS6 : VStep6 (Equiv.Corr.lower p) F x x' := by
      refine ⟨.inl ⟨hstep, ?_, ?_⟩, ?_⟩
      · intro i c hc; rw [hpcode] at hc; cases hc
      · intro i c hc _; rw [hpcode] at hc; cases hc
      · rw [hpst]; rfl
    have hRq : Rq x = [] := by
      have hm : Equiv.Whole.GlueF4.headMalloc x = none := by
        unfold Equiv.Whole.GlueF4.headMalloc; rw [hpcode]
      rw [hRqS x hm]
      unfold Rq6; rw [hpcode]; simp [hm]
    have hO' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x' (FVM.HasTicks.tick s .int) := by
      have := Equiv.Whole.F6.oracleFrom6_step hO hS6
      rwa [hRq, List.length_nil, Nat.add_zero] at this
    refine .inl (.inr (.inr (.inl ⟨tgt, vbt, st, (jj.target, ρ''), s, μ, hfind,
      fun r hr k => (hV r hr k).trans (hV' r k _ rfl), fun X => (hLX X).trans hL',
      Equiv.Bridge.MemMap.Le.refl μ, x', Equiv.Whole.RelF1.nCalls vbt.blk_code,
      VSteps6.step hS6 (.refl _), rfl, Equiv.Whole.RunHypF3.LogExt.refl _, ?_⟩)))
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, ⟨hf, hd, hw, hR, hbmap, hTy, hT⟩, hG, hGLog,
      hLib, Or.inl ?_⟩, Equiv.Whole.F6Mutations.Reach6.steps hRx (VSteps6.step hS6 (.refl _))⟩
    · show TauTo (r.run (ITree.bind (denote_block vbt cv.cur cv.va) k) st) _
      rw [denote_block_eq, bind_bind, ← hS.2.1]
      refine (Equiv.Sim.TermF5.VRun_phis5 r cv.cur _ _ st vs' hφc).trans ?_
      simp only [bind_bind]; exact .refl _
    · refine ⟨jj.target, ρ'', s, ⟨tb, vbt, _, vs', htb, hvbt, hid, rfl, hsc2, hφc, ?_,
        hFV, hFL, hMF, hGL4, hAd, hPd, ⟨?_, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩,
        fun _ => rfl, Nat.le_refl _, ?_, ?_, hActs, ?_, hCG, ?_, hO'⟩, hosT⟩
      · simp only [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_take, Equiv.Whole.GlueF1.jumpV] at hEj ⊢
        cases wild
        · exact hEj
        · -- the pairing clause after the φs (the phi-arm `WildPairs6` lemma)
          refine ⟨hEj, ?_⟩
          -- `wildPairs6_jump` on the masked source scope, then mask the target scope
          have hJW := Equiv.Whole.WildPairsF6.wildPairs6_jump (genv := genv) hE.2 hJS
            (phiVals5_fst _ _ _ _ _ hφ')
            (phiVals5_getElem _ _ _ _ _ hφ') hE.1.1 hnd' (by
              -- a non-local φ operand pairs with `WildPairV` (`wildPairV_constEval`)
              intro i y fm dt args md e v u hpi he hne hvi hu
              -- the jump slot of a non-local φ operand: the constant's evaluation, `ValRel`-related
              -- (`TermF5EdgeSlot.term_jump_slots5`, from the jump's run `hL'` and the masked `TermRel`)
              have hslot : ∃ (c : LLVM2Lean.IR.Const) (s₀ s₁ : St), Equiv.Corr.ConstRel m dt e c ∧
                  Equiv.Bridge.ValRel μ.ι dt v u ∧
                  (LLVM2Lean.IR.Const.eval c : LLVM2Lean.IR.M Val).run o s₀ = .ret [] (.ok u, s₁) := by
                -- `TermF5EdgeSlot.term_jump_slots5`, read off the jump's run `hL'`
                obtain ⟨tgt2, vb2, tb2, hf2, hl2, htb2, hsl⟩ :=
                  Equiv.Sim.TermF5EdgeSlot.term_jump_slots5 (cfg := {}) (call := Module.call {} m)
                    (f := cl.f) (genv := genv) hE.toEnvRel hterm' hokt hφall hφP hGl hfacts.term o s hGL4 hL'
                rw [hlab] at hl2; cases hl2
                rw [hft] at hf2; cases hf2
                rw [htb] at htb2; cases htb2
                obtain ⟨c, u', hK, hu', hev, hval⟩ := hsl i y fm dt args md e hpi he hne
                rw [hu] at hu'; cases hu'
                obtain ⟨e1, v1, he1, hv1, hav⟩ := phiVals5_getElem _ _ _ _ _ hφ' i y fm dt args md hpi
                rw [he] at he1; cases he1
                rw [hvi] at hv1; cases hv1
                exact ⟨c, s, s, hK, hval hpp v (by simpa [Equiv.Sim.TermF5.atomValT5] using hav), hev⟩
              obtain ⟨c, s₀, s₁, hK, hv, hev⟩ := hslot
              have hpm : ((y, Phi fm dt args), md) ∈ vbt.blk_phis := List.mem_of_getElem? hpi
              have hea : (vbt.blk_id, e) ∈ args ∨ ∃ b, (b, e) ∈ args := by
                obtain ⟨⟨b, e'⟩, hm, he'⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem he)
                exact .inr ⟨b, by simpa [← he'] using hm⟩
              obtain ⟨b, hb⟩ : ∃ b, (b, e) ∈ args := hea.elim (fun h => ⟨_, h⟩) id
              obtain ⟨e1, v1, he1, hv1, hav⟩ := phiVals5_getElem _ _ _ _ _ hφ' i y fm dt args md hpi
              rw [he] at he1; cases he1
              rw [hvi] at hv1; cases hv1
              have hav' : Equiv.Sim.OpdF5.atomVal5 (locals st) genv (some dt) e = some v := by
                simpa [Equiv.Sim.TermF5.atomValT5] using hav
              exact Equiv.Whole.WildPairsF6.wildPairV_constEval (l := locals st) hC hGL4 hK
                (hφP vbt hvbt_mem y fm dt args md hpm (b, e) hb) hv hev
                (ptrOrigin_atomVal5 (locals st) genv (some dt) e v (hat y fm dt args md hpm (b, e) hb) hav'))
          intro lvl y dv u hy hl hu
          rw [← Equiv.Whole.RelF4.maskSc_append] at hy
          refine hJW lvl y dv u ?_ hl hu
          by_cases hlt : lvl < (List.take tb.inherit (Equiv.Whole.RelF4.maskSc
              (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))).length
          · rw [List.getElem?_append_left hlt] at hy ⊢; exact hy
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hy ⊢
            exact (Equiv.Whole.RelF4.maskSc_getElem? hy).1
      · refine liveF6_jump5 (x := x) hInv.1 hφg hat ?_ hxa
          (by cases wild
              · exact hN4 hInv.1.1.2.1
              · trivial) rfl (by rw [hpst]; rfl)
          (by rw [hpst]; rfl)
        intro g gv hg hlk p hp
        obtain ⟨pv, hlk', hP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact hP
      · intro y hy
        cases hy
        exact ⟨hid.symm, rfl, rfl, rfl⟩
      · have hn0 := Equiv.Whole.Scope.scope_nodup hR hW hsc
        have hlen0 : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = ρ.size := by
          simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
        exact rootsF4_jump5 hR hvbt_mem hlen0 hn0 hnd hφc (by rw [← hcur]; exact hJS) hRoots
      · intro y hy
        cases hy
        have hglx : globals x.st = genv := by rw [hpst]; exact hFV.2.1
        refine localsInLogG_jump5 (x := x) (x' := x') hLGx hMLG hφx hat ?_ hxa rfl
          (by show globals (withLocals st _) = _; rw [hpst]; rfl)
          (by show (withLocals st _).1 = _; rw [hpst]; rfl)
          (by show locals (withLocals st _) = _; rw [hpst]; rfl)
        intro g gv hg hlk p hp aid ha
        obtain ⟨pv, hlk', -⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL4 hg
        rw [← hglx, hlk] at hlk'; cases hlk'
        simp only [Equiv.Whole.RelF3.dvPtrs, List.mem_singleton] at hp; subst hp
        exact Equiv.Whole.RelF4.logG_global hg hlk ha
      · -- `UnnamedOk6` at the target's entry: a jump changes only the locals
        rintro _ ⟨⟩
        exact RelF6Unnamed.UnnamedOk6.of_genv hUO (by show (withLocals st _).2.2 = _; rw [hpst]; rfl)

/-- **The terminator step, F6, at the default request map** (`termStep6Rq` at `Rq6`). -/
theorem termStep6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hRP : RetProd6 p ws m F genv o wild) :
    TermStep6 p ws m F genv o wild :=
  termStep6Rq p ws m F genv o Equiv.Whole.F6.rqStd_rq6 hC hp hRP

end Steps

end Equiv.Whole.TermStepF6

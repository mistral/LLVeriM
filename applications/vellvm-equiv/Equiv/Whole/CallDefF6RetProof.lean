import Equiv.Whole.CallDefF6Ret
import Equiv.Whole.CallDefF6RetLog
import Equiv.Whole.CallDefF6RetPlain

/-!
# The proof of `CallDef6Resume` (CallDef6 part (c))

`callDef6Resume : CallDefF6Ret.CallDef6Resume` assembles five helpers, each stated with only the
premises it reads:

* (A1) `liveF6_resume6`: `LiveF6` at the resumed position;
* (A2) `invF6_resume6_mem`: `InvF6`'s memory conjuncts `StackKept`, `FixedKept`, `CalleeKeep6` and
  `BlockSane4`;
* (B) `rootsF4_resume6`: `RootsF4` one slot further, the result not a `malloc` root;
* (C) `localsInLogG_resume6`: `LocalsInLogG` at the resumed position;
* (D) `plainVS_resume6`: `PlainVS` of LLVM2Lean's returned value after the pop.

F5 twins: `WalkCallF5.call_step5_def_gen`'s resume branch, `RelF4.liveF4_resume`,
`RelF4.rootsF4_resume`, `CallDefF5Aux.plainV_of_ret5`.
-/

namespace Equiv.Whole.CallDefF6Ret

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel VState)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt FTab RunsTo)
open Equiv.Whole.GlueF3 (PadG)
open Equiv.Whole.RelF4 (RootsF4 LocalsInLogG)
open Equiv.Whole.RelF6
open Equiv.Whole.GlueF6Step (LiveValF6 RetLive6 RetValOk6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. The helpers -/

/-- **`MemPtrsLive6` at the resumed position** (A1's seventh conjunct): the resumed Vellvm memory is
`st2`'s with the callee's frame freed (`callWrite` and `retSt` change only locals and the frame
stack), so every byte it holds is a byte of `st2`'s memory (`Bridge.read_free_frame_memory`). The
log is `y`'s on both sides. -/
theorem memPtrs_resume6 {μ' : MemMap} {x y : VPos} {m2 : Mem} {rest' : code dtyp} {id : instr_id}
    {v : dvalue} {st2 : FusedS} {fm : Vellvm.Semantics.Implementations.Memory.Frame} {wild : Bool}
    (h : MemPtrsF6Defs.MemPtrsLive6 μ' ⟨x.top, x.callers, st2, y.log⟩ m2 wild) :
    MemPtrsF6Defs.MemPtrsLive6 μ' ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm), y.log⟩ m2 wild := by
  intro a mb o hr hn
  have hm : Equiv.Whole.F6.vmem (Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm)).1 =
      free_frame_memory fm (Equiv.Whole.F6.vmem st2.1) := by cases id <;> rfl
  simp only at hr
  rw [hm, Equiv.Bridge.read_free_frame_memory] at hr
  split at hr
  · cases hr
  · exact h a mb o hr hn

/-- **(A1) `LiveF6` at the resumed position.** The caller's `LiveF6` at `x` on `s.mem`, the callee's
memory facts from `s.mem` to `s2.mem`, the returned value's `LiveValF6` at `y` (from `RetLive6`) and
LLVM2Lean's `RetValOk6`, and the facts `StepF6G` gives at `y` on `s2.mem`. -/
theorem liveF6_resume6 (q : mcfg dtyp) {μ μ' : MemMap} {ex : Option local_id} {x y : VPos}
    {ρ : Env} {m1 m2 : Mem} {rest' : code dtyp} {id : instr_id} {v : dvalue} {w : Val}
    {st2 : FusedS} {fm : Vellvm.Semantics.Implementations.Memory.Frame} {wild : Bool}
    (hold : LiveF6 μ ex x ρ m1 wild) (hle : μ.Le μ')
    (hval : LiveValF6 q μ' y m2 v wild) (hw : RetValOk6 w wild)
    (hlog : Equiv.Whole.RunHypF3.LogExt x.log y.log)
    (hFK : Equiv.Whole.GlueF3.FixedKept m1 m2) (hGK : GlueF4.GlobsKept m1 m2)
    (hSV : StackVisKept6 m1 m2)
    (hLM : RelF3.LogMatch μ' y m2) (hSL : RelF3.StackLogged μ' y m2) (hAI : RelF3.AlignInv μ' y m2)
    (hPG : PadG μ' m2) (hHL : RelF4.HeapLogged μ' y m2)
    (hMP : MemPtrsF6Defs.MemPtrsLive6 μ' ⟨x.top, x.callers, st2, y.log⟩ m2 wild) :
    LiveF6 μ' ex ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm), y.log⟩ (ρ.push w) m2 wild := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -, -⟩ := hold
  obtain ⟨v0, v1, v3, -⟩ := hval
  have hlocs : ∀ i u, Maps.lookup i (locals (Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm))) =
      some u → Maps.lookup i (locals x.st) = some u ∨ u = v := by
    intro i u hu
    simp only [Equiv.Whole.RelF1.locals_callWrite, locals_retSt] at hu
    cases id with
    | IId x' =>
      simp only [Equiv.Sim.RMLaw.lookup_add] at hu
      split at hu
      · exact .inr (Option.some.inj hu).symm
      · exact .inl hu
    | IVoid _ => exact .inl hu
  have hGC : ∀ aid, RelF4.GlobalConstAid μ m1 aid → RelF4.GlobalConstAid μ' m2 aid := by
    rintro aid ⟨b, r, k, hb, hk, hg⟩
    obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hFK hk
    exact ⟨b, r, k', hle.ι _ _ hb, hk', hkk ▸ hg⟩
  have hN : NoprovOk6 wild (ρ.push w) := by
    cases wild with
    | true => trivial
    | false =>
      intro w' hw'
      rcases Array.mem_push.1 (Array.mem_toList_iff.1 hw') with h | rfl
      · exact h4 w' (Array.mem_toList_iff.2 h)
      · exact hw
  refine ⟨⟨fun i u hu p hp => ?_, hN, fun i u hu aid ha => ?_, hLM⟩, hSL, hHL, ?_,
    hPG, hAI, memPtrs_resume6 hMP⟩
  · rcases hlocs i u hu with h | rfl
    · exact h0 i u h p hp
    · exact v0 p hp
  · rcases hlocs i u hu with h | rfl
    · rcases h1 i u h aid ha with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, hlg⟩ |
          ⟨le, b, k, hle', hb, hk, hh, -, hs, hpad⟩
      · exact .inl (hGC aid hG)
      · obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hFK hk
        obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.1 hlg
        exact .inr (.inl ⟨b, r, k', fam, hle.ι _ _ hb, hk', hkk.trans hkind,
          fun o => by rw [hle.pad]; exact hpad o, by show (y.log aid).isSome = true; rw [hlog _ _ hle']; rfl⟩)
      · obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hFK hk
        obtain ⟨k'', hk'', hh''⟩ := hSV b k hk hs hh
        rw [hk'] at hk''; cases hk''
        have hs' : k'.kind = .stack := hkk.trans hs
        refine .inr (.inr ⟨le, b, k', hlog _ _ hle', hle.ι _ _ hb, hk', hh'', ?_, hs',
          fun o => by rw [hle.pad]; exact hpad o⟩)
        simp [LLVM2Lean.IR.BlockMeta.readOnly, hs']
    · exact v1 aid ha
  · intro i u hu hex aid ha hG2
    rcases hlocs i u hu with h | rfl
    · obtain ⟨b2, r2, k2, hb2, hk2, hg2⟩ := hG2
      rcases h1 i u h aid ha with hG | ⟨b, r, k, fam, hb, hk, hkind, -⟩ |
          ⟨le, b, k, -, hb, hk, -, -, hs, -⟩
      · obtain ⟨b, r, k, hb, hk, hl, hh, hpad⟩ := hAO i u h hex aid ha hG
        obtain ⟨b0, r0, k0, hb0, hk0, hg0⟩ := hG
        rw [hb] at hb0; cases hb0; rw [hk] at hk0; cases hk0
        obtain ⟨k', hk', -, hl', hh'⟩ := hGK b k hk hg0 hl hh
        exact ⟨b, r, k', hle.ι _ _ hb, hk', hl', hh', fun o => by rw [hle.pad]; exact hpad o⟩
      · exfalso
        obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hFK hk
        rw [hle.ι _ _ hb] at hb2; cases hb2; rw [hk'] at hk2; cases hk2
        rcases hg2 with e | e <;> rw [hkk, hkind] at e <;> cases e
      · exfalso
        obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hFK hk
        rw [hle.ι _ _ hb] at hb2; cases hb2; rw [hk'] at hk2; cases hk2
        rcases hg2 with e | e <;> rw [hkk, hs] at e <;> cases e
    · exact v3 aid ha hG2

/-- **(A2) `InvF6`'s memory conjuncts at the resume**: the caller's, composed with the callee's
`StackKept`/`FixedKept`/`CalleeKeep6` from `s` to `s2`; `BlockSane4` is `HeapRetLog4`'s. -/
theorem invF6_resume6_mem {μ' : MemMap} {cl : SegL} {s s2 : St}
    (hSK0 : Equiv.Whole.GlueF3.StackKept cl.s0.mem s.mem)
    (hFK0 : Equiv.Whole.GlueF3.FixedKept cl.s0.mem s.mem)
    (hCK0 : CalleeKeep6 cl.s0 (cl.s0.setMem s.mem))
    (hfr : ∃ fr, s.mem.frames = fr :: cl.s0.mem.frames)
    (hSK : Equiv.Whole.GlueF3.StackKept s.mem s2.mem) (hFK : Equiv.Whole.GlueF3.FixedKept s.mem s2.mem)
    (hCK : CalleeKeep6 s s2) (hBS : Equiv.Sim.BlockSane4.BlockSane4 μ' s2.mem) :
    Equiv.Whole.GlueF3.StackKept cl.s0.mem s2.mem ∧ Equiv.Whole.GlueF3.FixedKept cl.s0.mem s2.mem ∧
      CalleeKeep6 cl.s0 (cl.s0.setMem s2.mem) ∧ Equiv.Sim.BlockSane4.BlockSane4 μ' s2.mem := by
  -- the caller's frame blocks are still owned at `s`: its frames are `fr :: cl.s0.mem.frames`
  have hown : ∀ fr ∈ cl.s0.mem.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ s.mem.frames, b ∈ fr'.blks := by
    obtain ⟨fr0, hf⟩ := hfr
    intro fr hfr1 b hb
    exact ⟨fr, by rw [hf]; exact List.mem_cons_of_mem _ hfr1, hb⟩
  have hFK2 : Equiv.Whole.GlueF3.FixedKept cl.s0.mem s2.mem := by
    intro b k hk
    obtain ⟨k1, hk1, hf1⟩ := hFK0 b k hk
    obtain ⟨k2, hk2, hf2⟩ := hFK b k1 hk1
    exact ⟨k2, hk2, hf2.trans hf1⟩
  refine ⟨hSK0.trans hSK hown, hFK2, ⟨hCK0.1, ?_, ?_⟩, hBS⟩
  · exact Equiv.Whole.GlueF4.GlobsKept.trans hCK0.2.1 hCK.2.1
  · exact StackVisKept6.trans hCK0.2.2 hFK0 hCK.2.2

/-- **(B) `RootsF4` one slot further at the resume** (`RelF4.rootsF4_resume` with the malloc-root
premise in place of "`v` is no pointer"): the call's result is not a `malloc` root of `d`, so every
root keeps its value and slot. -/
theorem rootsF4_resume6 {μ μ' : MemMap} {d : VDef} {sc : Equiv.Corr.Scope} {st : FusedS} {ρ : Env}
    {s s' : St} {id : instr_id} {v : dvalue} {w : Val}
    (h : RootsF4 μ d sc (locals st) ρ s) (hlen : sc.length = ρ.size)
    (hmr : ∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d)
    (hle : μ.Le μ') (hk : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem) (ha : s'.acts = s.acts) :
    RootsF4 μ' d (sc ++ [Equiv.Corr.slotOf id]) (locals (Equiv.Sim.Call.callWrite id v st))
      (ρ.push w) s' := by
  intro y hy v' q' hv' hq'
  -- `y` is a `malloc` root, so it is not the written local
  have hnew : ∀ x, id = .IId x → y ≠ x := by
    intro x hx hyx
    subst hyx
    exact hmr _ hx hy
  have hlv : RelF4.lvF4 (locals st) y = some v' := by
    rw [Equiv.Whole.RelF1.locals_callWrite] at hv'
    cases id with
    | IId x =>
      simp only [RelF4.lvF4, Equiv.Sim.RMLaw.lookup_add] at hv'
      rw [if_neg (fun e => hnew x rfl e.symm)] at hv'
      exact hv'
    | IVoid _ => exact hv'
  have hne : Equiv.Corr.slotOf id ≠ some y := by
    cases id with
    | IId x => simp only [Equiv.Corr.slotOf, ne_eq, Option.some.injEq]; exact fun e => hnew x rfl e.symm
    | IVoid _ => simp [Equiv.Corr.slotOf]
  -- its slot is an old one, below `ρ.size`, so `ρ.push w` reads `ρ`'s entry there
  have hll : RelF4.llF4 sc ρ y = some q' := by
    simp only [RelF4.llF4, RelF4.idxOf?_append_ne hne] at hq' ⊢
    cases hi : sc.idxOf? (some y) with
    | none => rw [hi] at hq'; cases hq'
    | some n =>
      rw [hi] at hq'
      dsimp only at hq' ⊢
      have hn : n < ρ.size := by
        have := (List.idxOf?_eq_some_iff.1 hi).1; omega
      rw [Array.getElem?_push, if_neg (show n ≠ ρ.size by omega)] at hq'
      exact hq'
  obtain ⟨aid, h1, h2, h3, h4, ⟨⟨k, hk0, hkind⟩, hy⟩⟩ := h y hy v' q' hlv hll
  obtain ⟨k', hk', hkk⟩ := RelF4.kind_of_fixedKept hk hk0
  exact ⟨aid, h1, hle.ι _ _ h2, h3, h4, ⟨⟨k', hk', hkk.trans hkind⟩, by rw [ha]; exact hy⟩⟩

/-- **(C) `LocalsInLogG` at the resumed position**: the caller's locals are in `logG q x`, which
grows to `logG q x2` (the log extends, the globals are `x`'s); the result's allocation ids are in
`logG q y` (`LiveValF6`'s fourth clause), which is `logG q x2` (same log, and the `ret` keeps the
globals). -/
theorem localsInLogG_resume6 (q : mcfg dtyp) (F : FTab) {ex : Option local_id} {x y : VPos}
    {rest' : code dtyp} {id : instr_id} {v : dvalue} {st2 : FusedS}
    {fm : Vellvm.Semantics.Implementations.Memory.Frame}
    (hLG : LocalsInLogG q x ex) (hlog : Equiv.Whole.RunHypF3.LogExt x.log y.log)
    (hterm : RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2)
    (hgl : globals st2 = globals x.st)
    (hv : ∀ aid ∈ RelF3.dvAids v, (GlueF4.logG q y aid).isSome = true) :
    LocalsInLogG q ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (retSt x.st st2 fm), y.log⟩ ex :=
  CallDefF6RetLog.localsInLogG_resume_of hLG hlog hterm hgl hv

/-- **(D) `PlainVS` of the returned value after the pop**: every pointer leaf of `w` is related to
Vellvm's `v` (`ValRel`); an allocation id of `v` is a block of `m2` (`LiveValF6`'s (L1)), a null
pointer is block `0`, a `noprov` leaf is excluded by `RetValOk6`, and poison passes. -/
theorem plainVS_resume6 (q : mcfg dtyp) {o : Orc} {μ' : MemMap} {y : VPos} {s2 : St} {dt' : dtyp}
    {v : dvalue} {w : Val} {wild : Bool}
    (hv : ValRel μ'.ι dt' v w) (hval : LiveValF6 q μ' y s2.mem v wild) (_hw : RetValOk6 w wild)
    (hb : 0 < s2.mem.blocks.size) :
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s2 w) :=
  CallDefF6RetPlain.plainVS_of_liveValF6 hv hval hb

/-! ## 2. The assembly -/

/-- **CallDef6 part (c), proved** from the helpers of section 1. -/
theorem callDef6Resume : CallDef6Resume := by
  intro q F o μ μ' d x y x2 cl ρ s s2 sc0 pre rest' id dt' v w st2 fm hInv hfr hRt hlen hmr hLG
    hb0 hle hv hterm hgl hfb hSK hFK hCK hlog hLM hSL hAI hHR hPG hRL hwk hSV hRM hx2
  subst hx2
  have hval : LiveValF6 q μ' y s2.mem v := hRL v st2 hterm
  obtain ⟨hL, hSK0, hFK0, hCK0, -⟩ := hInv
  refine ⟨⟨liveF6_resume6 q hL hle hval hwk hlog hFK hCK.1.2.1 hSV hLM hSL hAI hPG hHR.1
      ((hRM v st2 hterm).congr rfl rfl),
      invF6_resume6_mem hSK0 hFK0 hCK0 hfr hSK hFK hCK.1 hHR.2.2.2⟩,
    rootsF4_resume6 hRt hlen hmr hle hFK hfb.2.1,
    localsInLogG_resume6 q F hLG hlog hterm hgl hval.2.2.2,
    plainVS_resume6 q hv hval hwk
      (Nat.lt_of_lt_of_le hb0 (RelF4.blocks_le_of_fixedKept hFK))⟩

end Equiv.Whole.CallDefF6Ret

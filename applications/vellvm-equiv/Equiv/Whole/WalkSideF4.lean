import Equiv.Whole.RelF4
import Equiv.Whole.WalkSideF3
import Equiv.Whole.LiveBridgeF3
import Equiv.Sim.LocalsLive4

/-!
# the bridge lemmas of `walk_step4`

`RelF4.walk_step4_instr` runs `CodeSim4`'s site lemmas (`codeSim4_of_codeSim3`,
`InstrF4Mem.load_sim4`/`store_sim4`/`gep_sim4`, and the library sites) at the head instruction
`((id, ins), md)` of a block's remaining code. This file proves the premises that come from
`R_F4`'s block invariant and from `f4frD?` at any `fr` (`InF4D` is `fr := false`), mirroring `WalkSideF3` and `LiveBridgeF3`:

* `instrLive4_of_liveF4`: `R_F4`'s `LiveF4` gives the code step's `LocalsLive4`. A non-`argv`
  local's leaf is a logged live stack pointer (`LiveStackPtr`), a heap pointer (`HeapAid`, so
  `HeapPtr`), a global/const pointer (`GlobalConstAid`, made alive, visible and unpadded by
  `ArgvOnly4`, so `GlobalPtr`), or has empty provenance;
* `instrOk_walk4`: the head instruction passes F4's instruction clause `instrOkD4`, with the
  function's `hasAllocaD` (from `f4frD?`'s `defOkD4` and `blockOkD4`);
* `argvFree_walk4`: it does not mention `argv` (`argvUnusedD_of_f4frD`);
* `opdPtrOk_walk4`: its operands pass `opdPtrOkD` (`ptrConstOkD_of_f4frD`).

`mem_walk4` is `WalkSideF3.mem_walk3` (it reads only `HeadF1`).
-/

namespace Equiv.Whole.WalkSideF4

open Equiv.Corr (CorrWith FnWit VDef VBlock VMd InF4D instrOkD4)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.Scope (vblockOf)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.CFG Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF4 (LiveF4 GlobalConstAid HeapAid)
open Equiv.Whole.LiveBridgeF3 (mem_dvPtrs_of_ptrIn mem_dvAids_of_mem_dvPtrs)
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open LLVM2Lean.IR (Module Label)
open Equiv.Whole.Glue Equiv.Whole.GlueF1
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## `LiveF4` gives `LocalsLive4` -/

/-- **From `R_F4`'s invariant to the code step's** (`LiveBridgeF3.instrLive_of_relLive` for F4).
Outside `ex`, a local's pointer leaf is `(a, some [aid])` or `(a, some [])` (L0). For `some [aid]`,
(L1) gives a global/const block (`GlobalPtr`, by `ArgvOnly4`), a heap block (`HeapPtr`) or a
logged live stack block (`LiveStackPtr`). `NoNoprov` is (L4). -/
theorem instrLive4_of_liveF4 {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : LLVM2Lean.IR.Env}
    {mem : LLVM2Lean.IR.Mem} (h : LiveF4 μ ex x ρ mem) :
    LocalsLive4 μ mem ex (locals x.st) ρ := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -⟩ := h
  refine ⟨fun i v hv hex p hp => ?_, h4⟩
  have hpm := mem_dvPtrs_of_ptrIn hp
  rcases h0 i v hv p hpm with ⟨aid, ha⟩ | ha
  · obtain ⟨addr, pr⟩ := p
    simp only at ha
    subst ha
    have haid := mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
    rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, -⟩ |
        ⟨le, b, k, -, hb, hk, hl, hh, -, hs, hfr, hpad⟩
    · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
      obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      exact .inr (.inr (.inl ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩))
    · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad⟩)
    · exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hl, hh, hfr, hpad⟩
  · exact .inr (.inr (.inr ha))

/-! ## F4fr's instructions off a `freeze` are F4's -/

/-- **A non-`freeze` operation of F4fr is one of F4's** (`opOkD`, through `InstrFr.opOkD_fr`). -/
theorem opOkD_false_of_nofrz {fr : Bool} {e : exp dtyp} (h : Equiv.Corr.opOkD fr e = true)
    (hnf : ∀ x, e ≠ OP_Freeze x) : Equiv.Corr.opOkD false e = true := by
  cases fr
  · exact h
  · rcases Equiv.Sim.InstrFr.opOkD_fr h with h' | ⟨dt, a, rfl⟩
    · exact h'
    · exact absurd rfl (hnf _)
/-- **A non-`freeze` operation of F4fr is one of F4's** (`opOkD4`; `RelF3frLock.opOkD3_fr` for F4). -/
theorem opOkD4_false_of_nofrz {fr : Bool} {gl : List global_id} {e : exp dtyp}
    (h : Equiv.Corr.opOkD4 fr gl e = true) (hnf : ∀ x, e ≠ OP_Freeze x) : Equiv.Corr.opOkD4 false gl e = true := by
  cases fr
  · exact h
  · cases e with
    | OP_Freeze x => exact absurd rfl (hnf x)
    | OP_Conversion conv t a t' =>
      cases conv with
      | CONV_Pure c => cases c <;> simpa [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] using h
      | _ => simpa [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] using h
    | _ => simpa [Equiv.Corr.opOkD4, Equiv.Corr.opOkD] using h
/-- **A non-`freeze` instruction of F4fr is one of F4's** (`instrOkD4`; `RelF3frLock.instrOkD3_fr`
for F4): at `fr := true` only the `freeze` arm of `opOkD4` widens, so an instruction whose head is not
`INSTR_Op (OP_Freeze _)` passes `instrOkD4 false`. -/
theorem instrOkD4_false_of_nofrz {fr : Bool} {names libs : List function_id} {gl : List global_id}
    {ha : Bool} {id : instr_id} {ins : instr dtyp}
    (h : instrOkD4 fr names libs gl ha (id, ins) = true)
    (hnf : ∀ x, ins ≠ INSTR_Op (OP_Freeze x)) : instrOkD4 false names libs gl ha (id, ins) = true := by
  cases id <;> cases ins
  all_goals first
    | exact h
    | (simp only [Equiv.Corr.instrOkD4] at h ⊢
       exact opOkD4_false_of_nofrz h (fun x hx => hnf x (by rw [hx])))

/-- **An instruction of F4 is not a `freeze`** (`FragmentF4.opOkD4_freeze_false`): the `fr := false`
side of `instrOkD4_false_of_nofrz`, so the F4 wrappers of the F4fr walk lemmas discharge their
non-`freeze` premise. -/
theorem nofrz_of_instrOkD4_false {names libs : List function_id} {gl : List global_id} {ha : Bool}
    {id : instr_id} {ins : instr dtyp} (h : instrOkD4 false names libs gl ha (id, ins) = true) :
    ∀ x, ins ≠ INSTR_Op (OP_Freeze x) := by
  rintro x rfl
  cases id with
  | IId _ => simp [instrOkD4, Equiv.Corr.opOkD4_freeze_false] at h
  | IVoid _ => simp [instrOkD4] at h

/-! ## The head instruction's static facts, from `InF4D` -/

/-- **`instrOkD4` at the head instruction**: it passes F4's instruction clause, at `f4frD?`'s
name lists and the function's `hasAllocaD`. -/
theorem instrOk_walk4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    instrOkD4 fr (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q) (Equiv.Corr.declNamesD q)
      (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) (id, ins) = true := by
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have h := hD
  simp only [Equiv.Corr.f4frD?, Bool.and_eq_true, List.all_eq_true] at h
  have hok := h.1.2 d hdm
  simp only [Equiv.Corr.defOkD4, Bool.and_eq_true, List.all_eq_true] at hok
  have hbk := hok.1.1.2 vb hbm
  simp only [Equiv.Corr.blockOkD4, Bool.and_eq_true, List.all_eq_true] at hbk
  exact (hbk.1.2 _ him).1

/-- **`instrOk_walk4` with some `ha`** (the form `WalkSideF3.instrOk_walk3` gives). -/
theorem instrOk_walk4' {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∃ ha, instrOkD4 fr (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) ha (id, ins) = true :=
  ⟨_, instrOk_walk4 hD hH hvb hcodeV⟩

/-- **The head instruction does not mention `argv`** (`argvUnusedD`, `CodeSim4`'s `hxa`). -/
theorem argvFree_walk4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.instrMentionsD y ins = false := by
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  intro y hy
  exact Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f4frD hD hdm) hy hbm him

/-- **Every operand of the head instruction passes `opdPtrOkD`** (`ptrConstOkD`). -/
theorem opdPtrOk_walk4 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true := by
  obtain ⟨hdm, hbm, him⟩ := WalkSideF3.mem_walk3 hH hvb hcodeV
  have hp := Equiv.Corr.ptrConstOkD_of_f4frD hD hdm
  simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
  exact fun y hy => (hp vb hbm).1.2 _ him y hy

end Equiv.Whole.WalkSideF4

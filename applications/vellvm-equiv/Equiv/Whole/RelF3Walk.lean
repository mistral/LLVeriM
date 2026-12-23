import Equiv.Whole.RelF3
import Equiv.Sim.InstrF3

/-!
# Two steps of `walk_step3`, split out

`walk_step3` (`RelF3Lock.lean`) runs one non-call instruction of the block prefix on both sides.
Two of its parts do not depend on the rest and are stated here:
* `prefix_pos3`: the run machine's position after the instruction: one `VStep.instr`, and the
  segment and `PosAt` facts carried to the new position;
* `logMatch_step3` (the log lemma): `LogMatch`/`LocalsLive` at the new position, from
  `InstrF3`'s `AllocaNew` and `LocalsLive` and the log entry `logAfter` records for an `alloca`.
-/

namespace Equiv.Whole.RelF3

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Ops (MemInv)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos SegAt VStep VSteps RunsTo logAfter isCall)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The position after the non-call instruction at the head of `x`'s code. -/
def nextPos (x : VPos) (c : code dtyp) (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE) :
    VPos :=
  ⟨{ x.top with code := c }, x.callers, st', log'⟩

/-- **The position after one prefix instruction** (`walk_step3`'s position part): if `x`'s code is
`i :: c` with `i` not a call, and `i` runs from `x.st` to `st'` with the log `log'` (`logAfter`),
then the run machine steps to `nextPos x c st' log'`; a segment at `x` is at the new position,
and so is `PosAt`'s block, code `c`, terminator and state. -/
theorem prefix_pos3 (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (hc : x.top.code = i :: c) (hi : isCall i = false)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log') :
    Equiv.Whole.RunHypF3.VStepsN q F x (nextPos x c st' log') ∧
    (∀ cv, SegAt F cv x → SegAt F cv (nextPos x c st' log')) ∧
    PosAt (some (nextPos x c st' log')) x.top.cur c x.top.term st' := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨fr, cs, s, log⟩ := x
    exact (VStep.pin (VStep.instr fr i c cs s st' log log' hc hi hrun hlog) hc hi).one
  · rintro cv ⟨hb, hva, hseg⟩
    refine ⟨hb, hva, ?_⟩
    intro T O r hr k
    have h1 := hseg r hr k
    rw [hc, denote_code_cons] at h1
    simp only [bind_bind] at h1
    have h2 := hrun r hr (fun _ => ITree.bind (ITree.bind (denote_code c x.top.va)
      (fun _ => denote_terminator x.top.term)) k)
    exact TauTo.trans h1 (by simpa [nextPos, bind_bind] using h2)
  · intro y hy
    cases hy
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- `MetaKept` (`MetaKept s.mem s'.mem`), which `InstrF3.CodeSim3`'s ok alternative concludes. An
LLVM2Lean step keeps every existing block's metadata and keeps each block of a frame in some
frame. -/
def MetaKept (mem mem' : Mem) : Prop :=
  (∀ b k, mem.meta? b = some k → mem'.meta? b = some k) ∧
  ∀ fr ∈ mem.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ mem'.frames, b ∈ fr'.blks

/-- **`MetaKept` from `InstrF3.CodeKeep`**: `CodeKeep` gives the
block records and the top frame's membership; `LFrameStep`'s shape (the frames below the top one are
unchanged) gives the rest. -/
theorem MetaKept.of_codeKeep {mem mem' : Mem} {pre : code dtyp} {l l' : Vellvm.Semantics.Handlers.Local.local_env}
    (hK : Equiv.Sim.InstrF3.CodeKeep mem mem' pre l l')
    (hF : ∃ fr fr' frs, mem.frames = fr :: frs ∧ mem'.frames = fr' :: frs) : MetaKept mem mem' := by
  obtain ⟨-, hm, ht, -⟩ := hK
  obtain ⟨fr0, fr0', frs, e, e'⟩ := hF
  refine ⟨hm, fun fr hfr b hb => ?_⟩
  rw [e] at hfr
  rcases List.mem_cons.mp hfr with rfl | hfr
  · obtain ⟨fr', hfr', hb'⟩ := ht fr (by simp [e]) b hb
    exact ⟨fr', by rw [e'] at hfr' ⊢; simp at hfr'; subst hfr'; simp, hb'⟩
  · exact ⟨fr, by rw [e']; exact List.mem_cons_of_mem _ hfr, hb⟩

/-- `logMatch_step3`'s `hex` from `CodeKeep`: the local `ex` is not defined by the prefix. -/
theorem hex_of_codeKeep {mem mem' : Mem} {pre : code dtyp} {l l' : Vellvm.Semantics.Handlers.Local.local_env}
    {ex : Option local_id} (hK : Equiv.Sim.InstrF3.CodeKeep mem mem' pre l l')
    (hx : ∀ y, ex = some y → some y ∉ Equiv.Corr.codeSlots pre) :
    ∀ y, ex = some y → Maps.lookup y l' = Maps.lookup y l :=
  fun y hy => hK.1 y (hx y hy)

/-! ## Pointer leaves (`dvPtrs`/`dvAids` against `InstrF3.PtrIn`) -/

mutual
theorem ptrIn_of_mem_dvPtrs : ∀ {v : dvalue} {p : Equiv.Bridge.VPtr}, p ∈ dvPtrs v →
    Equiv.Sim.InstrF3.PtrIn p v
  | DVALUE_Base b, p, h => by
    cases b with
    | DVALUE_Pointer a =>
      simp only [dvPtrs, List.mem_singleton] at h; subst h; exact .base
    | _ => simp [dvPtrs] at h
  | DVALUE_Struct _ fs, p, h => by
    obtain ⟨v, hv, hp⟩ := ptrIn_of_mem_dvPtrsL (vs := fs) (by simpa [dvPtrs] using h)
    exact .struct hv hp
  | DVALUE_Array _ es, p, h => by
    obtain ⟨v, hv, hp⟩ := ptrIn_of_mem_dvPtrsL (vs := es) (by simpa [dvPtrs] using h)
    exact .array hv hp

theorem ptrIn_of_mem_dvPtrsL : ∀ {vs : List dvalue} {p : Equiv.Bridge.VPtr},
    p ∈ dvPtrs.dvPtrsL vs → ∃ v ∈ vs, Equiv.Sim.InstrF3.PtrIn p v
  | [], p, h => by simp [dvPtrs.dvPtrsL] at h
  | v :: vs, p, h => by
    simp only [dvPtrs.dvPtrsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨v, List.mem_cons_self .., ptrIn_of_mem_dvPtrs h⟩
    · obtain ⟨w, hw, hp⟩ := ptrIn_of_mem_dvPtrsL h
      exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩
end

mutual
theorem ptrIn_of_mem_dvAids : ∀ {v : dvalue} {aid : N}, aid ∈ dvAids v →
    ∃ a : Z, Equiv.Sim.InstrF3.PtrIn (a, some [aid]) v
  | DVALUE_Base b, aid, h => by
    cases b with
    | DVALUE_Pointer a =>
      obtain ⟨z, o⟩ := a
      rcases o with _ | _ | ⟨a', _ | ⟨_, _⟩⟩ <;>
        simp [dvAids, Equiv.Bridge.VPtr.aid?] at h
      subst h; exact ⟨z, .base⟩
    | _ => simp [dvAids] at h
  | DVALUE_Struct _ fs, aid, h => by
    obtain ⟨v, hv, a, hp⟩ := ptrIn_of_mem_dvAidsL (vs := fs) (by simpa [dvAids] using h)
    exact ⟨a, .struct hv hp⟩
  | DVALUE_Array _ es, aid, h => by
    obtain ⟨v, hv, a, hp⟩ := ptrIn_of_mem_dvAidsL (vs := es) (by simpa [dvAids] using h)
    exact ⟨a, .array hv hp⟩

theorem ptrIn_of_mem_dvAidsL : ∀ {vs : List dvalue} {aid : N},
    aid ∈ dvAids.dvAidsL vs → ∃ v ∈ vs, ∃ a : Z, Equiv.Sim.InstrF3.PtrIn (a, some [aid]) v
  | [], aid, h => by simp [dvAids.dvAidsL] at h
  | v :: vs, aid, h => by
    simp only [dvAids.dvAidsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨v, List.mem_cons_self .., ptrIn_of_mem_dvAids h⟩
    · obtain ⟨w, hw, hp⟩ := ptrIn_of_mem_dvAidsL h
      exact ⟨w, List.mem_cons_of_mem _ hw, hp⟩
end

/-- **A logged allocation is mapped**, so Vellvm's next allocation id is not logged when `μ` is
bounded by Vellvm's counter (`ProvBound`). -/
theorem LogMatch.fresh {μ : MemMap} {x : VPos} {mem : Mem} (hL : LogMatch μ x mem)
    {s : Equiv.Bridge.VState} (hp : Equiv.Ops.ProvBound μ s) :
    x.log (Vellvm.Semantics.Interfaces.Provenance.next_provenance s.state_provenance) = none := by
  cases h : x.log _ with
  | none => rfl
  | some le =>
    obtain ⟨b, k, hb, -⟩ := hL _ le h
    rw [hp.fresh] at hb; cases hb

/-- **A non-call instruction only extends the alloca log**: every logged
allocation is mapped in `μ` (`LogMatch`), and the `alloca`'s id, Vellvm's next one, is not
(`ProvBound`), so no entry is overwritten. -/
theorem logAfter_ext_of_new {μ : MemMap} {x : VPos} {mem : Mem} (F : RunHypF3.FTab)
    (i : RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (log' : N → Option RunHypF3.LogE)
    (hL : LogMatch μ x mem) (hp : Equiv.Ops.ProvBound μ s.1)
    (hr : RunHypF3.RunsTo F (denote_instr i va) s () s')
    (hl : RunHypF3.logAfter F i s s' x.log log') : RunHypF3.LogExt x.log log' :=
  RunHypF3.logAfter_ext F i va s s' x.log log' hr hl (hL.fresh hp)

/-- `GlobalAid` survives an extension of `μ` that keeps the metadata of `mem`'s blocks. -/
theorem GlobalAid.mono {μ μ' : MemMap} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k) (h : GlobalAid μ mem aid) :
    GlobalAid μ' mem' aid := by
  obtain ⟨b, r, k, hb, hk, hkind⟩ := h
  exact ⟨b, r, k, hle.ι _ _ hb, hm _ _ hk, hkind⟩

/-- **The log lemma** (`walk_step3`'s log part): after the non-call instruction
`i` ran from `x.st` to `st'` (locals `l'`) and LLVM2Lean from `mem` to `mem'` at `μ' ≥ μ`, the
log `log'` that `logAfter` records (a new entry for an `alloca`) still matches LLVM2Lean's blocks,
and the top frame's locals are still live (`RelF3.LocalsLive` at the new position), from
`InstrF3`'s `LocalsLive` and `AllocaNew` for `[i]`. `hmeta`: `MetaKept mem mem'`, i.e. blocks of
`mem` keep their metadata and frame membership, which a non-call F3 instruction does not change.

Premises for `walk_step3`:
* `hrun`: the instruction's run (`prefix_pos3`'s premise), for the fresh id of an `alloca`;
* `hMF`: `MemF3` before the step (its `ProvBound`: the `alloca`'s id is fresh, so no log entry is
  overwritten, `logAfter_ext_of_new`; its `MemRel.mapped`: a mapped block has a record);
* `hSL`: every mapped stack allocation is logged before the step (`StackLogged μ x
  mem`, unfolded), which the third conclusion gives back after it;
* `hcnt`: an F3 `alloca` has no element count (`Corr.count_none_of_allocaAnnD` under `instrOkD3`),
  so its log entry has Vellvm's store size;
* `hex`: the step keeps the local `ex` (`argv`, a parameter; `InstrF3.CodeKeep`'s first part).
The third conclusion is `StackLogged μ' (nextPos …) mem'`, unfolded. -/
theorem logMatch_step3 (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (mem mem' : Mem) (ρ ρ' : Env)
    (ex : Option local_id)
    (hle : μ.Le μ') (hi : isCall i = false)
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hSL : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.kind = .stack → (x.log aid).isSome = true)
    (hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (hLL : LocalsLive μ x ρ mem)
    (hLL3 : Equiv.Sim.InstrF3.LocalsLive μ' mem' ex (locals st') ρ')
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' [i] (locals st'))
    (hmeta : MetaKept mem mem') :
    LogMatch μ' (nextPos x c st' log') mem' ∧ LocalsLive μ' (nextPos x c st' log') ρ' mem' ∧
    (∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
      k.kind = .stack → (log' aid).isSome = true) := by
  have hp : Equiv.Ops.ProvBound μ x.st.1 := hMF.inv.prov
  obtain ⟨hL0, hL4, hL1, hLM⟩ := hLL
  have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
    logAfter_ext_of_new F i x.top.va x.st st' log' hLM hp hrun hlog
  -- the old entries, at `μ'` and `mem'`
  have hold : ∀ a le, x.log a = some le → ∃ b k, μ'.ι.blockOf a = some (b, le.base) ∧
      mem'.meta? b = some k ∧ le.size.toNat = μ'.size a ∧
      ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align := by
    intro a le h
    obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM a le h
    exact ⟨b, k, hle.ι _ _ hb, hmeta.1 _ _ hk, hsz.trans (hle.size _ _ hb).symm, hal⟩
  -- an allocation that `μ'` maps and `μ` does not is the `alloca`'s
  have hnewI : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      ∃ (y : local_id) (dt : dtyp) (anns : List (annotation dtyp)) (k : BlockMeta),
        i.1 = (IId y, INSTR_Alloca dt anns) ∧
        Maps.lookup y (locals st') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
        mem'.meta? b = some k ∧
        μ'.size aid = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∧
        (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ k.align := by
    intro aid b base h0 h1
    obtain ⟨y, dt, anns, md, k, hm, hlk, hk, -, -, -, -, -, hsz, hal, -⟩ := hnew aid b base h0 h1
    simp only [List.mem_singleton] at hm
    exact ⟨y, dt, anns, k, by rw [← hm], hlk, hk, hsz, hal⟩
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨hna, rfl⟩ | ⟨y, t, anns, n, base0, aidN, haid, hiy, hc, hlky, rfl⟩
  · -- not an `alloca`: the log is unchanged, and `μ'` maps nothing new
    have hnone : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) → False :=
      fun aid b base h0 h1 => by
        obtain ⟨y, dt, anns, -, hiy, -⟩ := hnewI aid b base h0 h1
        exact hna y dt anns hiy
    have hLM' : LogMatch μ' (nextPos x c st' x.log) mem' := fun a le h => hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → (x.log aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none => exact (hnone aid b base h0 hb).elim
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        exact hSL aid b base k h0 hk0 hkind
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv) with
          ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inr h
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg |
          ⟨le, b, k, hl, hb, hk, h1, h2, h3, h4, ⟨fr, hfr, hbf⟩, h5⟩
        · exact .inl (hg.mono hle hmeta.1)
        · obtain ⟨fr', hfr', hbf'⟩ := hmeta.2 fr hfr b hbf
          exact .inr ⟨le, b, k, hl, hle.ι _ _ hb, hmeta.1 _ _ hk, h1, h2, h3, h4, ⟨fr', hfr', hbf'⟩,
            by rw [hle.pad]; exact h5⟩
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases hLL3.1 z v hz hz' _ hpa with
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, hlive, hhid, hfr, hpad⟩ | h
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
          obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
          rw [hb] at hb2; cases hb2
          exact .inr ⟨le, b, k, hl, hb, hk, hlive, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
            hfr, hpad⟩
        · simp at h
  · -- an `alloca` of `y`: the fresh id `aidN` is logged
    have hn1 : n = 1 := by
      have := hcnt y t anns hiy
      simpa [Equiv.Whole.RunHypF3.AllocaCount, this] using hc
    subst hn1
    have hfresh : μ.ι.blockOf aidN = none := by rw [haid]; exact hp.fresh
    have hlogN : x.log aidN = none := by rw [haid]; exact hLM.fresh hp
    have hyex : ex ≠ some y := by
      intro he
      have hv := hex y he
      rw [hlky] at hv
      rcases hL1 y _ hv.symm aidN (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with
        ⟨b, r, k, hb, -⟩ | ⟨le, -, -, hl, -⟩
      · rw [hfresh] at hb; cases hb
      · rw [hlogN] at hl; cases hl
    obtain ⟨bN, kN, hbN, hkN, hszN, halN⟩ :
        ∃ b k, μ'.ι.blockOf aidN = some (b, base0) ∧ mem'.meta? b = some k ∧
          μ'.size aidN = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
          (Equiv.Whole.RunHypF3.declAlign t anns).toNat ∣ k.align := by
      rcases hLL3.1 y _ hlky hyex _ .base with
        ⟨addr, aid', b, base, k, he, hb, -⟩ | h
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        obtain ⟨y', dt, anns', k', hiy', hlk', hk', hsz, hal⟩ := hnewI aidN b base hfresh hb
        rw [hiy] at hiy'
        simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
        obtain ⟨rfl, rfl, rfl⟩ := hiy'
        rw [hlky] at hlk'
        simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
          Prod.mk.injEq] at hlk'
        obtain ⟨rfl, -⟩ := hlk'
        exact ⟨b, k', hb, hk', hsz, hal⟩
      · simp at h
    have hLM' : LogMatch μ' (nextPos x c st' (fun a => if a = aidN then
        some ⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
          Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)) mem' := by
      intro a le h
      change (if a = aidN then _ else x.log a) = some le at h
      by_cases ha : a = aidN
      · subst ha
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨bN, kN, hbN, hkN, ?_, fun al _ hd => Nat.dvd_trans hd halN⟩
        rw [hszN]
        show (N.mul 1 _).toNat = _
        rw [Equiv.Bridge.Num.N_mul_toNat]
        exact Nat.one_mul _
      · simp only [ha, ite_false] at h
        exact hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → ((fun a => if a = aidN then
          some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
            Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)
          aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none =>
        obtain ⟨y', dt, anns', -, hiy', hlk', -⟩ := hnewI aid b base h0 hb
        rw [hiy] at hiy'
        simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
        obtain ⟨rfl, rfl, rfl⟩ := hiy'
        rw [hlky] at hlk'
        simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq,
          Prod.mk.injEq, List.cons.injEq, and_true] at hlk'
        obtain ⟨-, rfl⟩ := hlk'
        simp
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        have := hmeta.1 _ _ hk0; rw [hk] at this; cases this
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL aid b base k h0 hk0 hkind)
        rw [hext aid le hl]; rfl
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv) with
          ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact .inl ⟨aid, by rw [he]⟩
        · exact .inr h
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg |
          ⟨le, b, k, hl, hb, hk, h1, h2, h3, h4, ⟨fr, hfr, hbf⟩, h5⟩
        · exact .inl (hg.mono hle hmeta.1)
        · obtain ⟨fr', hfr', hbf'⟩ := hmeta.2 fr hfr b hbf
          exact .inr ⟨le, b, k, hext aid le hl, hle.ι _ _ hb, hmeta.1 _ _ hk, h1, h2, h3, h4,
            ⟨fr', hfr', hbf'⟩, by rw [hle.pad]; exact h5⟩
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases hLL3.1 z v hz hz' _ hpa with
          ⟨addr, aid', b, base, k, he, hb, hk, hkind, hlive, hhid, hfr, hpad⟩ | h
        · obtain ⟨-, he2⟩ := Prod.mk.inj he
          have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
          subst he3
          obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
          obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
          rw [hb] at hb2; cases hb2
          exact .inr ⟨le, b, k, hl, hb, hk, hlive, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
            hfr, hpad⟩
        · simp at h

end Equiv.Whole.RelF3

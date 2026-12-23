import Equiv.Whole.MachineF4frExamples
import Equiv.Whole.RunHypF3Pairs

/-!
# A positive `RunHypF4fr` instance past a `freeze`

`GlueF4fr.RunHypF4fr` on `data/p3d-programs/F3/uninit_load.ll`, the rule-6 program of
`MachineF4frExamples`:

```
define i32 @main() {
  %p = alloca i32, align 8
  %x = load i32, ptr %p, align 4
  %f = freeze i32 %x
  %r = and i32 %f, 0
  ret i32 %r
}
```

Every `Reach4Fr` position of the program satisfies all six clauses, including the positions past the
`freeze` that F4's machine never reaches (`MachineF4frExamples.freeze_not_vstep4`) and F4fr's does
(`uninit_reach4Fr_after`). The theorem is unconditional, and its axioms are propext,
Classical.choice and Quot.sound.

The proof inverts `Reach4Fr` as `RunHypF3Uninit.runHypF3fr_uninit_load` inverts `ReachFr`:
- **Entry** (`main0_entryB`): `RunHypF3Pairs.main0_entry` with the entry bounds as premises. Both
  arms of `EntryPinF4` give them: F3's `EntryPin` (keys `< 48`, `≤ 24` live bytes), and F4's
  `EntryPin4` (keys and live bytes `< lowBound = 37`).
- **Steps** (`vstep4Fr_inv_ret`, `vstep4Fr_code`): a `VStep4Fr` from a non-call head drops the head.
  The library `intr` step needs a call head (`libIntr?`). The library `io` step makes Vellvm's own
  runner (`Good`) emit a `Call` event, which contradicts a known `RunsTo` to `Ret`; this is only
  needed at the `alloca`, whose successor state is the one the `load` reads.
- **Clause 1** (`RunF3On4Fr`): with no globals, `withLogG q x = x` (`withLogG_nil`), so this is
  F3fr's argument: the `load` through `%p` is in range and aligned (`RunHypF3Pairs.access_ok8`), and
  the `freeze` and the `and` are quiet.
- **Clauses 2–6** (`rest_of_noCall`): `BadConstWrite` needs a global, and `uninit_load.ll` has
  none. `BadBoundMalloc`, `BadPutsByte`, `BadIntrAccess` and `BadFree` need a `call` at the head,
  and no reachable position has one.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Equiv.Whole.RunHypF3fr
open Equiv.Examples.P3dF3 (F3_uninit_loadP F3_uninit_loadV lower_F3_uninit_load)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Whole.RunHypF4frUninit
open Equiv.Whole.RunHypF3Flags23 (size_eq_of_find quiet_head)
open Equiv.Whole.RunHypF3Pairs (nk8_le leP8 access_ok8)
open Equiv.Whole.RunHypF3frExamples (uDf ub0 u_defs loadI frzI addrA aidA pvA S1 runA)

/-! ## The entry, from either arm of `EntryPinF4` -/

open Vellvm.Utils.IntMaps in
/-- `RunHypF3Pairs.main0_entry` with the entry bounds (keys `< 48`, at most `36` live bytes) as
premises instead of F3's `EntryPin`, so that F4's `EntryPin4` arm also gives them. -/
theorem main0_entryB {q : mcfg dtyp} {df : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hdefs : q.m_definitions = [df])
    (hfind : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 0) {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry q F fv a s0 x0)
    (hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((3 : Nat) : Int)) (hlive : vlive s0.1 ≤ 36)
    (hpa : ArgsPin a) : ∃ va s, x0 = ⟨entryFrm df b0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 64) ∧
      vlive s.1 ≤ 48 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [hdefs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df'
  rw [hfind] at hb; cases hb
  have hc : combine_lists_varargs (df_args df) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    generalize df_args df = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  -- σ1
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
        (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hsz : vlive σ2 = vlive σ1 := by
    unfold vlive
    exact (size_eq_of_find _ _ (fun k => by
      have := hown k
      unfold Equiv.Ops.memV read_byte_raw_mem at this
      cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
        cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all))
  have hfk : ∀ k, (IM.find k (Memory_stack_memory (state_memory_stack σ2))).isSome =
      (IM.find k (Memory_stack_memory (state_memory_stack σ1))).isSome := by
    intro k
    have := hown k
    unfold Equiv.Ops.memV read_byte_raw_mem at this
    cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
      cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment
      (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))).preferred_alignment = 1 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [e]; decide +kernel
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))))).length = 12 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len, e]; decide +kernel
  rw [hal] at hσ1
  generalize hb : Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1 hlen12
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 3 1 (by decide) hkeys
  have h1 : (1 : N).toNat = 1 := rfl
  rw [h1] at hnk
  generalize hva0 : next_key_with_alignment _ 1 = addr0 at hσ1 hnk
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk1 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) ≠ none := by
      have := hfk k
      intro hn; apply hk
      show IM.find k (Memory_stack_memory (state_memory_stack σ2)) = none
      rw [hn] at this
      cases h : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;> simp_all
    rw [← hσ1] at hk1
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ k = Z.ofInt (addr0.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [Z.toInt_ofInt]; push_cast at hnk ⊢; omega
    · have := hkeys k (by
        have e := Equiv.Bridge.find_add_all_index_acc_out (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
          s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack)) k
          (by simpa [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq] using fun j hj he => hin ⟨j, hj, he⟩)
        have hk' := hk1
        erw [Equiv.Bridge.allocStack_mem] at hk'
        rw [e] at hk'; exact hk')
      push_cast at this; omega
  · show vlive σ2 ≤ 48
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 36 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

/-! ## F4fr's machine from a non-call head -/

/-- **`RunsToFr` is deterministic** (through Vellvm's own runner, which is `Good`). -/
theorem RunsToFr.det {X : Type} {F : FTab} {t : CFGtop X} {s s1 s2 : FusedS} {x1 x2 : X}
    (h1 : RunsToFr F t s x1 s1) (h2 : RunsToFr F t s x2 s2) : x1 = x2 ∧ s1 = s2 := by
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det (RunHypF3frExamples.RunsToFr.vrun h1)
    (RunHypF3frExamples.RunsToFr.vrun h2)
  cases e; exact ⟨rfl, rfl⟩

/-- A non-call instruction step is the only `VStepFr` (`RunHypF3Ctl.vstep_instr_inv`). -/
theorem vstepFr_instr_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : VStepFr q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsToFr F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  cases h with
  | instr _ i' c' _ _ s' _ log' hc' _ hr hl =>
    rw [hc] at hc'; cases hc'
    exact ⟨s', log', rfl, hr, hl⟩
  | call _ i' c' _ _ _ _ _ _ _ _ _ _ _ hc' hi' =>
    rw [hc] at hc'; cases hc'; rw [hnc] at hi'; cases hi'
  | jump _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | ret _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- **A `VStep4Fr` from a non-call head drops it**, whatever the state it leaves. -/
theorem vstep4Fr_code {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (h : GlueF4fr.VStep4Fr q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ := by
  rcases h with ⟨⟨hv, -⟩ | hl, -⟩
  · obtain ⟨s', log', rfl, -⟩ := vstepFr_instr_inv hc hnc hv
    exact ⟨s', log', rfl⟩
  · cases hl with
    | intr _ _ _ _ _ s' _ log' _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', log', rfl⟩
    | io _ _ _ _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨s', _, rfl⟩

/-- **A `VStep4Fr` from a non-call head that Vellvm's own runner runs to `Ret` is an instruction
step** (`VStepFr.instr`): the `intr` library step needs a call head (`libIntr?`), and the `io` step
would make the same runner emit a `Call` event. -/
theorem vstep4Fr_inv_ret {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false)
    (hret : ∃ s1, TauTo (VRun (mcfg_ctx F) (denote_instr i fr.va) s) (Ret (s1, ())))
    (h : GlueF4fr.VStep4Fr q F ⟨fr, cs, s, log⟩ y) :
    ∃ s' log', y = ⟨{ fr with code := c }, cs, s', log'⟩ ∧ RunsToFr F (denote_instr i fr.va) s () s' ∧
      logAfter F i s s' log log' := by
  rcases h with ⟨⟨hv, -⟩ | hl, -⟩
  · exact vstepFr_instr_inv hc hnc hv
  · cases hl with
    | intr _ i' c' _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'
      exfalso; unfold isCall at hnc; unfold GlueF4.libIntr? at hn
      split at hn
      · rename_i h; rw [h] at hnc; cases hnc
      · cases hn
    | io _ i' c' _ _ s1 _ _ dt cc fv args kV ld bs hc' hr =>
      rw [hc] at hc'; cases hc'
      obtain ⟨s2, h2⟩ := hret
      obtain ⟨h1, k', h3, -⟩ := hr (VRunner (mcfg_ctx F) Unit) (RunHypF3frExamples.good_VRunner F Unit)
        (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
      have hv := h1.trans h3
      simp only [bind_ret_r, VRunner] at hv
      exact (Equiv.Whole.GlueExamples.TauTo_ret_vis h2 hv).elim

/-- No `VStep4Fr` from the end of `@main`'s code when its terminator is a `ret` and there is no
caller (`RunHypF3Ctl.vstep_ret_nil`). -/
theorem vstep4Fr_ret_nil {q : mcfg dtyp} {F : FTab} {fr : VFrm} {s : FusedS} {log : N → Option LogE}
    {y : VPos} (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) : ¬ GlueF4fr.VStep4Fr q F ⟨fr, [], s, log⟩ y := by
  rintro ⟨⟨h, -⟩ | hl, -⟩
  · cases h with
    | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | jump _ _ _ _ _ _ _ _ _ hj =>
      rw [ht] at hj; exact RunHypF3frExamples.ret_term_not_jump_fr _ _ _ _ _ _ _ hj
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-! ## F4's own clauses, on a module without globals and a non-call head -/

/-- On a module without globals, `logG` is the log (`globalLogE` is `none`). -/
theorem withLogG_nil {q : mcfg dtyp} (hg : q.m_globals = []) (x : VPos) : GlueF4.withLogG q x = x := by
  obtain ⟨fr, cs, s, log⟩ := x
  show ({ top := fr, callers := cs, st := s, log := GlueF4.logG q ⟨fr, cs, s, log⟩ } : VPos) = _
  congr 1; funext aid
  simp [GlueF4.logG, GlueF4.globalLogE, hg]

/-- **Clauses 2–6 of `RunHypF4fr` hold at a position without a `call` at its head**, on a module
without globals. -/
theorem rest_of_noCall {q : mcfg dtyp} {F : FTab} {x : VPos} (hg : q.m_globals = [])
    (hnc : ∀ i c, x.top.code = i :: c → isCall i = false) :
    ¬ GlueF4.BadConstWrite q F x ∧ ¬ GlueF4.BadBoundMalloc F x ∧ ¬ GlueF4.BadPutsByte F x ∧
      ¬ GlueF4.BadIntrAccess q F x ∧ ¬ GlueF4.BadFree F x := by
  have hM : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  have hF : GlueF4.headFree x = none := by
    unfold GlueF4.headFree; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  have hI : GlueF4.headMemIntr x = none := by
    unfold GlueF4.headMemIntr; split
    · rename_i h; have := hnc _ _ h; simp [isCall] at this
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, -, -, -, hgm, -⟩
    rw [hg] at hgm; cases hgm
  · rintro ⟨_, _, _, _, h, -⟩; rw [hM] at h; cases h
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩
    have := hnc _ _ h; simp [isCall] at this
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩; rw [hI] at h; cases h
  · rintro ⟨_, _, _, _, h, -⟩; rw [hF] at h; cases h

/-! ## `uninit_load.ll` -/

set_option maxRecDepth 10000 in
theorem u_facts : RM.find (init (df_instrs uDf)) (ocfg_map (blks (df_instrs uDf))) = some ub0 ∧
    (df_args uDf).length = 0 ∧ ∃ mdA mdL mdF iA,
    ub0.blk_code = [((IId pId, INSTR_Alloca i32 [al8]), mdA), loadI mdL, frzI mdF, iA] ∧
    Equiv.Corr.loadMdNone mdL = true ∧ quietI iA = true ∧
    ∃ iid dt op mdT, ub0.blk_term = ((iid, TERM_Ret (dt, op)), mdT) :=
  ⟨rfl, rfl, _, _, _, _, rfl, by decide +kernel, rfl, _, _, _, _, rfl⟩

theorem u_decls : F3_uninit_loadV.m_declarations = [] := by decide +kernel
theorem u_globals : F3_uninit_loadV.m_globals = [] := by decide +kernel
theorem u_lowBound : Equiv.Ops.MemInvInitF4.lowBound F3_uninit_loadV = 37 := by decide +kernel

open Vellvm.Utils.IntMaps in
/-- **Every `Reach4Fr` position of `uninit_load.ll`** has no F3 violation and no `call` at its head. -/
theorem reach4Fr_facts (F : FTab) (x : VPos) (hx : GlueF4fr.Reach4Fr F3_uninit_loadP F x) :
    ¬ Bad F x ∧ ∀ i c, x.top.code = i :: c → isCall i = false := by
  obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, -, hpa⟩ := hx
  rw [lower_F3_uninit_load] at hVE hs hpin
  obtain ⟨hfind, hlen, mdA, mdL, mdF, iA, hcode, hmd, hqA, iid, dt, op, mdT, hterm⟩ := u_facts
  -- the entry bounds, from either arm of `EntryPinF4`
  have hb : (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((3 : Nat) : Int)) ∧ vlive s0.1 ≤ 36 := by
    rcases hpin with ⟨hp, -⟩ | ⟨hp, -⟩
    · have hprov : s0.1.state_provenance.toNat ≤ 3 := by
        have := hp.2; rw [u_defs, u_decls, u_globals] at this; simpa using this
      refine ⟨fun k hk => ?_, ?_⟩
      · have := hp.key_lt k hk; rw [u_defs, u_decls, u_globals] at this; simpa using this
      · obtain ⟨μ, hV⟩ := hp.1
        have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
    · obtain ⟨hk, hl⟩ := hp.bounds
      rw [u_lowBound] at hk hl
      refine ⟨fun k hkk => ?_, by unfold Equiv.Ops.LiveBound.VLive at hl; unfold vlive; omega⟩
      cases hf : IM.find k (Memory_stack_memory (state_memory_stack s0.1)) with
      | none => exact absurd hf hkk
      | some b => have := (hk k b hf).2; push_cast; omega
  obtain ⟨va, s, rfl, hkeys, hlive⟩ := main0_entryB u_defs hfind hlen hVE hb.1 hb.2 hpa
  have hss : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by
    decide +kernel
  have hda : (declAlign i32 [al8]).toNat = 8 := by decide +kernel
  have h72 : (addrA s).toInt ≤ 72 := nk8_le _ hkeys
  have hpos : 0 < (addrA s).toInt := Equiv.Sim.VMainF1.next_key_pos _ _
  have hc0 : (RunHypF3.entryFrm uDf ub0 (some va)).code =
      ((IId pId, INSTR_Alloca i32 [al8]), mdA) :: [loadI mdL, frzI mdF, iA] := hcode
  have hnc : isCall iA = false := by
    revert hqA; unfold quietI isCall; split <;> simp_all
  -- position 0: the alloca
  cases hs with
  | refl =>
    refine ⟨fun hb => ?_, fun i c h => by rw [hc0] at h; cases h; rfl⟩
    rcases hb with hb | hb | hb | hb
    · exact not_badAccess_of_none (headAccess_none_of_alloca hc0) hb
    · exact not_badInbounds_of_head hc0 (by intros; simp) hb
    · exact not_badAlign_of_none (headAccess_none_of_alloca hc0) hb
    · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
      rw [hc0] at h'; cases h'
      have hn1 : n = 1 := hn
      subst hn1
      apply hno
      rw [hss, hda]
      have ha : nextAddr s.1 8 ≤ 72 := h72
      show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
  | step h1 hs =>
  have hrA : RunsToFr F _ s () (S1 s) := runsTo_fr (runA F s mdA (some va))
  obtain ⟨s1', log1, rfl, hr1, hl1⟩ :=
    vstep4Fr_inv_ret hc0 rfl ⟨_, RunHypF3frExamples.RunsToFr.vrun hrA⟩ h1
  cases (RunsToFr.det hr1 hrA).2
  have hlp : Maps.lookup pId (locals (S1 s)) = some (pvA s) := RMLaw.lookup_add_eq _ _ _
  have hlog1 : log1 (aidA s) = some (leP8 (addrA s)) := by
    obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
    have hn1 : n = 1 := hn
    subst hn1
    rw [hlp] at hv; cases hv; cases hp
    simp [leP8]
  -- position 1: the load through `%p`
  cases hs with
  | refl =>
    refine ⟨fun hb => ?_, fun i c h => by cases h; rfl⟩
    rcases hb with hb | hb | hb | hb
    · exact (access_ok8 (addrA s) (aidA s) rfl hlp hlog1 (by omega) h72).1 hb
    · exact not_badInbounds_of_head rfl (by intros; simp) hb
    · exact (access_ok8 (addrA s) (aidA s) rfl hlp hlog1 (by omega) h72).2 hb
    · exact not_badBound_of_head rfl (by intros; simp) hb
  | step h2 hs =>
  obtain ⟨s2, log2, rfl⟩ := vstep4Fr_code rfl rfl h2
  -- position 2: the freeze (F4's machine stops here; F4fr's goes on)
  cases hs with
  | refl => exact ⟨quiet_head rfl rfl, fun i c h => by cases h; rfl⟩
  | step h3 hs =>
  obtain ⟨s3, log3, rfl⟩ := vstep4Fr_code rfl rfl h3
  -- position 3: the `and`
  cases hs with
  | refl => exact ⟨quiet_head rfl hqA, fun i c h => by cases h; exact hnc⟩
  | step h4 hs =>
  obtain ⟨s4, log4, rfl⟩ := vstep4Fr_code rfl hnc h4
  -- position 4: the `ret`; no further step
  cases hs with
  | refl => exact ⟨not_bad_of_quiet (fun i c h => by cases h), fun i c h => by cases h⟩
  | step h5 _ => exact absurd h5 (vstep4Fr_ret_nil rfl iid dt op mdT hterm)

/-- **`RunHypF4fr` holds on `uninit_load.ll`**, a program whose run crosses a `freeze` of poison:
all six clauses at every `Reach4Fr` position, with no premise. -/
theorem runHypF4fr_uninit_load : GlueF4fr.RunHypF4fr F3_uninit_loadP := by
  have hg : (Equiv.Corr.lower F3_uninit_loadP).m_globals = [] := by
    rw [lower_F3_uninit_load]; exact u_globals
  refine ⟨fun F x hx => ?_, fun F x hx => (rest_of_noCall hg (reach4Fr_facts F x hx).2).1,
    fun F x hx => (rest_of_noCall hg (reach4Fr_facts F x hx).2).2.1,
    fun F x hx => (rest_of_noCall hg (reach4Fr_facts F x hx).2).2.2.1,
    fun F x hx => (rest_of_noCall hg (reach4Fr_facts F x hx).2).2.2.2.1,
    fun F x hx => (rest_of_noCall hg (reach4Fr_facts F x hx).2).2.2.2.2⟩
  rw [withLogG_nil hg]; exact (reach4Fr_facts F x hx).1

end Equiv.Whole.RunHypF4frUninit

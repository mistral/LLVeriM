import Equiv.Whole.RunHypF3Calls
import Equiv.Whole.RunHypF3CallPinExamples
/-!
# `RunHypF3` on the call pairs of `ExamplesRunF3` (caller side)

`ptr_arg.ll` (`@main` calls `@inc(ptr %p)` twice) is a two-frame run. This file inverts `Reach` on
`@main`'s frame, as `RunHypF3Pairs` does for the one-frame pairs:
- `mainN_entry` (several definitions, `P = 4`) bounds the entry: keys `< 77`, at most 44 live bytes;
- the `alloca` is `AllocOk` and logs `leP8 addr`, with `addr ≤ 88` and `8 ∣ addr`;
- the `store` and the `load` access 4 bytes at offset 0 of that block (`access_p`);
- each `call @inc(ptr %p)` is pinned (`CallPin`): the step enters `@inc` with `%p`'s value
  (`callPin_callee_n`); `@inc`'s frame is the callee's part (`IncCallee`,
  `RunHypF3Callee.inc_callee`); its `ret void` returns to `@main` (`vstep_retv_inv`), and the rest of
  the `call` (`callPost` at `IVoid`) leaves the state as `retSt` made it, so `%p` and the log are
  `@main`'s again (`call_seg`).

`runHypF3_ptr_arg_of_callee` takes `IncCallee` as a premise.
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.EOU
open Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Whole.RunHypF3CallPairs
open Equiv.Examples.P3dF3 (F3_ptr_argP F3_ptr_argV lower_F3_ptr_arg)
open Equiv.Whole.RunHypF3CallPinExamples
open Equiv.Whole.RunHypF3Calls (mainN_entry)
open Equiv.Whole.RunHypF3Pairs (leP8 access_bad_ok)
open Equiv.Whole.RunHypF3Flags23 (quiet_head)

/-! ## Generic steps: the end of a `ret void` frame, the rest of a void call -/

/-- A `ret void` terminator never jumps. -/
theorem retv_not_jump {F : FTab} (iid : instr_id) (md : List (metadata dtyp)) (s s' : FusedS)
    (tgt : block_id) : ¬ RunsTo F (denote_terminator ((iid, TERM_Ret_void), md)) s (.inl tgt) s' := by
  intro h
  have h := RunsTo.vrun h
  simp only [denote_terminator, ITree.pure_eq, VRun_ret] at h
  have e := Equiv.Whole.GlueExamples.TauTo_ret_det h (.refl _)
  simp at e

/-- **`vstep_ret_inv` at a `ret void`**: back to the caller, with the `call`'s continuation. -/
theorem vstep_retv_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {c : VCaller} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = []) (iid : instr_id) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret_void), md)) (h : VStep q F ⟨fr, c :: cs, s, log⟩ y) :
    ∃ (v : dvalue) (s2 s3 : FusedS) (fm : Frame),
      y = ⟨c.frm, cs, s3, log⟩ ∧ RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 := by
  cases h with
  | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | jump _ _ _ _ _ _ _ _ _ hj => rw [ht] at hj; exact (retv_not_jump _ _ _ _ _ hj).elim
  | ret _ _ _ _ s2 s3 _ v fm _ _ _ hk => exact ⟨v, s2, s3, fm, rfl, hk⟩

/-- **The rest of a void call** (`callPost` at `IVoid`, no attribute, no `!range`) returns at once
and leaves the state unchanged. -/
theorem callPost_void (F : FTab) (n : int_ast) (dt : dtyp) (md : List (metadata dtyp))
    (hmd : metadata_range md = none) (v : dvalue) (st : FusedS) :
    RunsTo F (Equiv.Sim.Call.callPost (IVoid n) dt [] md (.inr v)) st () st := by
  intro T O r _ k
  exact Equiv.Sim.Call.VRun_call_post r (IVoid n) dt [] md rfl rfl hmd k st v

/-- A position whose head is a `call` is not `Bad`. -/
theorem call_not_bad {F : FTab} {x : VPos} {id : instr_id} {f : dtyp × exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (h : x.top.code = ((id, INSTR_Call f args anns obs), md) :: c) : ¬ Bad F x := by
  have hacc : headAccess x = none := by unfold headAccess; rw [h]; cases id <;> rfl
  rintro (hb | hb | hb | hb)
  · exact not_badAccess_of_none hacc hb
  · exact not_badInbounds_of_head h (by intros; simp) hb
  · exact not_badAlign_of_none hacc hb
  · exact not_badBound_of_head h (by intros; simp) hb

/-! ## `ptr_arg.ll`

```
define void @inc(ptr %p) {
  %x = load i32, ptr %p, align 4
  %y = add i32 %x, 5
  store i32 %y, ptr %p, align 4
  ret void
}
define i32 @main() {
  %p = alloca i32, align 8
  store i32 10, ptr %p, align 4
  call void @inc(ptr %p)
  call void @inc(ptr %p)
  %r = load i32, ptr %p, align 4
  ret i32 %r
}
```
-/

abbrev rI : raw_id := Name (string% "r")
abbrev c10 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D1))

/-- `call void @inc(ptr %p)` with instruction id `IVoid n` (`callInc md` is `n = 1`). -/
abbrev callIncN (n : int_ast) (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "inc")))) argsP [] []), md)

set_option maxRecDepth 10000 in
theorem pm_facts : ∃ mdA mdS md1 md2 mdL mdT,
    paMainB0.blk_code = [((IId pId, INSTR_Alloca i32 [al8]), mdA),
      ((IVoid 0, INSTR_Store (i32, c10) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS),
      callIncN 1 md1, callIncN 2 md2,
      ((IId rI, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdL)] ∧
    paMainB0.blk_term = ((IVoid 3, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdT) ∧
    metadata_range md1 = none ∧ metadata_range md2 = none ∧ (df_args paMain).length = 0 :=
  ⟨_, _, _, _, _, _, rfl, rfl, by decide +kernel, by decide +kernel, rfl⟩

theorem pa_decls : F3_ptr_argV.m_declarations = [] := by decide +kernel
theorem pa_globals : F3_ptr_argV.m_globals = [] := by decide +kernel

/-- `callPin_callee` at `call void @inc(ptr %p)` with any instruction id `IVoid n`. -/
theorem callPin_callee_n {F : FTab} {x y : VPos} {n : int_ast} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callIncN n md :: c) (h : CallPin F3_ptr_argV F x y) :
    ∃ dvs, Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) argsP dvs ∧
      y = ⟨entryFrm paInc paIncB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost (IVoid n) (DTYPE_Base DTYPE_Void) [] md, x.st⟩
          :: x.callers, callSt x.st paInc (Equiv.Sim.Call.callArgs argsP dvs), x.log⟩ := by
  obtain ⟨hni, hnm, -, hbi, -, -, -, -⟩ := pa_facts
  obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hi, hd, hb, hv, rfl⟩ := h _ c hc rfl
  simp only [Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hi
  obtain ⟨⟨rfl, ⟨rfl, hn⟩, rfl, rfl, rfl⟩, rfl⟩ := hi
  rw [pa_defs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [hbi] at hb; cases hb
    exact ⟨dvs, hv, rfl⟩
  · exact absurd (hnm.symm.trans hn.symm) main_ne_inc

/-- `@inc`'s frame once its code has run: only its `ret void` is left. -/
def incRetFrm (va : Option ptr) : VFrm := { entryFrm paInc paIncB0 va with code := [] }

/-- **The callee's part** (`RunHypF3Callee.inc_callee`): from `@inc`'s
entry, with `%p` a pointer at offset 0 of a logged block it fits in, 4-aligned, every position is
either not `Bad` or past `@inc`'s code, at its `ret void`, with the log unchanged; the run then goes
on from the step out of that `ret`. -/
def IncCallee : Prop :=
  ∀ {F : FTab} {va : Option ptr} {cs : List VCaller} {s : FusedS} {log : N → Option LogE}
    {addr : Z} {aid : N} {le : LogE},
    Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) →
    log aid = some le → 0 ≤ addr.toInt → addr.toInt + 4 ≤ 2 ^ 64 →
    inAlloc (addr.toInt - le.base.toInt) 4 le.size.toNat = true →
    (4 ∣ le.align.toNat ∧ (4 : Int) ∣ addr.toInt - le.base.toInt) → (4 : Int) ∣ addr.toInt →
    ∀ {y : VPos}, VStepsN F3_ptr_argV F ⟨entryFrm paInc paIncB0 va, cs, s, log⟩ y →
      ¬ Bad F y ∨ ∃ s' w, VStep F3_ptr_argV F ⟨incRetFrm va, cs, s', log⟩ w ∧ VStepsN F3_ptr_argV F w y

/-- `%p` in `@inc`'s argument frame is the call's argument. -/
theorem callSt_lookup_p (s : FusedS) (dv : dvalue) :
    Maps.lookup pId (locals (callSt s paInc (Equiv.Sim.Call.callArgs argsP [dv]))) = some dv := by
  obtain ⟨-, -, hai, -⟩ := pa_facts
  simp [callSt, argFrame, Equiv.Sim.Call.callArgs, Equiv.Sim.VInstr.locals, hai]
  rw [Equiv.Sim.RMLaw.lookup_add_eq]

/-- **A call of `@inc` from `@main`**: past `call void @inc(ptr %p)`, a position is either not `Bad`
or `@main`'s next position, with `@main`'s locals and log. -/
theorem call_seg (hcallee : IncCallee) {F : FTab} {fr : VFrm} {n : int_ast} {md : List (metadata dtyp)}
    {c : code dtyp} {cs : List VCaller} {st : FusedS} {log : N → Option LogE} {addr : Z} {aid : N} {z : VPos}
    (hc : fr.code = callIncN n md :: c) (hmd : metadata_range md = none)
    (hp : Maps.lookup pId (locals st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : log aid = some (leP8 addr)) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt ≤ 2 ^ 60)
    (h8 : (8 : Int) ∣ addr.toInt)
    (hs : VStepsN F3_ptr_argV F ⟨fr, cs, st, log⟩ z) :
    ¬ Bad F z ∨ ∃ st', locals st' = locals st ∧ VStepsN F3_ptr_argV F ⟨{ fr with code := c }, cs, st', log⟩ z := by
  cases hs with
  | refl => exact .inl (call_not_bad hc)
  | step h hs =>
  obtain ⟨dvs, hv, rfl⟩ := callPin_callee_n (x := ⟨fr, cs, st, log⟩) hc h.2
  obtain - | ⟨hv1, hv2⟩ := hv
  cases hv2
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pI)) st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hp
  cases EvalTo.det hev hv1
  rcases hcallee (callSt_lookup_p _ _) hlog h0 (by omega)
    (by simp only [leP8, Int.sub_self]; decide +kernel)
    (by simp only [leP8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)
    (Int.dvd_trans (by decide) h8) hs with hb | ⟨s', w, hw, hs⟩
  · exact .inl hb
  obtain ⟨-, -, -, -, -, -, -, -⟩ := pa_facts
  have ht : (incRetFrm (some (callVa st))).term = ((IVoid 1, TERM_Ret_void), paIncB0.blk_term.2) := rfl
  obtain ⟨v, s2, s3, fm, rfl, hk⟩ := vstep_retv_inv rfl _ _ ht hw
  have e := (RunsTo.det hk (callPost_void F n _ md hmd v _)).2
  subst e
  exact .inr ⟨_, locals_retSt _ _ _, hs⟩

/-- A 4-byte access through `%p` at offset 0 of its `alloca i32, align 8` block is not `Bad`. -/
theorem access_p {F : FTab} {x : VPos} {addr : Z} {aid : N}
    (hA : headAccess x = some (i32, accAlign i32 [al4], DTYPE_Base DTYPE_Pointer, pE))
    (hl : Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = some (leP8 addr)) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt ≤ 2 ^ 60) : ¬ Bad F x :=
  access_bad_ok addr aid (leP8 addr) hA hl hlog h0 (by rw [ss_i32]; omega)
    (by simp only [leP8, Int.sub_self]; decide +kernel)
    (by simp only [leP8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)

/-- **`RunHypF3` holds on `ptr_arg.ll`**, given the callee's part (`IncCallee`). -/
theorem runHypF3_ptr_arg_of_callee (hcallee : IncCallee) : GlueF3.RunHypF3 F3_ptr_argP := by
  have key : ∀ F x, Reach F3_ptr_argP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_ptr_arg] at hVE hs hpin
    obtain ⟨-, hnm, -, -, hfind, -, -, -⟩ := pa_facts
    obtain ⟨mdA, mdS, md1, md2, mdL, mdT, hcode, hterm, hmd1, hmd2, hlen⟩ := pm_facts
    have hmain : ∀ d ∈ F3_ptr_argV.m_definitions, dc_name (df_prototype d) = Name (string.ofString "main") → d = paMain := by
      intro d hd hn
      rw [pa_defs] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact absurd hn (by decide +kernel)
      · rfl
    have hP : 2 + F3_ptr_argV.m_definitions.length + F3_ptr_argV.m_declarations.length +
        F3_ptr_argV.m_globals.length = 4 := by rw [pa_defs, pa_decls, pa_globals]; rfl
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := mainN_entry hmain hP hfind hlen hVE hpin hpa
    have hss : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    have hda : (declAlign i32 [al8]).toNat = 8 := by decide +kernel
    -- the alloca
    have hAl := alloca_al i32 8 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h88 : addr.toInt ≤ 88 := by
      have := Equiv.Ops.EntryBound.nextKey_le s.1.state_memory_stack.Memory_stack_memory 5 8 (by decide)
        (by intro k h; have := hkeys k h; push_cast at this ⊢; omega)
      have h8 : (8 : N).toNat = 8 := rfl
      rw [h8, haddr] at this; push_cast at this; omega
    have hdvd : (8:Int) ∣ addr.toInt := haddr ▸ RunHypF3frExamples.nk_dvd8 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al8]), mdA) va) s () s1 :=
      fun va => alloca_step F pId i32 [al8] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : paMainB0.blk_code = ((IId pId, INSTR_Alloca i32 [al8]), mdA) ::
        [((IVoid 0, INSTR_Store (i32, c10) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS),
         callIncN 1 md1, callIncN 2 md2,
         ((IId rI, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdL)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none (headAccess_none_of_alloca hc0) hb
      · exact not_badInbounds_of_head hc0 (by intros; simp) hb
      · exact not_badAlign_of_none (headAccess_none_of_alloca hc0) hb
      · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
        rw [show (entryFrm paMain paMainB0 (some va)).code = paMainB0.blk_code from rfl, hc0] at h'; cases h'
        have hn1 : n = 1 := hn
        subst hn1
        apply hno
        rw [hss, hda]
        have ha : nextAddr s.1 8 ≤ 88 := by
          unfold nextAddr; rw [show N.ofNat 8 = (8 : N) from rfl, haddr]; exact h88
        show AllocOk (vlive s.1) 4 8 (nextAddr s.1 8)
        unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leP8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leP8]
    -- the store
    have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
        ∃ mb, read_byte_raw_mem (Equiv.Ops.memV σ1) (Z.ofInt (addr.toInt + i)) = some (mb, some aid) := by
      intro i hi
      rw [← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
      split
      · exact ⟨_, rfl⟩
      · rename_i hn
        exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len]; omega) hn
    obtain ⟨dv10, hv10⟩ : ∃ dv, atomVal (locals s1) (some i32) c10 = some (DVALUE_Base dv) := ⟨_, rfl⟩
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) dv10 σ1 addr aid hown
    have hrunS : ∀ va, RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, c10) (DTYPE_Base DTYPE_Pointer, pE) [al4]), mdS) va)
        s1 () (σ2, s1.2) := fun va =>
      store_step F 0 i32 _ _ pE [al4] mdS va s1 _ (addr, some [aid]) σ2 hv10 hlp
        (hal4 addr aid (Int.dvd_trans (by decide) hdvd)) hst
    -- position 1: the store
    cases hs with
    | refl => exact access_p rfl hlp hlog1 (by omega) (by omega)
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    cases (RunsTo.det hr2 (hrunS _)).2
    have hlog2 : log2 = log1 := hl2
    subst hlog2
    replace hlp : Maps.lookup pId (locals (σ2, s1.2)) = some pv := hlp
    -- positions 2..: the first call
    rcases call_seg hcallee rfl hmd1 hlp hlog1 (by omega) (by omega) hdvd hs with hb | ⟨st3, hl3, hs⟩
    · exact hb
    rw [← hl3] at hlp
    -- the second call
    rcases call_seg hcallee rfl hmd2 hlp hlog1 (by omega) (by omega) hdvd hs with hb | ⟨st4, hl4, hs⟩
    · exact hb
    rw [← hl4] at hlp
    -- the load
    cases hs with
    | refl => exact access_p rfl hlp hlog1 (by omega) (by omega)
    | step h5 hs =>
    obtain ⟨s5, log5, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5.1
    -- the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h6 _ => exact absurd h6.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3CallPairs

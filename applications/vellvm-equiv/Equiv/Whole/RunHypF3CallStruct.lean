import Equiv.Whole.RunHypF3CallPairs
import Equiv.Whole.RunHypF3Agg
/-!
# `RunHypF3` on `call_struct.ll`, caller side

```
define void @swap(ptr %p) {
  %s = load {i32, i32}, ptr %p, align 4
  ... (extractvalue, insertvalue)
  store {i32, i32} %t1, ptr %p, align 4
  ret void
}
define i32 @main() {
  %p = alloca {i32, i32}, align 4
  %s0 = insertvalue {i32, i32} undef, i32 3, 0
  %s1 = insertvalue {i32, i32} %s0, i32 9, 1
  store {i32, i32} %s1, ptr %p, align 4
  call void @swap(ptr %p)
  %q = load {i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32} %q, 0
  %b = extractvalue {i32, i32} %q, 1
  %t = mul i32 %a, 10
  %r = add i32 %t, %b
  ret i32 %r
}
```

As `RunHypF3CallPairs` does for `ptr_arg.ll`: `mainN_entry` (`P = 4`) bounds the entry; the
`alloca` (align 4) logs `leS8 addr` with `addr ≤ 84` and `4 ∣ addr`; the `store` and the `load`
access 8 bytes at offset 0 of that block; the `call @swap(ptr %p)` is pinned (`CallPin`) and
enters `@swap` with `%p`'s value. `@swap`'s frame is the callee's part (`SwapCallee`,
`RunHypF3Callee.swap_callee`); its `ret void` returns to `@main` (`vstep_retv_inv`), and `callPost` at
`IVoid` keeps `%p` and the log (`call_seg_cs`).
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
namespace Equiv.Whole.RunHypF3CallStruct
open Equiv.Examples.P3dF3 (F3_call_structP F3_call_structV lower_F3_call_struct)
open Equiv.Whole.RunHypF3CallPinExamples (pI ptrT argsP)
open Equiv.Whole.RunHypF3CallPairs (vstep_retv_inv callPost_void call_not_bad)
open Equiv.Whole.RunHypF3Calls (mainN_entry)
open Equiv.Whole.RunHypF3Pairs (access_bad_ok halK)
open Equiv.Whole.RunHypF3Agg (isRet of_isRet st2 s0I s1I bbI)
open Equiv.Whole.RunHypF3Flags23 (quiet_head)

def csSwap : definition dtyp (cfg dtyp) := F3_call_structV.m_definitions[0]!
def csMain : definition dtyp (cfg dtyp) := F3_call_structV.m_definitions[1]!
def csSwapB0 : block dtyp := (blks (df_instrs csSwap))[0]!
def csMainB0 : block dtyp := (blks (df_instrs csMain))[0]!

set_option maxRecDepth 10000 in
theorem cs_defs : F3_call_structV.m_definitions = [csSwap, csMain] := by
  unfold csSwap csMain F3_call_structV; rfl
theorem cs_decls : F3_call_structV.m_declarations = [] := by decide +kernel
theorem cs_globals : F3_call_structV.m_globals = [] := by decide +kernel

abbrev cI (c : Decimal.uint) : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos c))
abbrev qI : raw_id := Name (string% "q")
abbrev aI : raw_id := Name (string% "a")
abbrev tI : raw_id := Name (string% "t")
abbrev rI : raw_id := Name (string% "r")
abbrev opS0 : exp dtyp := OP_InsertValue (st2, EXP_Undef) (i32, cI Decimal.Nil.D3) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)]
abbrev opS1 : exp dtyp := OP_InsertValue (st2, EXP_Ident (ID_Local s0I)) (i32, cI Decimal.Nil.D9) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)]

/-- `call void @swap(ptr %p)`. -/
abbrev callSwap (md : List (metadata dtyp)) : VInstrT :=
  ((IVoid 1, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name (string% "swap")))) argsP [] []), md)

set_option maxRecDepth 10000 in
theorem cs_facts :
    dc_name (df_prototype csSwap) = Name (string% "swap") ∧
    dc_name (df_prototype csMain) = Name (string% "main") ∧
    df_args csSwap = [pI] ∧ (df_args csMain).length = 0 ∧
    RM.find (init (df_instrs csSwap)) (ocfg_map (blks (df_instrs csSwap))) = some csSwapB0 ∧
    RM.find (init (df_instrs csMain)) (ocfg_map (blks (df_instrs csMain))) = some csMainB0 ∧
    csSwapB0.blk_term.1 = (IVoid 1, TERM_Ret_void) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
theorem cm_facts : ∃ mdA mdI0 mdI1 mdS mdC mdL mdX1 mdX2 mdT mdR mdRt,
    csMainB0.blk_code = [((IId pId, INSTR_Alloca st2 [al4]), mdA),
      ((IId s0I, INSTR_Op opS0), mdI0),
      ((IId s1I, INSTR_Op opS1), mdI1),
      ((IVoid 0, INSTR_Store (st2, EXP_Ident (ID_Local s1I)) (RunHypF3CallPinExamples.ptrT, pE) [al4]), mdS),
      callSwap mdC,
      ((IId qI, INSTR_Load st2 (RunHypF3CallPinExamples.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local qI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local qI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX2),
      ((IId tI, INSTR_Op (OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local aI)) (cI (Decimal.Nil.D0.D1)))), mdT),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local tI)) (EXP_Ident (ID_Local bbI)))), mdR)] ∧
    csMainB0.blk_term = ((IVoid 2, TERM_Ret (i32, EXP_Ident (ID_Local rI))), mdRt) ∧
    metadata_range mdC = none :=
  by refine ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, by decide +kernel⟩

theorem main_ne_swap : Name (string% "main") ≠ Name (string% "swap") := by decide

/-- `callPin_callee` at `call void @swap(ptr %p)`: only `@swap`, at its entry block. -/
theorem callPin_swap {F : FTab} {x y : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = callSwap md :: c) (h : CallPin F3_call_structV F x y) :
    ∃ dvs, Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 x.st dv) argsP dvs ∧
      y = ⟨entryFrm csSwap csSwapB0 (some (callVa x.st)),
        ⟨{ x.top with code := c }, Equiv.Sim.Call.callPost (IVoid 1) (DTYPE_Base DTYPE_Void) [] md, x.st⟩
          :: x.callers, callSt x.st csSwap (Equiv.Sim.Call.callArgs argsP dvs), x.log⟩ := by
  obtain ⟨hns, hnm, -, -, hbs, -, -⟩ := cs_facts
  obtain ⟨id, dt, argsE, anns, obs, md', dvs, dfg, b0, hi, hd, hb, hv, rfl⟩ := h _ c hc rfl
  simp only [Prod.mk.injEq, instr.INSTR_Call.injEq, exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hi
  obtain ⟨⟨rfl, ⟨rfl, hn⟩, rfl, rfl, rfl⟩, rfl⟩ := hi
  rw [cs_defs] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [hbs] at hb; cases hb
    exact ⟨dvs, hv, rfl⟩
  · exact absurd (hnm.symm.trans hn.symm) main_ne_swap

/-- `@swap`'s frame once its code has run: only its `ret void` is left. -/
def swapRetFrm (va : Option ptr) : VFrm := { entryFrm csSwap csSwapB0 va with code := [] }

/-- **The callee's part** (`RunHypF3Callee.swap_callee`): from `@swap`'s entry, with
`%p` a pointer at offset 0 of a logged block of 8 bytes it fits in, 4-aligned, every position is
either not `Bad` or past `@swap`'s code, at its `ret void`, with the log unchanged; the run then goes
on from the step out of that `ret`. -/
def SwapCallee : Prop :=
  ∀ {F : FTab} {va : Option ptr} {cs : List VCaller} {s : FusedS} {log : N → Option LogE}
    {addr : Z} {aid : N} {le : LogE},
    Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) →
    log aid = some le → 0 ≤ addr.toInt → addr.toInt + 8 ≤ 2 ^ 64 →
    inAlloc (addr.toInt - le.base.toInt) 8 le.size.toNat = true →
    (4 ∣ le.align.toNat ∧ (4 : Int) ∣ addr.toInt - le.base.toInt) → (4 : Int) ∣ addr.toInt →
    ∀ {y : VPos}, VStepsN F3_call_structV F ⟨entryFrm csSwap csSwapB0 va, cs, s, log⟩ y →
      ¬ Bad F y ∨ ∃ s' w, VStep F3_call_structV F ⟨swapRetFrm va, cs, s', log⟩ w ∧ VStepsN F3_call_structV F w y

/-- `%p` in `@swap`'s argument frame is the call's argument. -/
theorem callSt_lookup_p (s : FusedS) (dv : dvalue) :
    Maps.lookup pId (locals (callSt s csSwap (Equiv.Sim.Call.callArgs argsP [dv]))) = some dv := by
  obtain ⟨-, -, hai, -⟩ := cs_facts
  simp [callSt, argFrame, Equiv.Sim.Call.callArgs, Equiv.Sim.VInstr.locals, hai]
  rw [Equiv.Sim.RMLaw.lookup_add_eq]

/-- The log entry of an `alloca {i32, i32}, align 4` at `addr`. -/
def leS8 (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2, declAlign st2 [al4]⟩

theorem ss8 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp st2).toNat = 8 := by decide +kernel
theorem hsz (addr : Z) : (leS8 addr).size.toNat = 8 := by simp only [leS8]; decide +kernel
theorem hal_le (addr : Z) : 4 ∣ (leS8 addr).align.toNat := by simp only [leS8]; decide +kernel

/-- **The call of `@swap` from `@main`**: past `call void @swap(ptr %p)`, a position is either not
`Bad` or `@main`'s next position, with `@main`'s locals and log. -/
theorem call_seg_cs (hcallee : SwapCallee) {F : FTab} {fr : VFrm} {md : List (metadata dtyp)}
    {c : code dtyp} {cs : List VCaller} {st : FusedS} {log : N → Option LogE} {addr : Z} {aid : N} {z : VPos}
    (hc : fr.code = callSwap md :: c) (hmd : metadata_range md = none)
    (hp : Maps.lookup pId (locals st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : log aid = some (leS8 addr)) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt ≤ 2 ^ 60)
    (h4 : (4 : Int) ∣ addr.toInt)
    (hs : VStepsN F3_call_structV F ⟨fr, cs, st, log⟩ z) :
    ¬ Bad F z ∨ ∃ st', locals st' = locals st ∧ VStepsN F3_call_structV F ⟨{ fr with code := c }, cs, st', log⟩ z := by
  cases hs with
  | refl => exact .inl (call_not_bad hc)
  | step h hs =>
  obtain ⟨dvs, hv, rfl⟩ := callPin_swap (x := ⟨fr, cs, st, log⟩) hc h.2
  obtain - | ⟨hv1, hv2⟩ := hv
  cases hv2
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pI)) st (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hp
  cases EvalTo.det hev hv1
  rcases hcallee (callSt_lookup_p _ _) hlog h0 (by omega)
    (by rw [hsz]; simp only [leS8, Int.sub_self]; decide +kernel)
    ⟨hal_le addr, by simp only [leS8, Int.sub_self]; exact Int.dvd_zero _⟩
    h4 hs with hb | ⟨s', w, hw, hs⟩
  · exact .inl hb
  obtain ⟨-, -, -, -, -, -, hterm⟩ := cs_facts
  have ht : (swapRetFrm (some (callVa st))).term = ((IVoid 1, TERM_Ret_void), csSwapB0.blk_term.2) := by
    show csSwapB0.blk_term = _
    rw [← hterm]
  obtain ⟨v, s2, s3, fm, rfl, hk⟩ := vstep_retv_inv rfl _ _ ht hw
  have e := (RunsTo.det hk (callPost_void F 1 _ md hmd v _)).2
  subst e
  exact .inr ⟨_, locals_retSt _ _ _, hs⟩

/-- An 8-byte access through `%p` at offset 0 of its `alloca {i32, i32}, align 4` block is not `Bad`. -/
theorem access_p {F : FTab} {x : VPos} {addr : Z} {aid : N}
    (hA : headAccess x = some (st2, accAlign st2 [al4], DTYPE_Base DTYPE_Pointer, pE))
    (hl : Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))))
    (hlog : x.log aid = some (leS8 addr)) (h0 : 0 ≤ addr.toInt) (hhi : addr.toInt ≤ 2 ^ 60) : ¬ Bad F x :=
  access_bad_ok addr aid (leS8 addr) hA hl hlog h0 (by rw [ss8]; omega)
    (by rw [ss8, hsz]; simp only [leS8, Int.sub_self]; decide +kernel)
    (by simp only [leS8, Int.sub_self]; exact ⟨by decide +kernel, Int.dvd_zero _⟩)

/-- `%s0`'s value does not read the locals. -/
theorem opS0_any (l : Vellvm.Semantics.Handlers.Local.local_env) :
    Equiv.Sim.InstrF2.opVal2 l opS0 = Equiv.Sim.InstrF2.opVal2 (RM.empty) opS0 := by
  simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal]

/-- `%s1`'s value reads only `%s0`. -/
theorem opS1_any (l : Vellvm.Semantics.Handlers.Local.local_env) (v : dvalue) (h : Maps.lookup s0I l = some v) :
    Equiv.Sim.InstrF2.opVal2 l opS1 = Equiv.Sim.InstrF2.opVal2 (Maps.add s0I v RM.empty) opS1 := by
  simp only [Equiv.Sim.InstrF2.opVal2, Equiv.Sim.InstrF2.atomVal2, atomVal, h, RMLaw.lookup_add_eq]

/-- Both `insertvalue`s return. -/
def csChk : Option (EOU dvalue) → Bool
  | some (raise_ret v) => isRet (Equiv.Sim.InstrF2.opVal2 (Maps.add s0I v RM.empty) opS1)
  | _ => false

theorem cs_chk : csChk (Equiv.Sim.InstrF2.opVal2 (RM.empty) opS0) = true := by decide +kernel

/-- **`RunHypF3` holds on `call_struct.ll`**, given the callee's part (`SwapCallee`). -/
theorem runHypF3_call_struct_of_callee (hcallee : SwapCallee) : GlueF3.RunHypF3 F3_call_structP := by
  have key : ∀ F x, Reach F3_call_structP F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_F3_call_struct] at hVE hs hpin
    obtain ⟨-, hnm, -, hlen, -, hfind, -⟩ := cs_facts
    obtain ⟨mdA, mdI0, mdI1, mdS, mdC, mdL, mdX1, mdX2, mdT, mdR, mdRt, hcode, hterm, hmdC⟩ := cm_facts
    have hmain : ∀ d ∈ F3_call_structV.m_definitions, dc_name (df_prototype d) = Name (string.ofString "main") → d = csMain := by
      intro d hd hn
      rw [cs_defs] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact absurd hn (by decide +kernel)
      · rfl
    have hP : 2 + F3_call_structV.m_definitions.length + F3_call_structV.m_declarations.length +
        F3_call_structV.m_globals.length = 4 := by rw [cs_defs, cs_decls, cs_globals]; rfl
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := mainN_entry hmain hP hfind hlen hVE hpin hpa
    -- the alloca
    have hAl := alloca_al st2 4 s.1 rfl
    generalize haddr : next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h84 : addr.toInt ≤ 84 := by
      have := Equiv.Ops.EntryBound.nextKey_le s.1.state_memory_stack.Memory_stack_memory 5 4 (by decide)
        (by intro k h; have := hkeys k h; push_cast at this ⊢; omega)
      have h4 : (4 : N).toNat = 4 := rfl
      rw [h4, haddr] at this; push_cast at this; omega
    have hdvd : (4:Int) ∣ addr.toInt := haddr ▸ nk_dvd4 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes st2))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca st2 [al4]), mdA) va) s () s1 :=
      fun va => alloca_step F pId st2 [al4] mdA va rfl s σ1 pv hAl
    have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
    have hc0 : (entryFrm csMain csMainB0 (some va)).code = ((IId pId, INSTR_Alloca st2 [al4]), mdA) ::
      [((IId s0I, INSTR_Op opS0), mdI0),
      ((IId s1I, INSTR_Op opS1), mdI1),
      ((IVoid 0, INSTR_Store (st2, EXP_Ident (ID_Local s1I)) (RunHypF3CallPinExamples.ptrT, pE) [al4]), mdS),
      callSwap mdC,
      ((IId qI, INSTR_Load st2 (RunHypF3CallPinExamples.ptrT, pE) [al4]), mdL),
      ((IId aI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local qI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)])), mdX1),
      ((IId bbI, INSTR_Op (OP_ExtractValue (st2, EXP_Ident (ID_Local qI)) [Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)])), mdX2),
      ((IId tI, INSTR_Op (OP_IBinop (ibinop.Mul false false) i32 (EXP_Ident (ID_Local aI)) (cI (Decimal.Nil.D0.D1)))), mdT),
      ((IId rI, INSTR_Op (OP_IBinop (ibinop.Add false false) i32 (EXP_Ident (ID_Local tI)) (EXP_Ident (ID_Local bbI)))), mdR)] := hcode
    -- position 0: the alloca
    cases hs with
    | refl =>
      refine Equiv.Whole.RunHypF3Pairs.alloca_ok hc0 rfl ?_
      have ha : nextAddr s.1 4 ≤ 84 := by
        unfold nextAddr; rw [show N.ofNat 4 = (4 : N) from rfl, haddr]; exact h84
      rw [ss8, show (declAlign st2 [al4]).toNat = 4 by decide +kernel]
      show AllocOk (vlive s.1) 8 4 (nextAddr s.1 4)
      unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h1 hs =>
    obtain ⟨s1', log1, rfl, hr1, hl1⟩ := vstep_instr_inv hc0 rfl h1.1
    cases (RunsTo.det hr1 (hrunA _)).2
    have hlog1 : log1 aid = some (leS8 addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl1
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leS8]
    have hal4 : ∀ (b : Z) msg, (4:Int) ∣ b.toInt →
        Vellvm.Semantics.Attributes.assert_alignment (DVALUE_Base (DVALUE_Pointer (b, some [aid]))) [al4] msg = raise_ret () :=
      fun b msg h => halK b _ _ 4 rfl (by simpa using h) msg
    -- position 1: `%s0 = insertvalue undef`
    have hchk := cs_chk
    rw [← opS0_any (locals s1)] at hchk
    generalize ho0 : Equiv.Sim.InstrF2.opVal2 (locals s1) opS0 = o0 at hchk
    obtain _ | (_ | _ | _ | v0) := o0 <;> simp only [csChk, Bool.false_eq_true] at hchk
    have hv0 := ho0
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h2 hs =>
    obtain ⟨s2', log2, rfl, hr2, hl2⟩ := vstep_instr_inv rfl rfl h2.1
    cases (RunsTo.det hr2 (op2_run F s0I opS0 mdI0 (some va) s1 v0 hv0)).2
    have hlog2 : log2 = _ := hl2
    subst hlog2
    generalize hs2 : withLocals s1 (Maps.add s0I v0 (locals s1)) = s2 at hs
    have hl0 : Maps.lookup s0I (locals s2) = some v0 := by
      rw [← hs2]; exact RMLaw.lookup_add_eq _ _ _
    have hp2 : Maps.lookup pId (locals s2) = some pv := by
      rw [← hs2, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hlp
    -- position 2: `%s1 = insertvalue %s0`
    obtain ⟨v1, hv1⟩ : ∃ v, Equiv.Sim.InstrF2.opVal2 (locals s2) opS1 = some (raise_ret v) := by
      rw [opS1_any _ _ hl0]; exact of_isRet hchk
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h3 hs =>
    obtain ⟨s3', log3, rfl, hr3, hl3⟩ := vstep_instr_inv rfl rfl h3.1
    cases (RunsTo.det hr3 (op2_run F s1I opS1 mdI1 (some va) s2 v1 hv1)).2
    have hlog3 : log3 = _ := hl3
    subst hlog3
    generalize hs3 : withLocals s2 (Maps.add s1I v1 (locals s2)) = s3 at hs
    have hl1' : Maps.lookup s1I (locals s3) = some v1 := by
      rw [← hs3]; exact RMLaw.lookup_add_eq _ _ _
    have hp3 : Maps.lookup pId (locals s3) = some pv := by
      rw [← hs3, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp2
    -- position 3: the struct store
    cases hs with
    | refl => exact access_p rfl hp3 hlog1 (by omega) (by omega)
    | step h4 hs =>
    obtain ⟨s4, log4, rfl, hr4, hl4⟩ := vstep_instr_inv rfl rfl h4.1
    have hlog4 : log4 = _ := hl4
    subst hlog4
    have hw : Equiv.Sim.AtomF3.atomValT3 (locals s3) (some st2) (EXP_Ident (ID_Local s1I)) = some v1 := hl1'
    obtain ⟨-, hs4⟩ := store_inv hw (e := pE) hp3 (hal4 addr _ hdvd) hr4
    have hp4 : Maps.lookup pId (locals s4) = some pv := by rw [hs4]; exact hp3
    -- positions 4..: the call of `@swap`
    rcases call_seg_cs hcallee rfl hmdC hp4 hlog1 (by omega) (by omega) hdvd hs with hb | ⟨st5, hl5, hs⟩
    · exact hb
    rw [← hl5] at hp4
    -- the struct load
    cases hs with
    | refl => exact access_p rfl hp4 hlog1 (by omega) (by omega)
    | step h5 hs =>
    obtain ⟨s6, log6, rfl, -, -⟩ := vstep_instr_inv rfl rfl h5.1
    -- two extractvalues, the mul, the add
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h6 hs =>
    obtain ⟨s7, log7, rfl, -, -⟩ := vstep_instr_inv rfl rfl h6.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h7 hs =>
    obtain ⟨s8, log8, rfl, -, -⟩ := vstep_instr_inv rfl rfl h7.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h8 hs =>
    obtain ⟨s9, log9, rfl, -, -⟩ := vstep_instr_inv rfl rfl h8.1
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h9 hs =>
    obtain ⟨s10, log10, rfl, -, -⟩ := vstep_instr_inv rfl rfl h9.1
    -- the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h10 _ => exact absurd h10.1 (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3CallStruct

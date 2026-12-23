import Equiv.Whole.PrefixLockRetResume
import Equiv.Whole.PrefixLockCallLegExamples
import Equiv.Whole.VNormRunnerExamples
import Equiv.Whole.ExamplesRunF1Recurse

/-!
# Rule 6 for `RetResumeN5` at `recurse.ll`

One closed instance of `PrefixLockRetLeg.RetResumeN5`'s
conclusion at `recurse.ll`'s return from `@f` into `@main` (rule 6).

* `recurse_ret_main` (**instance**): at the oracle-free run of `recurse.ll` (built from
  `recurse_reach4_lk_main0 FVM.Orc.zero`) there are `F` and a
  `Reach4 recurseP F` position `x` with **one caller** `c` (`@main`'s frame after
  `%r = call i32 @f(i32 1000)`, the frame `PrefixLockCallLegExamples.recurse_leg_call` pushes), empty
  code at `@f`'s `ret`, whose terminator returns `i32 1000` in `s2` with frame `fm`, and whose
  caller continuation runs to some `s3`. Every antecedent of `RetResumeN5` at `x` therefore holds
  except `CallerSim`, which holds at `c' := c` (`recurse_ret_pos`). The conclusion: every `c'` with
  `CallerSim F c c'` whose continuation runs from the same return state ends in `s3`.
  Proof: `recurse_ret_pos` builds `x` by real `VStep4`s from `@main`'s entry
  (`PrefixLockCallLegExamples.recurse_reach4_lk_main0`): the `VStep.call` of `@f(1000)` (`real_prem`,
  `noLibHead_call_def`), then `f_run`, which runs `@f(n)` by induction on `n` (each level: `icmp`,
  `br`, then either `ret` at `n = 0` or a nested `VStep.call`, the inner run and `callWrite`), and
  stops at the outermost `ret`. `CallerSim F c c` holds with the block site `mb0`, `pre = []`
  (`nwalkOneCall_call_instr`). `s3` is `callWrite %r 1000` (`VRun_call_post`), and the ∀-clause is
  `PrefixLockRetResume.retResumeN5` at `Setting recurseP recurseM "recurse.ll"`.
* `recurse_ret_main_mut` (**mutation**): at that `x`, there is a caller `c'` with `c`'s frame and
  state whose continuation runs to a state `s3'` different from `s3`, so `CallerSim F c c'` fails for
  it: frame-and-state equality does not imply `CallerSim`, and the premise is not vacuous at this
  return. The statement leaves `c'.kV` existential and states only `s3 ≠ s3'`; the proof's witness
  is a continuation that binds `%r := i32 0` (so `s3` and `s3'` differ at `%r`, `1000` against `0`),
  and `¬ CallerSim` follows from `retResumeN5`.

This file closes every proof. Both theorems use
only the 3 standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Equiv.Whole.PrefixLockRetResumeExamples

/-! ## The run: `@main` calls `@f(1000)`, `@f` recurses down and returns `1000` -/

section Run
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Equiv.Sim Equiv.Sim.VInstr Vellvm.Syntax.RawIdMaps
open Equiv.Whole.ExamplesRunF1 Equiv.Whole.ExamplesRunF1Recurse
open Equiv.Whole.RunHypF3 (FTab VPos VCaller VFrm RunsTo VStep entryFrm LogE)
open Equiv.Whole.GlueF4 (VStep4 VSteps4 Reach4 NoLibHead)
open Equiv.Sim.Call (callPost callWrite)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSimpArgs false

abbrev rV := Equiv.Whole.ExamplesRunF1.recurseV

theorem rV_eq : Equiv.Corr.Examples.recurseV = rV := rfl

theorem noLib {x : VPos} (h : ∀ i c, x.top.code = i :: c → Equiv.Whole.GlueF4.libIntr? i = none) :
    NoLibHead rV x := fun i c hc => ⟨h i c hc, Equiv.Whole.GlueF4.libIO?_nil rfl i⟩

theorem noLib_nil {x : VPos} (h : x.top.code = []) : NoLibHead rV x :=
  noLib fun i c hc => by rw [h] at hc; cases hc

def fEntry (s : FusedS) (n : Nat) (cs : List VCaller) (log : N → Option LogE) : VPos :=
  ⟨entryFrm fDf b0 (some (callVa s)), cs, cS s n, log⟩

/-- `@f`'s entry: `icmp`, then `br` to `tgt`. -/
theorem f_head (F : FTab) (s : FusedS) (n : Nat) (cs : List VCaller) (log : N → Option LogE)
    (tgt : block_id) (b : block dtyp)
    (ht : (if Vellvm.Semantics.VellvmIntegers.equ (Equiv.Bridge.Int.ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) n == 0))) Vellvm.Semantics.VellvmIntegers.one
        then Name (string% "z") else Name (string% "s")) = tgt)
    (hb : RM.find tgt (ocfg_map (blks (df_instrs fDf))) = some b) (hph : b.blk_phis = []) :
    VSteps4 rV F (fEntry s n cs log)
      ⟨⟨ocfg_map (blks (df_instrs fDf)), some (callVa s), tgt, b.blk_code, b.blk_term⟩, cs,
        withLocals (cSt s n) (addAll (locals (cSt s n)) []), log⟩ := by
  obtain ⟨_, -, md, md', hc, hterm⟩ := b0_facts
  refine .step ⟨.inl ⟨VStep.instr (entryFrm fDf b0 (some (callVa s))) _ [] cs (cS s n) (cSt s n) log log
    (by show b0.blk_code = _; rw [hc]) rfl
    (fun r _ k => VRun_instr_op r _ _ md _ k _ _ (icmp0 _ _ (lk_n s n))) rfl,
    noLib (by intro i c h; have h' : b0.blk_code = i :: c := h; rw [hc] at h'; injection h' with h1; subst h1; rfl)⟩, rfl⟩ ?_
  refine .step ⟨.inl ⟨VStep.jump _ cs (cSt s n) (cSt s n) _ log tgt b rfl ?_ hb ?_, noLib_nil rfl⟩, rfl⟩ (.refl _)
  · intro T O r _ k
    show TauTo (r.run (ITree.bind (denote_terminator b0.blk_term) k) _) _
    rw [hterm, ← ht]
    exact VRun_term_br _ _ _ _ _ _ md' k _ (Equiv.Bridge.Int.ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) n == 0)))
      (by simp only [atomVal, cSt, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)
  · intro T O r _ k
    exact VRun_phis _ _ _ _ _ [] (by rw [hph]; rfl)

theorem rdefs_mem : fDf ∈ rV.m_definitions := by show fDf ∈ recurseV.m_definitions; rw [rdefs]; simp

theorem hni_f : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
    (.EXP_Ident (.ID_Global (Name (string% "f"))) : exp dtyp) = none := by decide +kernel

/-- **`@f(n)` in F4's machine**: from the callee entry, `VSteps4` reach `@f`'s `ret` at the same
callers, returning `i32 n` with `@f`'s memory frame on top of the caller's. -/
theorem f_run (F : FTab) (fv : dvalue) (hf : lookup_defn fv F = some (denote_function fDf)) :
    ∀ n : Nat, n < 2 ^ 32 → ∀ (s : FusedS) (cs : List VCaller) (log : N → Option LogE),
      Maps.lookup (Name (string% "f")) (globals s) = some fv →
      ∃ (y : VPos) (s2 : FusedS) (fm : Frame), VSteps4 rV F (fEntry s n cs log) y ∧ y.callers = cs ∧
        y.log = log ∧
        y.top.code = [] ∧ RunsTo F (denote_terminator y.top.term) y.st (.inr (vi (BitVec.ofNat _ n))) s2 ∧
        s2.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc s.1.state_memory_stack.Memory_stack_frame_stack fm ∧ globals s2 = globals s := by
  intro n
  induction n with
  | zero =>
    intro _ s cs log _
    obtain ⟨-, hph, hc, md', ht⟩ := bz_facts
    have hz : (if Vellvm.Semantics.VellvmIntegers.equ (Equiv.Bridge.Int.ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) 0 == 0))) Vellvm.Semantics.VellvmIntegers.one
        then Name (string% "z") else Name (string% "s")) = Name (string% "z") := by
      have : (BitVec.ofNat (positive.toNat 32) 0 == 0) = true := by decide +kernel
      rw [this, equ_t]; rfl
    refine ⟨_, withLocals (cSt s 0) (addAll (locals (cSt s 0)) []), initial_frame, f_head F s 0 cs log _ bz hz find_bz hph, rfl, rfl, hc, ?_, rfl, rfl⟩
    intro T O r _ k
    show TauTo (r.run (ITree.bind (denote_terminator bz.blk_term) k) _) _
    rw [ht]
    exact VRun_term_ret _ _ _ _ _ k _ _ (lit0 _)
  | succ n ih =>
    intro hn s cs log hfv
    have hn' : n + 1 < 2 ^ positive.toNat 32 := by rw [w32]; exact hn
    obtain ⟨-, hph, md1, md2, md3, md', hmd, hc, ht⟩ := bs_facts
    have hs : (if Vellvm.Semantics.VellvmIntegers.equ (Equiv.Bridge.Int.ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) (n + 1) == 0))) Vellvm.Semantics.VellvmIntegers.one
        then Name (string% "z") else Name (string% "s")) = Name (string% "s") := by
      rw [bv_ne0 _ _ hn', equ_f]; rfl
    have h1 := f_head F s (n + 1) cs log _ bs hs find_bs hph
    let fr : VFrm := ⟨ocfg_map (blks (df_instrs fDf)), some (callVa s), Name (string% "s"), bs.blk_code, bs.blk_term⟩
    let u : FusedS := withLocals (cSt s (n + 1)) (addAll (locals (cSt s (n + 1))) [])
    let u1 : FusedS := withLocals u (Maps.add (Name (string% "m")) (vi (BitVec.ofNat _ n)) (locals u))
    have hu1 : Maps.lookup (Name (string% "f")) (globals u1) = some fv := hfv
    -- `%m = sub %n, 1`
    have st2 : VStep4 rV F ⟨fr, cs, u, log⟩ ⟨{ fr with code := bs.blk_code.tail }, cs, u1, log⟩ := by
      refine ⟨.inl ⟨VStep.instr fr ((IId (Name (string% "m")), INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md1) _ cs u u1 log log (by show bs.blk_code = _; rw [hc]; rfl) rfl ?_ rfl, ?_⟩, rfl⟩
      · intro T O r _ k
        refine VRun_instr_op r _ _ md1 _ k _ _ ?_
        have := sub1 (locals u) (BitVec.ofNat _ (n + 1)) ?_
        · rw [bv_pred _ _] at this; exact this
        · show Maps.lookup _ (Maps.add _ _ _) = _
          rw [RMLaw.lookup_add_ne _ _ ne_cn]; exact lk_n s (n + 1)
      · exact noLib (by
          intro i c h; have h' : bs.blk_code = i :: c := h; rw [hc] at h'; injection h' with h1; subst h1; rfl)
    -- `%r = call @f(%m)`
    let kV := callPost (IId (Name (string% "r"))) i32 [] md2
    let cr : VCaller := ⟨{ fr with code := [((IId (Name (string% "r1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md3)] }, kV, u1⟩
    have hcode3 : ({ fr with code := bs.blk_code.tail } : VFrm).code =
        ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f"))))
          [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "m")))), [])] [] []), md2) :: cr.frm.code := by
      show bs.blk_code.tail = _; rw [hc]; rfl
    have st3 : VStep4 rV F ⟨{ fr with code := bs.blk_code.tail }, cs, u1, log⟩ (fEntry u1 n (cr :: cs) log) := by
      refine ⟨.inl ⟨VStep.call _ _ _ cs u1 u1 log i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ n))] kV fDf b0 hcode3 rfl ?_ hf rdefs_mem hu1 find_b0, ?_⟩, rfl⟩
      · intro T O r _ k
        refine Equiv.Sim.Call.VRun_call_to_event r _ i32 (string% "f") _ [] md2 _ hint_f rfl rfl k u1 [vi (BitVec.ofNat _ n)] fv ?_ hu1
        have : atomVal (locals u1) (some i32) (EXP_Ident (ID_Local (Name (string% "m")))) = some (vi (BitVec.ofNat _ n)) := by
          simp only [atomVal, u1, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
        simp only [List.mapM_cons, List.mapM_nil, this]; rfl
      · exact noLib fun i c h => by rw [hcode3] at h; injection h with h1; subst h1; exact hni_f
    obtain ⟨y, s2, fm, hy, hyc, hyl, hyk, hyr, hyf, hyg⟩ := ih (by omega) u1 (cr :: cs) log hu1
    -- the return into `cr`, then `%r1 = add %r, 1`
    let s3 := callWrite (IId (Name (string% "r"))) (vi (BitVec.ofNat _ n)) (retSt u1 s2 fm)
    let s4 := withLocals s3 (Maps.add (Name (string% "r1")) (vi (BitVec.ofNat _ (n + 1))) (locals s3))
    have hyg' : y.st.2.2 = u1.2.2 := hy.genv_eq
    have hk : RunsTo F (cr.kV (.inr (vi (BitVec.ofNat _ n)))) (retSt cr.st s2 fm) () s3 := by
      intro T O r _ k
      exact Equiv.Sim.Call.VRun_call_post r (IId (Name (string% "r"))) i32 [] md2 rfl rfl hmd k (retSt u1 s2 fm) (vi (BitVec.ofNat _ n))
    have st4 : VStep4 rV F y ⟨cr.frm, cs, s3, log⟩ := by
      obtain ⟨yf, ycs, yst, ylog⟩ := y
      simp only at hyc hyl hyk hyr hyg'
      subst hyc hyl
      refine ⟨.inl ⟨VStep.ret yf cr cs yst s2 s3 ylog (vi (BitVec.ofNat _ n)) fm hyk hyr hyf hk, noLib_nil hyk⟩, ?_⟩
      show s2.2.2 = yst.2.2
      rw [hyg']; exact hyg
    have st5 : VStep4 rV F ⟨cr.frm, cs, s3, log⟩ ⟨{ cr.frm with code := [] }, cs, s4, log⟩ := by
      refine ⟨.inl ⟨VStep.instr cr.frm _ [] cs s3 s4 log log rfl rfl ?_ rfl, ?_⟩, rfl⟩
      · intro T O r _ k
        refine VRun_instr_op r _ _ md3 _ k _ _ ?_
        have := add1 (locals s3) (BitVec.ofNat _ n) ?_
        · rw [bv_succ] at this; exact this
        · show Maps.lookup _ (Maps.add _ _ _) = _
          exact RMLaw.lookup_add_eq _ _ _
      · exact noLib fun i c h => by injection h with h1; subst h1; rfl
    have hrun : VSteps4 rV F (fEntry s (n + 1) cs log) ⟨{ cr.frm with code := [] }, cs, s4, log⟩ :=
      h1.trans (.step st2 (.step st3 (hy.trans (.step st4 (.step st5 (.refl _))))))
    refine ⟨⟨{ cr.frm with code := [] }, cs, s4, log⟩, s4, initial_frame, hrun, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro T O r _ k
      show TauTo (r.run (ITree.bind (denote_terminator bs.blk_term) k) _) _
      rw [ht]
      exact VRun_term_ret _ _ _ _ _ k _ _ (by simp only [atomVal, s4, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)
    · rfl
    · show s2.2.2 = s.2.2
      exact hyg

open Equiv.Whole.UBFreePrefixLockProofF4 (CallerSim)
abbrev rP := Equiv.Corr.FragmentExamples.recurseP
theorem lowerP : Equiv.Corr.lower rP = rV := Equiv.Corr.FragmentExamples.lower_recurse

/-- `@main`'s code: the call, then `%t = and %r, 255`. -/
theorem mb0_code : mb0.blk_code =
    ((IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f"))))
        [((i32, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] []),
      (mb0.blk_code[0]!).2) ::
    [((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))),
        (mb0.blk_code[1]!).2)] := rfl

theorem md0_range : metadata_range (mb0.blk_code[0]!).2 = none := by
  obtain ⟨-, -, -, md1, md2, md', hmd, hc, -⟩ := mfacts
  rw [hc]; exact hmd

/-- The position: `@f`'s outermost `ret`, one caller (`@main` after its call). -/
theorem recurse_ret_pos : ∃ (F : FTab) (x : VPos) (c : VCaller) (s2 : FusedS) (fm : Frame),
    Reach4 rP F x ∧ x.callers = [c] ∧ x.top.code = [] ∧
    c.frm.code = [((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))),
        (mb0.blk_code[1]!).2)] ∧
    c.kV = callPost (IId (Name (string% "r"))) i32 [] (mb0.blk_code[0]!).2 ∧
    RunsTo F (denote_terminator x.top.term) x.st (.inr (vi (BitVec.ofNat _ 1000))) s2 ∧
    s2.1.state_memory_stack.Memory_stack_frame_stack =
      .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
    CallerSim F c c := by
  obtain ⟨F, s0, σ2, va, hR4, -⟩ := Equiv.Whole.PrefixLockCallLegExamples.recurse_reach4_lk_main0 FVM.Orc.zero
  have hb0 : RM.find (init (df_instrs Equiv.Whole.PrefixLockLkExamples.mainDef))
      (ocfg_map (blks (df_instrs Equiv.Whole.PrefixLockLkExamples.mainDef))) = some mb0 := by
    rw [Equiv.Whole.PrefixLockLkPostCall.mainDef_eq, mfacts.1]
    exact mfacts.2.1
  obtain ⟨fv0, a, s0', x0', -, he, hs, -, hFT, -, -⟩ := hR4.pin
  have hg : (Equiv.Whole.GlueF3.mainPos0 Equiv.Whole.PrefixLockLkExamples.mainDef mb0 s0 σ2 va).st.2.2 = s0'.2.2 :=
    hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
  rw [lowerP] at hFT
  obtain ⟨fv, hfind, hf⟩ := hFT.2 fDf rdefs_mem
  let x0 := Equiv.Whole.GlueF3.mainPos0 Equiv.Whole.PrefixLockLkExamples.mainDef mb0 s0 σ2 va
  have hfv : Maps.lookup (Name (string% "f")) (globals x0.st) = some fv := by
    show RM.find _ x0.st.2.2 = _
    rw [hg]; exact hfind
  let md := (mb0.blk_code[0]!).2
  let cfr : VFrm := { x0.top with code := [((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))),
        (mb0.blk_code[1]!).2)] }
  let c : VCaller := ⟨cfr, callPost (IId (Name (string% "r"))) i32 [] md, x0.st⟩
  have hprem : Equiv.Whole.VNormRunner.CallPrem F (denote_instr (Equiv.Whole.VNormRunnerExamples.mainCall, md) x0.top.va)
      x0.st i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ 1000))] c.kV x0.st :=
    Equiv.Whole.VNormRunnerExamples.real_prem F _ md _ x0.st [vi (BitVec.ofNat _ 1000)] fv rfl
      (by simp only [List.mapM_cons, List.mapM_nil, lit1000]; rfl) hfv
  have st1 : VStep4 rV F x0 (fEntry x0.st 1000 [c] (fun _ => none)) := by
    refine ⟨.inl ⟨VStep.call x0.top (Equiv.Whole.VNormRunnerExamples.mainCall, md) _ [] x0.st x0.st _ i32 CC_Ccc fv
      [(i32, vi (BitVec.ofNat _ 1000))] c.kV fDf b0 (by show mb0.blk_code = _; exact mb0_code) rfl
      (fun r h k => hprem r h k) hf rdefs_mem hfv find_b0, ?_⟩, rfl⟩
    exact Equiv.Whole.RelF4.noLibHead_call_def (q := rV) (fr := false)
      Equiv.Whole.PrefixLockLkPostCall.inF4D_recurse (x := x0) (by show mb0.blk_code = _; exact mb0_code) hni_f
      (by decide +kernel)
  obtain ⟨y, s2, fm, hy, hyc, -, hyk, hyr, hyf, -⟩ := f_run F fv hf 1000 (by decide) x0.st [c] (fun _ => none) hfv
  have hR : Reach4 rP F y := hR4.steps (by rw [lowerP]; exact .step st1 hy)
  refine ⟨F, y, c, s2, fm, hR, hyc, hyk, rfl, rfl, hyr, hyf, rfl, rfl, mb0, [], _, i32, CC_Ccc, fv,
    [(i32, vi (BitVec.ofNat _ 1000))], hb0, mb0_code, hprem, hprem, ?_⟩
  exact Equiv.Whole.VNormRunner.nwalkOneCall_call_instr F Equiv.Whole.VNormRunnerExamples.ok_main md _ _

theorem post_runsTo (F : FTab) (w : dvalue) (s : FusedS) :
    RunsTo F (callPost (IId (Name (string% "r"))) i32 [] (mb0.blk_code[0]!).2 (.inr w)) s ()
      (callWrite (IId (Name (string% "r"))) w s) :=
  fun r _ k => Equiv.Sim.Call.VRun_call_post r _ i32 [] _ rfl rfl md0_range k s w

theorem hsetting : Equiv.Whole.UBFreeF4.Setting rP Equiv.Corr.Examples.recurseM "recurse.ll" :=
  ⟨Equiv.Whole.FnF4Examples.inF4_recurse, Equiv.Whole.FnF4Examples.scalarParams_recurse,
    Equiv.Corr.FragmentExamples.corrP_recurse, Equiv.Whole.ExamplesRunF1.fileOk_recurse,
    Equiv.Whole.GlueF3.argcFileOk_of_main0 (f := 1) (fn := Equiv.Whole.PrefixLockLkExamples.mainFn) _
      (by decide +kernel) Equiv.Whole.PrefixLockLkExamples.mainFn_get (by decide +kernel)⟩

/-- `recurse_ret_main`, proved over `rP`. -/
theorem recurse_ret_main_aux :
    ∃ (F : FTab) (x : VPos) (c : VCaller) (v : dvalue) (s2 s3 : FusedS) (fm : Frame),
      Reach4 rP F x ∧ x.callers = [c] ∧ x.top.code = [] ∧
      c.frm.code = [((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))),
        (Equiv.Whole.ExamplesRunF1Recurse.mb0.blk_code[1]!).2)] ∧
      v = Equiv.Whole.ExamplesRunF1Recurse.vi (BitVec.ofNat _ 1000) ∧
      RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      CallerSim F c c ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 ∧
      ∀ (c' : VCaller) (s3' : FusedS), CallerSim F c c' →
        RunsTo F (c'.kV (.inr v)) (retSt c.st s2 fm) () s3' → s3 = s3' := by
  obtain ⟨F, x, c, s2, fm, hx, hc, hxt, hcf, hck, hr, hfm, hsim⟩ := recurse_ret_pos
  have h3 : RunsTo F (c.kV (.inr (vi (BitVec.ofNat _ 1000)))) (retSt c.st s2 fm) ()
      (callWrite (IId (Name (string% "r"))) (vi (BitVec.ofNat _ 1000)) (retSt c.st s2 fm)) := by
    rw [hck]; exact post_runsTo F _ _
  refine ⟨F, x, c, _, s2, _, fm, hx, hc, hxt, hcf, rfl, hr, hfm, hsim, h3, ?_⟩
  intro c' s3' hsim' h3'
  exact Equiv.Whole.PrefixLockRetResume.retResumeN5 hsetting F x c c' [] _ s2 _ s3' fm hx hc hxt hr hfm
    hsim' h3 h3'

theorem vi1000_ne_vi0 : vi (BitVec.ofNat _ 1000) ≠ vi (BitVec.ofNat _ 0) := by
  intro h; injection h with h; injection h with _ h
  exact absurd h (by decide +kernel)

/-- `recurse_ret_main_mut`, proved over `rP`. -/
theorem recurse_ret_main_mut_aux :
    ∃ (F : FTab) (x : VPos) (c c' : VCaller) (v : dvalue) (s2 s3 s3' : FusedS) (fm : Frame),
      Reach4 rP F x ∧ x.callers = [c] ∧ x.top.code = [] ∧
      RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      c'.frm = c.frm ∧ c'.st = c.st ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 ∧
      RunsTo F (c'.kV (.inr v)) (retSt c.st s2 fm) () s3' ∧
      s3 ≠ s3' ∧ ¬ CallerSim F c c' := by
  obtain ⟨F, x, c, s2, fm, hx, hc, hxt, -, hck, hr, hfm, -⟩ := recurse_ret_pos
  let r := Name (string% "r")
  have h3 : RunsTo F (c.kV (.inr (vi (BitVec.ofNat _ 1000)))) (retSt c.st s2 fm) ()
      (callWrite (IId r) (vi (BitVec.ofNat _ 1000)) (retSt c.st s2 fm)) := by
    rw [hck]; exact post_runsTo F _ _
  let c' : VCaller := ⟨c.frm, fun _ => callPost (IId r) i32 [] (mb0.blk_code[0]!).2
    (.inr (vi (BitVec.ofNat _ 0))), c.st⟩
  have h3' : RunsTo F (c'.kV (.inr (vi (BitVec.ofNat _ 1000)))) (retSt c.st s2 fm) ()
      (callWrite (IId r) (vi (BitVec.ofNat _ 0)) (retSt c.st s2 fm)) :=
    post_runsTo F _ _
  have hne : callWrite (IId r) (vi (BitVec.ofNat _ 1000)) (retSt c.st s2 fm) ≠
      callWrite (IId r) (vi (BitVec.ofNat _ 0)) (retSt c.st s2 fm) := by
    intro he
    have := congrArg (fun s => Maps.lookup r (locals s)) he
    simp only [callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at this
    exact vi1000_ne_vi0 (Option.some.inj this)
  exact ⟨F, x, c, c', _, s2, _, _, fm, hx, hc, hxt, hr, hfm, rfl, rfl, h3, h3', hne,
    fun hs => hne (Equiv.Whole.PrefixLockRetResume.retResumeN5 hsetting F x c c' [] _ s2 _ _ fm hx hc hxt
      hr hfm hs h3 h3')⟩

end Run

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VCaller RunsTo)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.UBFreePrefixLockProofF4 (CallerSim)
open Equiv.Corr.FragmentExamples (recurseP)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`RetResumeN5` at `recurse.ll`'s return from `@f` into `@main`** (module docstring). -/
theorem recurse_ret_main :
    ∃ (F : FTab) (x : VPos) (c : VCaller) (v : dvalue) (s2 s3 : FusedS) (fm : Frame),
      Reach4 recurseP F x ∧ x.callers = [c] ∧ x.top.code = [] ∧
      c.frm.code = [((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))),
        (Equiv.Whole.ExamplesRunF1Recurse.mb0.blk_code[1]!).2)] ∧
      v = Equiv.Whole.ExamplesRunF1Recurse.vi (BitVec.ofNat _ 1000) ∧
      RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      CallerSim F c c ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 ∧
      ∀ (c' : VCaller) (s3' : FusedS), CallerSim F c c' →
        RunsTo F (c'.kV (.inr v)) (retSt c.st s2 fm) () s3' → s3 = s3' :=
  recurse_ret_main_aux

/-- **Mutation**: at the instance's return, some caller `c'` with `c`'s frame and call-time state
ends in a different state, and is not `CallerSim` to `c`. The statement leaves `c'.kV` existential;
the proof's witness is a continuation that binds `%r` to `i32 0`. -/
theorem recurse_ret_main_mut :
    ∃ (F : FTab) (x : VPos) (c c' : VCaller) (v : dvalue) (s2 s3 s3' : FusedS) (fm : Frame),
      Reach4 recurseP F x ∧ x.callers = [c] ∧ x.top.code = [] ∧
      RunsTo F (denote_terminator x.top.term) x.st (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      c'.frm = c.frm ∧ c'.st = c.st ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 ∧
      RunsTo F (c'.kV (.inr v)) (retSt c.st s2 fm) () s3' ∧
      s3 ≠ s3' ∧ ¬ CallerSim F c c' :=
  recurse_ret_main_mut_aux

end Equiv.Whole.PrefixLockRetResumeExamples

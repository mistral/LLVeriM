import Equiv.Whole.ExamplesRunF1
import Equiv.Sim.Call
import Equiv.Sim.VMainF1

/-!
# `recurse.ll`: Vellvm's observation, by induction on `@f`

`recurse.ll` (`stage0/fidelity`) defines `@f(n) = n == 0 ? 0 : f(n - 1) + 1` and `@main` returns
`f(1000) & 255 = 232`. Vellvm's run (65,094 steps) is outside `vstep`'s budget, so
`ExamplesRunF1.agree_recurse` takes the observation as a hypothesis `hV`. This file proves it:

- `call_f`: for every `n < 2^32` and every state whose global `@f` is the function's address, the
  call `@f(i32 n)` returns `i32 n` (`CallSpec`, `VRun_call`), by induction on `n`: `body0` for
  `n = 0` (entry block, then `%z` returns 0), `bodyS` for `n + 1` (entry block, then `%s` computes
  `n`, calls `@f(n)` by the induction hypothesis, adds 1 and returns).
- `obs_recurse`: `ObsV (runV recurseP) recurseObs`, from `interpreter_main_entry_F1` (`@main`'s
  entry with the interpreter's function table), `@main`'s varargs block (`va_ok`), `call_f 1000` and
  `and 1000, 255 = 232`.
- `agree_recurse'`: `agree_recurse` without `hV`.

-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.RawIdMaps Vellvm.Syntax.ModuleRefs
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.ExamplesRunF1
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ExamplesRunF1Recurse

def fDf : definition dtyp (cfg dtyp) := recurseV.m_definitions[0]!
def mDf : definition dtyp (cfg dtyp) := recurseV.m_definitions[1]!

set_option maxRecDepth 10000
theorem rdefs : recurseV.m_definitions = [fDf, mDf] := by unfold fDf mDf recurseV; rfl
theorem fargs : df_args fDf = [Name (string% "n")] := rfl
theorem fstr : string.ofString "n" = string% "n" := by simp only [vstr]
open Equiv.Bridge.Int (toBV ofBV)
abbrev vi (b : BitVec (positive.toNat 32)) : dvalue := DVALUE_Base (DVALUE_I 32 (Equiv.Bridge.Int.ofBV 32 b))

theorem lit0 (l : Vellvm.Semantics.Handlers.local_env) : atomVal l (some (DTYPE_Base (DTYPE_I 32))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))) = some (vi 0) := by
  rfl
theorem lit1 (l : Vellvm.Semantics.Handlers.local_env) : atomVal l (some (DTYPE_Base (DTYPE_I 32))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))) = some (vi 1) := by
  rfl

open Equiv.Ops in
theorem sub1 (l : Vellvm.Semantics.Handlers.local_env) (b : BitVec (positive.toNat 32))
    (hl : Maps.lookup (Name (string% "n")) l = some (vi b)) :
    opVal l (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "n"))))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))) = some (Vellvm.Semantics.EOU.raise_ret (vi (b - 1))) := by
  have hE := Equiv.Ops.eval_int_op_arith .sub false false 32 (ofBV 32 b) (ofBV 32 1)
  rw [Equiv.Bridge.Int.toBV_ofBV, Equiv.Bridge.Int.toBV_ofBV] at hE
  have hb : (Equiv.Ops.ArithOp.sub.lop.evalBits (Equiv.Ops.arithFlags false false) b 1) = .val (b - 1) := rfl
  rw [hb] at hE
  change eval_int_op (ibinop.Sub false false) _ _ = _ at hE
  have h1 := lit1 l
  simp only [opVal, atomVal, hl] at h1 ⊢
  rw [h1]
  show some (eval_iop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32)) (vi b) (vi 1)) = _
  simp only [Vellvm.Semantics.DynamicValues.eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
  split
  · rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

theorem add1 (l : Vellvm.Semantics.Handlers.local_env) (b : BitVec (positive.toNat 32))
    (hl : Maps.lookup (Name (string% "r")) l = some (vi b)) :
    opVal l (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "r"))))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))) = some (Vellvm.Semantics.EOU.raise_ret (vi (b + 1))) := by
  have hE := Equiv.Ops.eval_int_op_arith .add false false 32 (ofBV 32 b) (ofBV 32 1)
  rw [Equiv.Bridge.Int.toBV_ofBV, Equiv.Bridge.Int.toBV_ofBV] at hE
  have hb : (Equiv.Ops.ArithOp.add.lop.evalBits (Equiv.Ops.arithFlags false false) b 1) = .val (b + 1) := rfl
  rw [hb] at hE
  change eval_int_op (ibinop.Add false false) _ _ = _ at hE
  have h1 := lit1 l
  simp only [opVal, atomVal, hl] at h1 ⊢
  rw [h1]
  show some (eval_iop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32)) (vi b) (vi 1)) = _
  simp only [Vellvm.Semantics.DynamicValues.eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
  split
  · rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

theorem icmp0 (l : Vellvm.Semantics.Handlers.local_env) (b : BitVec (positive.toNat 32))
    (hl : Maps.lookup (Name (string% "n")) l = some (vi b)) :
    opVal l (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 32)) (EXP_Ident (ID_Local (Name (string% "n"))))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))) =
      some (Vellvm.Semantics.EOU.raise_ret (DVALUE_Base (DVALUE_I 1 (ofBV 1 (BitVec.ofBool (b == 0)))))) := by
  have hE := Equiv.Ops.eval_int_icmp_bits false icmp.Eq 32 (ofBV 32 b) (ofBV 32 0)
  rw [Equiv.Bridge.Int.toBV_ofBV, Equiv.Bridge.Int.toBV_ofBV] at hE
  have h1 := lit0 l
  simp only [opVal, atomVal, hl] at h1 ⊢
  rw [h1]
  show some (Vellvm.Semantics.Operations.Compare.eval_icmp false icmp.Eq (DTYPE_Base (DTYPE_I 32)) (vi b) (vi 0)) = _
  simp only [Vellvm.Semantics.Operations.Compare.eval_icmp, Vellvm.Semantics.Operations.Compare.eval_icmp_base,
        Vellvm.Semantics.Operations.Compare.eval_icmp_int_base]
  split
  · rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

theorem equ_t : Vellvm.Semantics.VellvmIntegers.equ (ofBV 1 (BitVec.ofBool true)) Vellvm.Semantics.VellvmIntegers.one = true := by decide +kernel
theorem equ_f : Vellvm.Semantics.VellvmIntegers.equ (ofBV 1 (BitVec.ofBool false)) Vellvm.Semantics.VellvmIntegers.one = false := by decide +kernel

def b0 : block dtyp := (blks (df_instrs fDf))[0]!
def bz : block dtyp := (blks (df_instrs fDf))[1]!
def bs : block dtyp := (blks (df_instrs fDf))[2]!
theorem fblks : blks (df_instrs fDf) = [b0, bz, bs] := rfl
theorem finit : init (df_instrs fDf) = Anon 0 := rfl
theorem b0_facts : blk_id b0 = Anon 0 ∧ blk_phis b0 = [] ∧ ∃ md md',
    blk_code b0 = [((IId (Name (string% "c")), INSTR_Op (OP_ICmp false icmp.Eq (DTYPE_Base (DTYPE_I 32))
      (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0))))), md)] ∧
    blk_term b0 = ((IVoid 0, TERM_Br (DTYPE_Base (DTYPE_I 1), EXP_Ident (ID_Local (Name (string% "c")))) (Name (string% "z")) (Name (string% "s"))), md') :=
  ⟨rfl, rfl, _, _, rfl, rfl⟩
theorem bz_facts : blk_id bz = Name (string% "z") ∧ blk_phis bz = [] ∧ blk_code bz = [] ∧ ∃ md',
    blk_term bz = ((IVoid 1, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))), md') :=
  ⟨rfl, rfl, rfl, _, rfl⟩
theorem bs_facts : blk_id bs = Name (string% "s") ∧ blk_phis bs = [] ∧ ∃ md1 md2 md3 md', metadata_range md2 = none ∧
    blk_code bs = [((IId (Name (string% "m")), INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md1),
      ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global (Name (string% "f"))))
        [((DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "m")))), [])] [] []), md2),
      ((IId (Name (string% "r1")), INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "r")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md3)] ∧
    blk_term bs = ((IVoid 2, TERM_Ret (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Local (Name (string% "r1"))))), md') :=
  ⟨rfl, rfl, _, _, _, _, rfl, rfl, rfl⟩
theorem f_proto : dc_annotations (df_prototype fDf) = [] ∧ dc_param_attrs (df_prototype fDf) = ([], [[]]) ∧ dc_attrs (df_prototype fDf) = [] :=
  ⟨rfl, rfl, rfl⟩

theorem bv_pred (w n : Nat) : BitVec.ofNat w (n + 1) - 1 = BitVec.ofNat w n := by
  rw [show BitVec.ofNat w (n + 1) = BitVec.ofNat w n + 1 from by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
  exact BitVec.add_sub_cancel _ _
theorem bv_succ (w n : Nat) : BitVec.ofNat w n + 1 = BitVec.ofNat w (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
theorem bv_ne0 (w n : Nat) (h : n + 1 < 2 ^ w) : (BitVec.ofNat w (n + 1) == 0) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro he
  rw [BitVec.toNat_eq] at he
  simp [Nat.mod_eq_of_lt h] at he
theorem ccc : anns_cconv ([] : List (annotation dtyp)) = CC_Ccc := rfl
theorem hint_f : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "f") = none := by decide +kernel
theorem ne_cn : Name (string% "c") ≠ Name (string% "n") := by decide
theorem ne_mn : Name (string% "m") ≠ Name (string% "n") := by decide

theorem find_b0 : RM.find (Anon 0) (ocfg_map (blks (df_instrs fDf))) = some b0 := by rfl
theorem find_bz : RM.find (Name (string% "z")) (ocfg_map (blks (df_instrs fDf))) = some bz := by rfl
theorem find_bs : RM.find (Name (string% "s")) (ocfg_map (blks (df_instrs fDf))) = some bs := by rfl

theorem w32 : positive.toNat 32 = 32 := by decide +kernel
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)

def cS (s : FusedS) (n : Nat) : FusedS := callSt s fDf [(i32, vi (BitVec.ofNat _ n))]

theorem lk_n (s : FusedS) (n : Nat) : Maps.lookup (Name (string% "n")) (locals (cS s n)) = some (vi (BitVec.ofNat _ n)) := by
  show Maps.lookup _ (Maps.add _ _ Maps.empty) = _
  exact RMLaw.lookup_add_eq _ _ _

abbrev cv (n : Nat) : dvalue := DVALUE_Base (DVALUE_I 1 (ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) n == 0))))
def cSt (s : FusedS) (n : Nat) : FusedS := withLocals (cS s n) (Maps.add (Name (string% "c")) (cv n) (locals (cS s n)))

theorem blk0 {R O : Type} (r : Runner R O) (s : FusedS) (n : Nat) (f : block_id) (va : Option _) (k : block_id ⊕ dvalue → CFGtop R) :
    TauTo (r.run (ITree.bind (denote_block b0 f va) k) (cS s n))
      (r.run (k (.inl (if Vellvm.Semantics.VellvmIntegers.equ (ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) n == 0))) Vellvm.Semantics.VellvmIntegers.one
        then Name (string% "z") else Name (string% "s")))) (cSt s n)) := by
  obtain ⟨_, hph, md, md', hc, ht⟩ := b0_facts
  rw [denote_block_eq, bind_bind]
  refine (VRun_phis _ _ _ _ _ [] (by rw [hph]; rfl)).trans ?_
  rw [hc, denote_code_cons, bind_bind, bind_bind]
  refine (VRun_instr_op _ _ _ md _ _ _ _ (icmp0 _ _ (lk_n s n))).trans ?_
  rw [denote_code_nil, bind_ret_l, ht]
  exact VRun_term_br _ _ _ _ _ _ md' k _ (ofBV 1 (BitVec.ofBool (BitVec.ofNat (positive.toNat 32) n == 0)))
    (by simp only [atomVal, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)

/-- n = 0: entry block, then bz returns 0. -/
theorem body0 {R O : Type} (r : Runner R O) (s : FusedS) (va : Option _) :
    ∀ K' : (block_id × block_id) ⊕ dvalue → CFGtop R,
      TauTo (r.run (ITree.bind (denote_ocfg_map (ocfg_map (blks (df_instrs fDf))) va (init (df_instrs fDf), init (df_instrs fDf))) K') (cS s 0))
        (r.run (K' (.inr (vi 0))) (cSt s 0)) := by
  intro K'
  rw [finit]
  refine (Run_ocfg_jump r _ va (Anon 0) (Anon 0) (Name (string% "z")) b0 find_b0 _ (cSt s 0) ?_ K').trans ?_
  · intro k
    have h := blk0 r s 0 (Anon 0) va k
    have : (BitVec.ofNat (positive.toNat 32) 0 == 0) = true := by decide +kernel
    rw [this, equ_t] at h
    exact h
  · refine .tau ?_
    obtain ⟨_, hph', hc', md2, ht'⟩ := bz_facts
    refine Run_ocfg_ret r _ va _ _ bz find_bz _ _ _ ?_ K'
    intro k
    rw [denote_block_eq, bind_bind]
    refine (VRun_phis _ _ _ _ _ [] (by rw [hph']; rfl)).trans ?_
    rw [hc', denote_code_nil, bind_ret_l, ht']
    refine (VRun_term_ret _ _ _ _ _ k _ _ (lit0 _)).trans (.of_eq ?_)
    rfl

open Equiv.Sim.Call

/-- The body of `@f` from `cS s (n+1)`, given the recursive call's spec. -/
theorem bodyS (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (n : Nat) (hn : n + 1 < 2 ^ 32)
    (s : FusedS) (hfv : Maps.lookup (Name (string% "f")) (globals s) = some fv)
    (IH : ∀ s', Maps.lookup (Name (string% "f")) (globals s') = some fv → ∃ s2 f,
      CallSpec (mcfg_ctx F) (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ n))]) s' (.inr (vi (BitVec.ofNat _ n))) (retSt s' s2 f)
      ∧ globals s2 = globals s') :
    ∃ s2 : FusedS, (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
      TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs fDf)))
        (df_instrs fDf) (some (callVa s)))) K) (cS s (n + 1))) (VRun (mcfg_ctx F) (K (.inr (vi (BitVec.ofNat _ (n + 1))))) s2))
      ∧ (∃ f, s2.1.state_memory_stack.Memory_stack_frame_stack = .Snoc s.1.state_memory_stack.Memory_stack_frame_stack f)
      ∧ s2.2.1.2 = s.2.1.1 :: s.2.1.2 ∧ globals s2 = globals s := by
  have hn' : n + 1 < 2 ^ positive.toNat 32 := by rw [w32]; exact hn
  let st1 := withLocals (cSt s (n+1)) (Maps.add (Name (string% "m")) (vi (BitVec.ofNat _ n)) (locals (cSt s (n+1))))
  have hg1 : Maps.lookup (Name (string% "f")) (globals st1) = some fv := hfv
  obtain ⟨s2', f', hcs, hg2⟩ := IH st1 hg1
  let st2 := callWrite (IId (Name (string% "r"))) (vi (BitVec.ofNat _ n)) (retSt st1 s2' f')
  let st3 := withLocals st2 (Maps.add (Name (string% "r1")) (vi (BitVec.ofNat _ (n+1))) (locals st2))
  refine ⟨st3, ?_, ⟨_, rfl⟩, rfl, ?_⟩
  · intro T K
    have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs fDf))) (df_instrs fDf) (some (callVa s))
      (cS s (n+1)) st3 (vi (BitVec.ofNat _ (n+1))) ?_ Ret
    · simpa [excRunner, VRunner, bind_ret_r] using h
    intro K'
    rw [finit]
    refine (Run_ocfg_jump _ _ _ (Anon 0) (Anon 0) (Name (string% "s")) b0 find_b0 _ (cSt s (n+1)) ?_ K').trans ?_
    · intro k
      have h := blk0 (excRunner (VRunner (mcfg_ctx F) T) K) s (n+1) (Anon 0) (some (callVa s)) k
      rw [bv_ne0 _ _ hn', equ_f] at h
      exact h
    refine .tau ?_
    obtain ⟨_, hph, md1, md2, md3, md', hmd, hc, ht⟩ := bs_facts
    refine Run_ocfg_ret _ _ _ _ _ bs find_bs _ _ _ ?_ K'
    intro k
    rw [denote_block_eq, bind_bind]
    refine (VRun_phis _ _ _ _ _ [] (by rw [hph]; rfl)).trans ?_
    rw [hc, denote_code_cons, bind_bind, bind_bind]
    refine (VRun_instr_op _ _ _ md1 _ _ _ (vi (BitVec.ofNat _ n)) ?_).trans ?_
    · have := sub1 (locals (cSt s (n+1))) (BitVec.ofNat _ (n+1)) ?_
      · rw [bv_pred _ _] at this; exact this
      · show Maps.lookup _ (Maps.add _ _ _) = _
        rw [RMLaw.lookup_add_ne _ _ ne_cn]; exact lk_n s (n+1)
    rw [denote_code_cons, bind_bind]
    refine (VRun_call_to_event _ _ _ _ _ _ md2 _ hint_f rfl rfl _ st1 [vi (BitVec.ofNat _ n)] fv ?_ hg1).trans ?_
    · have : atomVal (locals st1) (some i32) (EXP_Ident (ID_Local (Name (string% "m")))) = some (vi (BitVec.ofNat _ n)) := by
        simp only [atomVal, st1, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
      simp only [List.mapM_cons, List.mapM_nil, this]; rfl
    refine ((excRunner (VRunner (mcfg_ctx F) T) K).call (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ n))]) _ st1 _ _ hcs).trans ?_
    refine (VRun_call_post _ _ _ _ md2 rfl rfl hmd _ _ _).trans ?_
    rw [denote_code_cons, bind_bind]
    refine (VRun_instr_op _ _ _ md3 _ _ _ (vi (BitVec.ofNat _ (n+1))) ?_).trans ?_
    · have := add1 (locals st2) (BitVec.ofNat _ n) ?_
      · rw [bv_succ] at this; exact this
      · show Maps.lookup _ (Maps.add _ _ _) = _
        exact RMLaw.lookup_add_eq _ _ _
    rw [denote_code_nil, bind_ret_l, ht]
    exact VRun_term_ret _ _ _ _ _ k _ _ (by simp only [atomVal, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)
  · show globals s2' = globals s
    rw [hg2]; rfl

theorem call_f (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue)
    (hf : lookup_defn fv F = some (denote_function fDf))
    (hchk : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()) :
    ∀ n : Nat, n < 2 ^ 32 → ∀ s, Maps.lookup (Name (string% "f")) (globals s) = some fv → ∃ s2 f,
      CallSpec (mcfg_ctx F) (Call i32 CC_Ccc fv [(i32, vi (BitVec.ofNat _ n))]) s (.inr (vi (BitVec.ofNat _ n))) (retSt s s2 f)
      ∧ globals s2 = globals s := by
  obtain ⟨han, hpa, hat⟩ := f_proto
  intro n
  induction n with
  | zero =>
    intro _ s _
    refine ⟨cSt s 0, ([] : Vellvm.Semantics.Implementations.Memory.Frame), ?_, rfl⟩
    refine VRun_call F i32 CC_Ccc fv _ fDf s (cSt s 0) _ _ hf hchk (by rw [han]; rfl) (by rw [hpa])
      (by rw [hpa]; rfl) (by rw [hat]; rfl) rfl ?_ rfl rfl
    intro T K
    have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs fDf))) (df_instrs fDf) (some (callVa s))
      (cS s 0) (cSt s 0) (vi 0) (body0 _ s _) Ret
    exact (by simpa [excRunner, VRunner, bind_ret_r] using h : TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs fDf))) (df_instrs fDf) (some (callVa s)))) K) (cS s 0)) _)
  | succ n ih =>
    intro hn s hfv
    obtain ⟨s2, hb, ⟨f, hfs⟩, hls, hg⟩ := bodyS F fv n hn s hfv (ih (by omega))
    refine ⟨s2, f, ?_, hg⟩
    exact VRun_call F i32 CC_Ccc fv _ fDf s s2 _ f hf hchk (by rw [han]; rfl) (by rw [hpa])
      (by rw [hpa]; rfl) (by rw [hat]; rfl) rfl (fun K => hb K) hfs hls

def mb0 : block dtyp := (blks (df_instrs mDf))[0]!
theorem mfacts : init (df_instrs mDf) = Anon 0 ∧ RM.find (Anon 0) (ocfg_map (blks (df_instrs mDf))) = some mb0 ∧
    blk_phis mb0 = [] ∧ ∃ md1 md2 md', metadata_range md1 = none ∧
    blk_code mb0 = [((IId (Name (string% "r")), INSTR_Call (i32, EXP_Ident (ID_Global (Name (string% "f"))))
        [((i32, EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))), [])] [] []), md1),
      ((IId (Name (string% "t")), INSTR_Op (OP_IBinop ibinop.And i32 (EXP_Ident (ID_Local (Name (string% "r"))))
        (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))))), md2)] ∧
    blk_term mb0 = ((IVoid 0, TERM_Ret (i32, EXP_Ident (ID_Local (Name (string% "t"))))), md') :=
  ⟨rfl, rfl, rfl, _, _, _, rfl, rfl, rfl⟩
theorem m_proto : dc_annotations (df_prototype mDf) = [] ∧ dc_param_attrs (df_prototype mDf) = ([], []) ∧ dc_attrs (df_prototype mDf) = [] ∧ df_args mDf = [] :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem vi232 : vi (BitVec.ofNat _ 232) = DVALUE_Base (DVALUE_I 32 (Integers.repr 32 232)) := by
  unfold vi Equiv.Bridge.Int.ofBV; congr 3

theorem lit1000 (l : Vellvm.Semantics.Handlers.local_env) : atomVal l (some i32) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))) = some (vi (BitVec.ofNat _ 1000)) := by
  rfl

theorem and255 (l : Vellvm.Semantics.Handlers.local_env)
    (hl : Maps.lookup (Name (string% "r")) l = some (vi (BitVec.ofNat _ 1000))) :
    opVal l (OP_IBinop ibinop.And i32 (EXP_Ident (ID_Local (Name (string% "r"))))
      (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2)))) = some (Vellvm.Semantics.EOU.raise_ret (vi (BitVec.ofNat _ 232))) := by
  have hE := Equiv.Ops.eval_int_op_bitwise .and false 32 (ofBV 32 (BitVec.ofNat _ 1000)) (ofBV 32 (BitVec.ofNat _ 255))
  rw [Equiv.Bridge.Int.toBV_ofBV, Equiv.Bridge.Int.toBV_ofBV] at hE
  have hb : (Equiv.Ops.BitOp.and.lop.evalBits (Equiv.Ops.bitFlags false) (BitVec.ofNat (positive.toNat 32) 1000) (BitVec.ofNat _ 255)) = .val (BitVec.ofNat _ 232) := by decide +kernel
  rw [hb] at hE
  change eval_int_op ibinop.And _ _ = _ at hE
  have h1 : atomVal l (some i32) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D5.D5.D2))) = some (vi (BitVec.ofNat _ 255)) := rfl
  simp only [opVal, atomVal, hl] at h1 ⊢
  rw [h1]
  show some (eval_iop ibinop.And (DTYPE_Base (DTYPE_I 32)) (vi _) (vi _)) = _
  simp only [Vellvm.Semantics.DynamicValues.eval_iop, Vellvm.Semantics.DynamicValues.eval_iop_integer_base]
  split
  · rw [hE]; rfl
  · rename_i hne _; exact absurd rfl hne

theorem chk_of {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {fv : dvalue} {d : function_denotation}
    (hnull : Vellvm.Utils.IntMaps.lookup (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null) F = none)
    (hf : lookup_defn fv F = some d) : Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () := by
  cases fv with
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Pointer a =>
      cases h : Z.eqb (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int a) (Vellvm.Semantics.Interfaces.Pointer.ptr_to_int Vellvm.Semantics.Interfaces.Pointer.null)
      · exact check_callee_ptr _ h
      · have := Z.toInt_inj ((Z.eqb_iff_toInt _ _).1 h)
        simp [lookup_defn, this, hnull] at hf
    | _ => simp [lookup_defn] at hf
  | _ => simp [lookup_defn] at hf

open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer in
open Equiv Equiv.Whole Equiv.Corr in
/-- **Vellvm's observation of `recurse.ll`**: `ret i32 232`. -/
theorem obs_recurse : ObsV (runV recurseP) recurseObs := by
  have hrv : runV recurseP = interpreter [string.ofString "todo"] (link_all [recurseP] []) :=
    congrArg (fun a => interpreter [a] (link_all [recurseP] [])) (by decide +kernel)
  rw [hrv]
  obtain ⟨F, fv, a, s0, h1, hfv, hchk, hfs0, hls0, ⟨pa, hp, -⟩, hnull, htab⟩ :=
    Equiv.Sim.VMainF1.interpreter_main_entry_F1 (link_all [recurseP] []) recurseV [fDf, mDf] mDf lower_recurse rfl rfl rdefs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  subst hp
  obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  obtain ⟨fvf, hlf, hdf⟩ := htab fDf (by simp)
  let st := callStV s0 σ2 []
  have hlf' : Maps.lookup (Name (string% "f")) (globals st) = some fvf := hlf
  obtain ⟨s2', fr, hcs, -⟩ := call_f F fvf hdf (chk_of hnull hdf) 1000 (by decide) st hlf'
  let st2 := callWrite (IId (Name (string% "r"))) (vi (BitVec.ofNat _ 1000)) (retSt st s2' fr)
  let st3 := withLocals st2 (Maps.add (Name (string% "t")) (vi (BitVec.ofNat _ 232)) (locals st2))
  have hb : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
      TauTo (VRun (mcfg_ctx F) (ITree.bind (run_exc (denote_cfg_map (ocfg_map (blks (df_instrs mDf)))
        (df_instrs mDf) (some va))) K) st) (VRun (mcfg_ctx F) (K (.inr (vi (BitVec.ofNat _ 232)))) st3) := by
    intro T K
    have h := Run_cfg_ret (excRunner (VRunner (mcfg_ctx F) T) K) (ocfg_map (blks (df_instrs mDf))) (df_instrs mDf) (some va)
      st st3 (vi (BitVec.ofNat _ 232)) ?_ Ret
    · simpa [excRunner, VRunner, bind_ret_r] using h
    intro K'
    obtain ⟨hi, hfind, hph, md1, md2, md', hmd, hc, ht⟩ := mfacts
    rw [hi]
    refine Run_ocfg_ret _ _ _ _ _ mb0 hfind _ _ _ ?_ K'
    intro k
    rw [denote_block_eq, bind_bind]
    refine (VRun_phis _ _ _ _ _ [] (by rw [hph]; rfl)).trans ?_
    rw [hc, denote_code_cons, bind_bind, bind_bind]
    refine (VRun_call_to_event _ _ _ _ _ _ md1 _ hint_f rfl rfl _ st [vi (BitVec.ofNat _ 1000)] fvf ?_ hlf').trans ?_
    · simp only [List.mapM_cons, List.mapM_nil, lit1000]; rfl
    refine ((excRunner (VRunner (mcfg_ctx F) T) K).call (Call i32 CC_Ccc fvf [(i32, vi (BitVec.ofNat _ 1000))]) _ st _ _ hcs).trans ?_
    refine (VRun_call_post _ _ _ _ md1 rfl rfl hmd _ _ _).trans ?_
    rw [denote_code_cons, bind_bind]
    refine (VRun_instr_op _ _ _ md2 _ _ _ (vi (BitVec.ofNat _ 232)) (and255 _ ?_)).trans ?_
    · show Maps.lookup _ (Maps.add _ _ _) = _
      exact RMLaw.lookup_add_eq _ _ _
    rw [denote_code_nil, bind_ret_l, ht]
    exact VRun_term_ret _ _ _ _ _ k _ _ (by simp only [atomVal, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _)
  have hc : CallSpec (mcfg_ctx F) (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa)) s0 (.inr (vi (BitVec.ofNat _ 232))) (retSt s0 st3 f') :=
    VRun_call_va F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) mDf s0 st3 _ f' [] (mainArgs pa) σ1 σ2 va hfv hchk rfl rfl rfl rfl
      (by rw [m_proto.2.2.2]; rfl) hal hst (fun K => hb K) hf' rfl
  unfold recurseObs; rw [← vi232, ObsV_TauTo h1]
  have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
      VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
    rw [bind_ret_r]; rfl
  rw [he, ObsV_TauTo (TauTo.bind_left (hc Ret) _), VRun_ret, bind_ret_l]
  simp only [mainK, ITree.pure_eq, interp_mcfg, interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret, and_self]

open Equiv Equiv.Whole Equiv.Corr in
open Equiv.Bridge (PtrMap) in
/-- **`recurse.ll` once `equiv_F1` holds**: `agree_recurse` with its Vellvm observation discharged by
`obs_recurse`. -/
theorem agree_recurse' (h : F1Hyp) (ι : PtrMap) (o : FVM.Orc) :
    Agree (RetRel ι) recurseObs (ObsL (runL recurseM 1 (pure []) o)) :=
  agree_recurse h obs_recurse ι o

end Equiv.Whole.ExamplesRunF1Recurse

import Equiv.Whole.PtrOpI2PReachedF6
import Equiv.Whole.LibOkExact
import Equiv.Whole.GlueF6
import Equiv.Ops.MemInvInitF4Examples

/-!
# The reached `inttoptr` pair on `wild_inside.ll`

The program is `wild_inside.ll`:

```
@g4 = global i64 21474836489
@g5 = global i64 7
%a = ptrtoint ptr @g4 to i64
%b = add i64 %a, 4
%p = inttoptr i64 %b to ptr
%v = load i32, ptr %p
```

`wi_i2p_pair` puts the two runs side by side at the `inttoptr`, with **one** address `A`:

* **Vellvm.** An entry `e` of `wild_inside.ll`'s run in F6's machine (`F6.Entry6`), and the position
  `x` it reaches by `VSteps6` with `%p = inttoptr i64 %b to ptr` at the head and `%b = i64 j`,
  `unsigned j = A`. One more `VStep6` binds `%p` to the wildcard-provenance pointer `(A, none)`.
* **LLVM2Lean.** The oracle `oWI` starts with `initAns6 wild_insideM s0` at `e`'s entry state `s0`
  (`GlueF6.StartsInit6`, `F6.oracleOf6`'s initial answers), so `@g4` is at Vellvm's address on both
  sides. `c` is a configuration of LLVM2Lean's run of the same file (`ReachL` from `startL`'s
  set-up, by `machineT {}` steps), at `@main`'s block 0, `pc = 2`, which is the `inttoptr`, with
  `%b` (slot 1) holding `w`, the `i64` `A`. The next `machineT {}` step emits nothing and writes
  slot 2 with `.noprov A res sole st`, where `st` is the stamp that `c`'s state gives at `A`:
  `@g4`'s block (1) exposed, at address `A`.
* **Related.** `%b`'s two values are `ValRel` at every `ι`, and so are `%p`'s (through
  `PtrRel.noprovWild` at the run's stamp). `A = 36 ≠ 0`.
* **Rule 6.** (a) The `%b := 0` twin: the same state stamps nothing at address 0 (`i2pStamp 0 =
  none`). (b) A relation mutation: at every `ι`, `%p`'s LLVM2Lean value is not related to a wildcard
  pointer at any other address `A'` (`ptrRel?` checks the address).

**Not here.** This is the pair at the head, not an `I2PSim6` instance with every `CodeStep6`
premise met at that head (`InvF6 … true`, `MemF6`, `HeadF1`, …). That needs `R_F6` at a program's
entry and the walk to the head, and `wild_inside.ll` fails `RunHypF6` (`BadWild` at the load), so an
`I2PSim6` instance on it would be vacuous. The full instance belongs on `i2p_ctl.ll` and stays open.
The oracle is the concrete `oWI`; that `oWI` agrees
with `oracleOf6 wild_insideP wild_insideM file` beyond its initial answers is not claimed (the run to
the `inttoptr` reads no other answer).
-/

namespace Equiv.Whole.PtrOpI2PPairF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.GlueF4 (GenvPin)
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open LLVM2Lean LLVM2Lean.IR FVM
open Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The oracle**: `@g4`, `@g5`, `@main` at Vellvm's addresses on `wild_inside.ll` (32, 40, 24),
`@main`'s one label block 0; every other answer 0. -/
def oWI : Orc := ⟨fun n => [32, 40, 24, 0].getD n 0, fun _ => 0⟩


/-! ### Vellvm's global environment at the entry (`@g4` at 32, `@g5` at 40, `@main` at 24) -/

section VGenv
open Vellvm.Semantics.TopLevel Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain Equiv.Ops.MemInvInitF4

def xMain : raw_id := Name (string.ofString "main")
def gW4 : global dtyp := wild_insideV.m_globals[0]!
def gW5 : global dtyp := wild_insideV.m_globals[1]!
def dMain : declaration dtyp :=
  { dc_name := xMain, dc_type := ptrT, dc_param_attrs := ([], []), dc_attrs := [], dc_annotations := [] }
def envW (s1 : FusedS) : FusedS :=
  allocBind (allocBind (allocBind s1 xMain ptrT) gW4.g_ident gW4.g_typ) gW5.g_ident gW5.g_typ

theorem globs_wi : wild_insideV.m_globals = [gW4, gW5] := by unfold gW4 gW5 wild_insideV; rfl
theorem hba_wi : mcfg_block_addresses wild_insideV = [] := by decide +kernel
theorem eD_wi : wild_insideV.m_declarations ++ wild_insideV.m_definitions.map df_prototype = [dMain] := by
  unfold wild_insideV dMain xMain; with_unfolding_all rfl

set_option maxRecDepth 100000 in
theorem genv_wi (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3, TopRet (build_global_environment wild_insideV) s1 s3 () ∧ s3.2 = (envW s1).2 := by
  have h2 := h.allocBind xMain ptrT (by simp)
  have h3 := h2.allocBind gW4.g_ident gW4.g_typ (by decide +kernel)
  have h4 := h3.allocBind gW5.g_ident gW5.g_typ (by decide +kernel)
  have hgi := Equiv.Ops.GInitF4.ginit_iniOf modF4_wi.globals modF4_wi.ok
  rw [lower_wild_inside, globs_wi] at hgi
  obtain ⟨s3, r3, -, e3, -⟩ := globals_init_run [gW4, gW5] _ _ h4 (by simp [globTab]) (by decide +kernel)
    (by decide +kernel) Equiv.Ops.GInitF4.iniOf hgi
  refine ⟨s3, ?_, e3⟩
  unfold build_global_environment
  rw [hba_wi, eD_wi, globs_wi]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xMain ptrT) (allocBind s1 xMain ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gW4, gW5]) (allocBind s1 xMain ptrT) (envW s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gW4 _ h2.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.seq (allocate_global_step gW5 _ h3.1 (by decide +kernel) (by decide +kernel)).1 (TopRet.ret () _))
  have rD : TopRet (allocate_declarations [dMain]) s1 (allocBind s1 xMain ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (MemInvInitF4Examples.decl_step dMain s1 (by decide +kernel)) (TopRet.ret () _)
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

def s1W : FusedS := (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
def addrW4 : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind s1W xMain ptrT).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gW4.g_typ).preferred_alignment
def addrW5 : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  (allocBind (allocBind s1W xMain ptrT) gW4.g_ident gW4.g_typ).1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gW5.g_typ).preferred_alignment
def addrM : Z := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
  s1W.1.state_memory_stack.Memory_stack_memory
  (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment
theorem addrW4_val : addrW4.toInt = 32 := by
  unfold addrW4 allocBind s1W; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrW5_val : addrW5.toInt = 40 := by
  unfold addrW5 allocBind s1W; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel
theorem addrM_val : addrM.toInt = 24 := by
  unfold addrM s1W; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem lk_self (s : FusedS) (x : raw_id) (dt : dtyp) :
    Maps.lookup x (allocBind s x dt).2.2 = some (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      s.1.state_memory_stack.Memory_stack_memory
      (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment,
      some [Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance])) :=
  lookup_add_self _ _ _
theorem lk_ne (s : FusedS) (x y : raw_id) (dt : dtyp) (h : x ≠ y) :
    Maps.lookup y (allocBind s x dt).2.2 = Maps.lookup y s.2.2 :=
  Equiv.Sim.RMLaw.lookup_add_ne _ _ h

theorem wi_genv (s0 : FusedS) (hV : VPre wild_insideV s0) :
    (∃ i, Maps.lookup gW4.g_ident s0.2.2 = some (vptr (addrW4, some [i]))) ∧
    (∃ i, Maps.lookup gW5.g_ident s0.2.2 = some (vptr (addrW5, some [i]))) ∧
    (∃ i, Maps.lookup xMain s0.2.2 = some (vptr (addrM, some [i]))) := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, r3, e3⟩ := genv_wi s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  have e1 : (allocBind s1 xMain ptrT).1 = (allocBind s1W xMain ptrT).1 := by
    rw [MemInvInitF4Examples.allocBind_fst s1, h4]; rfl
  have e2 : (allocBind (allocBind s1 xMain ptrT) gW4.g_ident gW4.g_typ).1 =
      (allocBind (allocBind s1W xMain ptrT) gW4.g_ident gW4.g_typ).1 := by
    rw [MemInvInitF4Examples.allocBind_fst (allocBind s1 _ _), e1, ← MemInvInitF4Examples.allocBind_fst]
  have hs : s1.1 = s1W.1 := h4
  rw [e3]
  refine ⟨?_, ?_, ?_⟩
  · unfold envW
    rw [lk_ne _ _ _ _ (by decide +kernel), lk_self, e1]; exact ⟨_, rfl⟩
  · unfold envW
    rw [lk_self, e2]; exact ⟨_, rfl⟩
  · unfold envW
    rw [lk_ne _ _ _ _ (by decide +kernel), lk_ne _ _ _ _ (by decide +kernel), lk_self, hs]; exact ⟨_, rfl⟩
end VGenv

/-! ### LLVM2Lean's run to the `inttoptr` (kernel evaluation) -/

def a36 : BitVec 64 := BitVec.ofInt 64 36
def headOk (c : MCfg) : Bool :=
  match c with
  | (.exec (.fn fr) _, s) => fr.fn == 0 && fr.blk == 0 && fr.pc == 2 &&
      decide ((fr.env[1]? : Option Val) = some (.int 64 (.val a36))) &&
      decide (s.i2pStamp a36 = some ⟨[1], a36⟩) && decide (s.i2pStamp 0 = none) &&
      (match machineT {} wild_insideM oWI c with
       | .ret [] (.inl (.exec (.fn fr') _, _)) => fr'.fn == 0 && fr'.blk == 0 && fr'.pc == 3 &&
          (match (fr'.env[2]? : Option Val) with
           | some (.ptr (.noprov a _ _ st)) => decide (a = a36) && decide (st = s.i2pStamp a36)
           | _ => false)
       | _ => false)
  | _ => false
def chkB : Bool :=
  match LibOkExact.startCfg wild_insideM 0 (pure []) oWI with
  | some x0 => match LibOkExact.stepL wild_insideM oWI x0 with
    | some x1 => match LibOkExact.stepL wild_insideM oWI x1 with
      | some x2 => match LibOkExact.stepL wild_insideM oWI x2 with
        | some c => headOk c
        | none => false
      | none => false
    | none => false
  | none => false
set_option maxRecDepth 100000 in
theorem chk : chkB = true := by decide +kernel

theorem startL_wi : startL wild_insideM "wild_inside.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := wild_insideM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)
theorem inst2_wi : (wild_insideM.funcs[0]!.blocks[0]!.insts)[2]? = some (.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1)) := by rfl

theorem llSide : ∃ (c : MCfg) (fr : FnFrame) (stk : List CallFrame) (s : St)
      (fr' : FnFrame) (stk' : List CallFrame) (s' : St) (w w' : Val),
      ReachL wild_insideM 0 (pure []) oWI c ∧ c = (.exec (.fn fr) stk, s) ∧
      fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 2 ∧
      fr.env[1]? = some w ∧ w = .int 64 (.val a36) ∧
      machineT {} wild_insideM oWI c = .ret [] (.inl (.exec (.fn fr') stk', s')) ∧
      fr'.fn = 0 ∧ fr'.blk = 0 ∧ fr'.pc = 3 ∧ fr'.env[2]? = some w' ∧
      (∃ res sole, w' = .ptr (.noprov a36 res sole (s.i2pStamp a36))) ∧
      s.i2pStamp a36 = some ⟨[1], a36⟩ ∧ s.i2pStamp 0 = none := by
  have h := chk
  unfold chkB at h
  split at h
  case h_2 => cases h
  rename_i x0 h0
  have r0 := LibOkExact.reachL_start h0
  split at h
  case h_2 => cases h
  rename_i x1 h1
  have r1 : ReachL wild_insideM 0 (pure []) oWI x1 := by
    unfold LibOkExact.stepL at h1; split at h1
    · cases h1; exact .step r0 (by assumption)
    · cases h1
  split at h
  case h_2 => cases h
  rename_i x2 h2
  have r2 : ReachL wild_insideM 0 (pure []) oWI x2 := by
    unfold LibOkExact.stepL at h2; split at h2
    · cases h2; exact .step r1 (by assumption)
    · cases h2
  split at h
  case h_2 => cases h
  rename_i c h3
  have r3 : ReachL wild_insideM 0 (pure []) oWI c := by
    unfold LibOkExact.stepL at h3; split at h3
    · cases h3; exact .step r2 (by assumption)
    · cases h3
  unfold headOk at h
  split at h
  case h_2 => cases h
  rename_i fr stk s
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hf, hb⟩, hp⟩, he⟩, hst⟩, h0s⟩, hm⟩ := h
  split at hm
  case h_2 => cases hm
  rename_i fr' stk' s' hmt
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hf', hb'⟩, hp'⟩, hw⟩ := hm
  split at hw
  case h_2 => cases hw
  rename_i a res sole st he2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  exact ⟨_, fr, stk, s, fr', stk', s', _, _, r3, rfl, hf, hb, hp, he, rfl, hmt, hf', hb', hp', he2,
    ⟨res, sole, rfl⟩, hst, h0s⟩

/-- `initAns6`'s address of a name (`F6.initAns6`'s local `addr`). -/
def addrOfW (env : FusedS) (s : String) : Nat :=
  match Maps.lookup (Name (string.ofString s)) env.2.2 with
  | some v => match Equiv.Whole.RunHypF3.ptrOf v with
    | some (c, _) => c.toInt.toNat
    | none => 0
  | none => 0

/-- `initAns6`'s `argv` answers on `wild_insideM` (`F6.initAns6`'s local `argv`). -/
def argvW : List Nat :=
  match (Equiv.Whole.mainIdx wild_insideM).bind (wild_insideM.funcs[·]?) with
  | some fn => if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then [argvLow, argvLow + 2 ^ 33] else []
  | none => []

/-- `initAns6` on `wild_insideM`: `@g4`, `@g5`, `@main`, and `@main`'s one label block. -/
theorem initAns6_wi (env : FusedS) :
    initAns6 wild_insideM env = [addrOfW env "g4", addrOfW env "g5", addrOfW env "main", 0] := by
  have hmap : ∀ {α : Type} (l : List α) (nm : α → String) (ns : List String), l.map nm = ns →
      l.map (fun g => addrOfW env (nm g)) = ns.map (addrOfW env) := by
    intro α l nm ns h; rw [← h, List.map_map]; rfl
  have hg := hmap _ _ _ (show wild_insideM.globals.toList.map (·.name) = ["g4", "g5"] by decide +kernel)
  have hf := hmap _ _ _ (show wild_insideM.funcs.toList.map (·.name) = ["main"] by decide +kernel)
  have hd := hmap _ _ _ (show wild_insideM.decls.toList.map (·.name) = [] by decide +kernel)
  have hc : wild_insideM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) = [0] := by
    decide +kernel
  have ha : argvW = [] := by decide +kernel
  show wild_insideM.globals.toList.map (fun g => addrOfW env g.name) ++
    wild_insideM.funcs.toList.map (fun f => addrOfW env f.name) ++
    wild_insideM.decls.toList.map (fun d => addrOfW env d.name) ++
    wild_insideM.funcs.toList.flatMap (fun fn => List.replicate fn.addrCount 0) ++ argvW = _
  rw [hg, hf, hd, hc, ha]; rfl

/-- **The reached `inttoptr` pair on `wild_inside.ll`** (module docstring). -/
theorem wi_i2p_pair :
    ∃ (A : Z) (e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos) (x x' : VPos)
      (j : Vellvm.Numeric.Integers.bit_int 64)
      (c : MCfg) (fr : FnFrame) (stk : List CallFrame) (s : St)
      (fr' : FnFrame) (stk' : List CallFrame) (s' : St) (w w' : Val),
      -- one address
      A.toInt = 36 ∧
      -- Vellvm: the entry, the head, the step
      Entry6 wild_insideP e ∧ VSteps6 (lower wild_insideP) e.1 e.2.2.2.2 x ∧
      x.top.code = wiB0.blk_code.drop 2 ∧
      Maps.lookup (Name (string.ofString "b")) (locals x.st) = some (DVALUE_Base (DVALUE_I 64 j)) ∧
      dvalue_base_int_unsigned (DVALUE_I 64 j) = A ∧
      VStep6 (lower wild_insideP) e.1 x x' ∧ x'.top.code = wiB0.blk_code.drop 3 ∧
      Maps.lookup (Name (string.ofString "p")) (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      -- the oracle: `initAns6` at that entry's state
      GlueF6.StartsInit6 wild_insideM e.2.2.2.1 oWI ∧
      -- LLVM2Lean: the same file's run reaches the `inttoptr` with `%b = A`, and steps
      startL wild_insideM "wild_inside.ll" = some (0, pure []) ∧
      ReachL wild_insideM 0 (pure []) oWI c ∧ c = (.exec (.fn fr) stk, s) ∧
      fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 2 ∧
      (wild_insideM.funcs[0]!.blocks[0]!.insts)[2]? = some (.cast .inttoptr {} (.int 64) (.ptr 0) (.loc 1)) ∧
      fr.env[1]? = some w ∧ w = .int 64 (.val (BitVec.ofInt 64 A.toInt)) ∧
      machineT {} wild_insideM oWI c = .ret [] (.inl (.exec (.fn fr') stk', s')) ∧
      fr'.fn = 0 ∧ fr'.blk = 0 ∧ fr'.pc = 3 ∧ fr'.env[2]? = some w' ∧
      (∃ res sole, w' = .ptr (.noprov (BitVec.ofInt 64 A.toInt) res sole (s.i2pStamp (BitVec.ofInt 64 A.toInt)))) ∧
      s.i2pStamp (BitVec.ofInt 64 A.toInt) = some ⟨[1], BitVec.ofInt 64 A.toInt⟩ ∧
      -- related at every ι
      (∀ ι, Equiv.Bridge.ValRel ι (DTYPE_Base (DTYPE_I 64)) (DVALUE_Base (DVALUE_I 64 j)) w) ∧
      (∀ ι, Equiv.Bridge.ValRel ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (A, none))) w') ∧
      -- rule 6: the `%b := 0` twin, and another address
      s.i2pStamp 0 = none ∧
      (∀ ι (A' : Z), BitVec.ofInt 64 A'.toInt ≠ BitVec.ofInt 64 A.toInt →
        ¬ Equiv.Bridge.ValRel ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (A', none))) w') := by
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, cT, hcode⟩ := wi_facts
  have hcodeL : (lower wild_insideP).m_definitions = [wiDf] := by rw [lower_wild_inside]; exact hdf
  have hmain : wiDf ∈ (lower wild_insideP).m_definitions := by rw [hcodeL]; exact List.mem_singleton_self _
  have hn : dc_name (df_prototype wiDf) = Name (string.ofString "main") := by
    rw [Equiv.Sim.VMainF1.main_str]; unfold wiDf wild_insideV; rfl
  have hM := modF4_wi
  have hba : mcfg_block_addresses (lower wild_insideP) = [] := by rw [lower_wild_inside]; decide +kernel
  -- the entry
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [wild_insideP] []) (lower wild_insideP)
      wiDf rfl hba hM.nodup (by rw [lower_wild_inside]; decide +kernel)
      (by rw [lower_wild_inside]; decide +kernel) (by rw [lower_wild_inside]; decide +kernel)
      Equiv.Ops.GInitF4.iniOf (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV wild_insideP = interpreter [string.ofString "todo"] (link_all [wild_insideP] []) :=
    congrArg (fun a => interpreter [a] (link_all [wild_insideP] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args wiDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm wiDf wiB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower wild_insideP) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨wiDf, wiB0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hfind, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower wild_insideP) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  let e : FTab × dvalue × List (dtyp × dvalue) × FusedS × VPos :=
    (F, fv, mainArgs (Z.ofInt 8, some [N.ofNat 1]), s0, x0)
  have hE : Entry6 wild_insideP e :=
    ⟨hrv ▸ h1, he, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG, ⟨_, rfl⟩, hV,
      ⟨hnull_, htab_⟩, hlib_, rfl⟩
  -- Vellvm's genv
  have hV' : Equiv.Ops.MemInvInitF4.VPre wild_insideV s0 := lower_wild_inside ▸ hV
  obtain ⟨⟨i4, hl4⟩, ⟨i5, hl5⟩, ⟨iM, hlM⟩⟩ := wi_genv s0 hV'
  -- three steps
  have hx : x0.top.code = wiB0.blk_code := rfl
  have hgl : Maps.lookup wiG.g_ident (globals x0.st) = some (DVALUE_Base (DVALUE_Pointer (addrW4, some [i4]))) := hl4
  obtain ⟨i, r1, hi⟩ := ptrtoint_step F aId wiG.g_ident md1 x0.top.va x0.st _ hgl
  have hbN : bId = Name (string.ofString "b") := by
    have h : (wiB0.blk_code[1]?).map (fun x => x.1.1) = some (IId (Name (string.ofString "b"))) := by
      decide +kernel
    rw [hcode] at h; injection h with h; injection h
  have hpN : pId = Name (string.ofString "p") := by
    have h : (wiB0.blk_code[2]?).map (fun x => x.1.1) = some (IId (Name (string.ofString "p"))) := by
      decide +kernel
    rw [hcode] at h; injection h with h; injection h
  let c2 := ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) c4)), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: cT
  let s1 := withLocals x0.st (Maps.add aId (DVALUE_Base (DVALUE_I 64 i)) (locals x0.st))
  have st1 := vstep6_instr (q := lower wild_insideP) x0.top _ c2 x0.callers x0.st s1 x0.log x0.log
    (by rw [hx, hcode]) rfl r1 rfl ⟨rfl, rfl⟩ rfl
  obtain ⟨j, hj, hjv⟩ := add64_val (locals s1) aId (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)) i
    (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  let c3 := ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: cT
  let s2 := withLocals s1 (Maps.add bId (DVALUE_Base (DVALUE_I 64 j)) (locals s1))
  have r2 : RunsTo F (denote_instr ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false)
      (DTYPE_Base (DTYPE_I 64)) (EXP_Ident (ID_Local aId)) c4)), md2) x0.top.va) s1 () s2 :=
    fun r _ k => VRun_instr_op r _ _ _ _ k s1 _ hj
  have st2 := vstep6_instr (q := lower wild_insideP) { x0.top with code := c2 } _ c3 x0.callers s1 s2
    x0.log x0.log rfl rfl r2 rfl ⟨rfl, rfl⟩ rfl
  let cL := ((IId vId, INSTR_Load (DTYPE_Base (DTYPE_I 32)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: cT
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 j)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s3 := withLocals s2 (Maps.add pId pv (locals s2))
  have st3 := vstep6_instr (q := lower wild_insideP) { x0.top with code := c3 } _ cL x0.callers s2 s3
    x0.log x0.log rfl rfl (inttoptr_step F pId (EXP_Ident (ID_Local bId)) md3 x0.top.va s2 j
      (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)) rfl ⟨rfl, rfl⟩ rfl
  -- the address
  have h4 : (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))))).toInt = 4 := by
    decide +kernel
  have hA : A.toInt = 36 := by
    show (dvalue_base_int_unsigned (DVALUE_I 64 j)).toInt = 36
    rw [hjv, hi, h4, addrW4_val]; rfl
  -- the oracle
  have hI : initAns6 wild_insideM s0 = [32, 40, 24, 0] := by
    rw [initAns6_wi]
    have n4 : wiG.g_ident = Name (string.ofString "g4") := by decide +kernel
    have n5 : gW5.g_ident = Name (string.ofString "g5") := by decide +kernel
    have a4 : addrOfW s0 "g4" = 32 := by
      unfold addrOfW; rw [← n4]; erw [hl4]; show addrW4.toInt.toNat = 32; rw [addrW4_val]; rfl
    have a5 : addrOfW s0 "g5" = 40 := by
      unfold addrOfW; rw [← n5, hl5]; show addrW5.toInt.toNat = 40; rw [addrW5_val]; rfl
    have aM : addrOfW s0 "main" = 24 := by
      unfold addrOfW; erw [hlM]; show addrM.toInt.toNat = 24; rw [addrM_val]; rfl
    rw [a4, a5, aM]
  have hSI : GlueF6.StartsInit6 wild_insideM s0 oWI := by
    unfold GlueF6.StartsInit6
    simp only [hI]
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  -- LLVM2Lean
  obtain ⟨cc, fr, stk, s, fr', stk', s', w, w', hR, hc, hf, hb, hp, he1, hw, hm, hf', hb', hp', he2,
    ⟨res, sole, hw'⟩, hst, h0s⟩ := llSide
  have hA' : BitVec.ofInt 64 A.toInt = a36 := by rw [hA]; rfl
  refine ⟨A, e, ⟨{ x0.top with code := c3 }, x0.callers, s2, x0.log⟩,
    ⟨{ x0.top with code := cL }, x0.callers, s3, x0.log⟩, j, cc, fr, stk, s, fr', stk', s', w, w', hA, hE,
    .step st1 (.step st2 (.refl _)), by show c3 = _; rw [hcode]; rfl, ?_, rfl, st3,
    by show cL = _; rw [hcode]; rfl, ?_, hSI, start_wild_inside, hR, hc, hf, hb, hp, inst2_wi, he1,
    by rw [hw, hA'], hm, hf', hb', hp', he2, ⟨res, sole, by rw [hw', hA']⟩, by rw [hA']; exact hst, ?_, ?_,
    h0s, ?_⟩
  · rw [← hbN]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · rw [← hpN]; exact Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  · intro ι
    have hbv : w = .int (64 : positive).toNat (.val (Equiv.Bridge.Int.toBV 64 j)) := by
      rw [hw, Equiv.Bridge.Int.toBV_eq_ofInt, ← hA']; rfl
    rw [hbv]; exact .int 64 j
  · intro ι
    rw [hw', ← hA']; exact .ptr _ _ (.noprovWild A res sole _)
  · intro ι A' hne h
    rw [hw', ← hA'] at h
    cases h with
    | ptr _ _ hp =>
      have := Equiv.Bridge.ptrRel?_complete hp
      simp only [Equiv.Bridge.ptrRel?, beq_iff_eq] at this
      exact hne this.symm

end Equiv.Whole.PtrOpI2PPairF6

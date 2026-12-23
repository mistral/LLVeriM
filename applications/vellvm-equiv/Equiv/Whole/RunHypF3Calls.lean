import Equiv.Whole.RunHypF3Flags23
/-!
# Step inversion at calls and returns (call pairs)

`RunHypF3Ctl.vstep_instr_inv` inverts a `VStep` at a non-call instruction. The two call pairs of
`ExamplesRunF3` (`ptr_arg.ll`, `call_struct.ll`) also step through a `call` of a defined function
and the callee's `ret`. This file inverts those two steps:

* `vstep_call_inv`: at a `call` instruction (`isCall i = true`), the only step is `VStep.call`.
  The successor's top frame is the entry frame of some definition `dfg` of `q`. Its caller list
  gains the caller's frame after the `call`, and its state is `callSt s1 dfg args`.
* `vstep_ret_inv`: at the end of a frame whose terminator is a `ret`, with a caller `c`, the only
  step is `VStep.ret`. The successor is `c`'s frame in the state the `call`'s continuation
  reaches from `retSt c.st s2 fm`.

`vstep_call_inv` does **not** fix `dfg` from the instruction: `VStep.call` ties the callee to the
call only through `lookup_defn fv F` and the global environment (module docstring of
`RunHypF3`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.EOU
open Equiv.Whole.RunHypF3Ctl
open Equiv Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
namespace Equiv.Whole.RunHypF3Calls
open Equiv.Whole.RunHypF3Flags23 (size_eq_of_find)

/-- **A call instruction's only step is `VStep.call`**: the successor is the entry frame of a
definition `dfg` of `q`, over the caller's frame after the `call`. -/
theorem vstep_call_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hic : isCall i = true) (h : VStep q F ⟨fr, cs, s, log⟩ y) :
    ∃ (s1 : FusedS) (dt : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop Unit) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp),
      y = ⟨entryFrm dfg b0 (some (callVa s1)), ⟨{ fr with code := c }, kV, s1⟩ :: cs,
        callSt s1 dfg args, log⟩ ∧
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : Unit → CFGtop T, TauTo (r.run (ITree.bind (denote_instr i fr.va) k) s)
          (r.run (Vis (.inl1 (Call dt cc fv args)) (fun y => ITree.bind (kV y) k)) s1)) ∧
      lookup_defn fv F = some (denote_function dfg) ∧
      dfg ∈ q.m_definitions ∧ Maps.lookup (dc_name (df_prototype dfg)) s.2.2 = some fv ∧
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 := by
  cases h with
  | instr _ i' c' _ _ _ _ _ hc' hi' =>
    rw [hc] at hc'; cases hc'; rw [hic] at hi'; cases hi'
  | call _ i' c' _ _ s1 _ dt cc fv args kV dfg b0 hc' _ hr hl hm hn hb =>
    rw [hc] at hc'; cases hc'
    exact ⟨s1, dt, cc, fv, args, kV, dfg, b0, rfl, hr, hl, hm, hn, hb⟩
  | jump _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | ret _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

/-- **A `ret` with a caller steps only by `VStep.ret`**: back to the caller's frame, with the
`call`'s continuation run from `retSt`. -/
theorem vstep_ret_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {c : VCaller} {cs : List VCaller}
    {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = []) (iid : instr_id) (dt : dtyp) (op : exp dtyp) (md : List (metadata dtyp))
    (ht : fr.term = ((iid, TERM_Ret (dt, op)), md)) (h : VStep q F ⟨fr, c :: cs, s, log⟩ y) :
    ∃ (v : dvalue) (s2 s3 : FusedS) (fm : Frame),
      y = ⟨c.frm, cs, s3, log⟩ ∧ RunsTo F (denote_terminator fr.term) s (.inr v) s2 ∧
      s2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc c.st.1.state_memory_stack.Memory_stack_frame_stack fm ∧
      RunsTo F (c.kV (.inr v)) (retSt c.st s2 fm) () s3 := by
  cases h with
  | instr _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
  | jump _ _ _ _ _ _ _ _ _ hj => rw [ht] at hj; exact (ret_term_not_jump _ _ _ _ _ _ _ hj).elim
  | ret _ _ _ _ s2 s3 _ v fm _ hr hfs hk => exact ⟨v, s2, s3, fm, rfl, hr, hfs, hk⟩

/-- **A pinned call step enters the definition the instruction names** (`CallPin`): the
successor is the entry frame of the definition `dfg` of `q` named by the instruction, with its
operands' values from `s`, over the caller's frame with continuation `callPost`. -/
theorem vstepN_call_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hic : isCall i = true) (h : VStepN q F ⟨fr, cs, s, log⟩ y) :
    ∃ (id : instr_id) (dt : dtyp) (argsE : List ((dtyp × exp dtyp) × List param_attr))
        (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
        (dvs : List dvalue) (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp),
      i = ((id, INSTR_Call (dt, EXP_Ident (ID_Global (dc_name (df_prototype dfg)))) argsE anns obs), md) ∧
      dfg ∈ q.m_definitions ∧
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
      Equiv.Corr.Forall2 (fun (p : (dtyp × exp dtyp) × List param_attr) (dv : dvalue) =>
        EvalTo F (some p.1.1) p.1.2 s dv) argsE dvs ∧
      y = ⟨entryFrm dfg b0 (some (callVa s)),
        ⟨{ fr with code := c }, Equiv.Sim.Call.callPost id dt anns md, s⟩ :: cs,
        callSt s dfg (Equiv.Sim.Call.callArgs argsE dvs), log⟩ :=
  h.2 i c hc hic

/-! ## The entry of a module with several definitions

`RunHypF3Pairs.main0_entry` for a module with any number of definitions: the
`@main` definition `df` is the only one named `main`, and the bounds are in terms of the pinned
provenance `P = 2 + |module|`. The body starts with keys `< 16 P + 13` and at most `8 P + 12`
live bytes (the varargs block of `mainArgs`, 12 bytes at alignment 1, over `EntryPin`'s bounds). -/

open Vellvm.Utils.IntMaps in
theorem mainN_entry {q : mcfg dtyp} {df : definition dtyp (cfg dtyp)} {b0 : block dtyp}
    (hmain : ∀ d ∈ q.m_definitions, dc_name (df_prototype d) = Name (string.ofString "main") → d = df)
    {P : Nat} (hP : 2 + q.m_definitions.length + q.m_declarations.length + q.m_globals.length = P)
    (hfind : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 0) {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry q F fv a s0 x0) (hpin : EntryPin q s0)
    (hpa : ArgsPin a) : ∃ va s, x0 = ⟨entryFrm df b0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 16 * (P : Int) + 13) ∧
      vlive s.1 ≤ 8 * P + 12 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hdf', hn', -, hb, hcomb, hA, hS, rfl⟩ := hVE
  have e : df' = df := hmain df' hdf' hn'
  subst df'
  rw [hfind] at hb; cases hb
  have hc : combine_lists_varargs (df_args df) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    generalize df_args df = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  -- the entry bounds
  have hprov : s0.1.state_provenance.toNat ≤ P := by
    have := hpin.2; omega
  obtain ⟨μ, hV⟩ := hpin.1
  have hlive : vlive s0.1 ≤ 8 * P := by
    have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
  have hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((P : Nat) : Int) := by
    intro k hk; have := hpin.key_lt k hk; rw [hP] at this; exact this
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
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) P 1 (by decide) hkeys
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
  · show vlive σ2 ≤ 8 * P + 12
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 8 * P := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

end Equiv.Whole.RunHypF3Calls

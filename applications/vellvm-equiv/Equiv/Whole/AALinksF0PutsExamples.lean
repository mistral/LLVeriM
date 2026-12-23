import Equiv.Whole.AALinksF0Puts
import Equiv.Whole.PutsF4Global
import Equiv.Whole.AARelocObsLoggedExamples

/-!
# Rule 6 for `AALinksF0Puts` at a reached `@puts` head

`putsglobal.ll` (`@s = c"hi\00"`, `@main` calls `puts(@s)`). Its reached positions in F6's machine
are `@main`'s entry, whose head is `puts(@s)`, and the end of its block (`PutsF4Examples.gpos_steps`
over `reach4_of_reach6`).

* `global_head`: at a reached `puts(@s)` head (one exists at `F0 globalP`:
  `AALinksF0PutsRunHyp.global_puts_reached_F0`), the argument evaluates to `(addr, some [aid])`, and
  `@s`'s three bytes `h`, `i`, `\0` are at `addr + j` with owner `aid`.
* **Instance** `putsArgSingle_global`: `PutsArgSingle globalP F` at every `F`, the named premise of
  `hPuts_F0`, at a program that does call `puts`.
* **Instance** `putsScanOk_global`: `PutsScanOk E globalP F` at every `E` and `F`. The scan reads
  `@s`'s bytes, and they are integer bytes, so no scanned byte is a pointer byte.
* **Instance** `putsByteOwned_global`: `PutsByteOwned` there, through `putsByteOwned_of_single`.
* **Mutation** `putsArgSingle_needed`: a wildcard `puts` argument `(8, none)` at a state whose only
  byte is a pointer byte owned by an unlogged allocation `5`. The guard, the `i8` load at `sp` (`hk`)
  and the byte's non-wildcard owner (`hown`) all hold, `PutsArgSingle`'s conclusion fails, and so does
  `PutsByteOwned`'s (owner `5` is not in `logG`). So `PutsArgSingle` is needed by
  `putsByteOwned_of_single`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.AALinksF0PutsExamples

open Equiv.Whole.PutsF4Examples

theorem inF6_global : Equiv.Fragment.InF6 globalP := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`putsglobal.ll`'s reached one-argument call head is `puts(@s)` at `@main`'s entry**: the
argument is `@s` at `ptr`, it evaluates to `(addr, some [aid])`, and `@s`'s bytes are at `addr + j`
(`j < 3`) with owner `aid` (the proof of `putsDefined_global`). -/
theorem global_head {F : FTab} {x : VPos} (hR : GlueF4.Reach4 globalP F x)
    {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp} {e : exp dtyp}
    {pa : List param_attr} {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)}
    {md : List (metadata dtyp)} {cc : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: cc) :
    ∃ addr aid, t = DTYPE_Base DTYPE_Pointer ∧ e = EXP_Ident (ID_Global sId) ∧
      EvalTo F (some t) e x.st (Equiv.Ops.vptr (addr, some [aid])) ∧
      ∀ (j : Nat) (hj : j < 3), read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (addr.toInt + j)) =
        some (bsS[j]'(by rw [bsS_len]; exact hj), some aid) := by
  obtain ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, -⟩ := hR
  have hV : Equiv.Ops.MemInvInitF4.VPre (lower globalP) s0 :=
    hp.vpre (by rw [lower_global, global_globs]; exact List.cons_ne_nil _ _)
  obtain ⟨hH, hAB⟩ := holds_of_vpre modF4_global hba_global hV
  have he' := he
  rw [lower_global] at he'
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, hal, hst, rfl⟩ := he'
  rw [global_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [global_find] at hfind
  cases hfind
  have hG := hH globalG (by rw [lower_global, global_globs]; exact List.mem_singleton_self _)
  rw [global_ini s0] at hG
  obtain ⟨addr, aid, hsl, hbytes⟩ := hG
  have hpos := gpos_steps (x0 := ⟨entryFrm globalDf globalB0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩)
    rfl rfl rfl (.inl rfl) hs
  rcases hpos with rfl | ⟨hc', -, -⟩
  · obtain ⟨md', hcode⟩ := global_code
    simp only [entryFrm] at hc
    rw [hcode] at hc
    simp only [List.cons.injEq] at hc
    obtain ⟨h1, -⟩ := hc
    cases h1
    refine ⟨addr, aid, rfl, rfl, ?_, ?_⟩
    · intro T O r _ k
      rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
      exact (r.gread sId _ _ _ (globalG_id ▸ hsl)).trans (.of_eq (by simp only [ITree.bind_ret_l]))
    · intro j hj
      have hb := hbytes j (by rw [bsS_len]; exact hj)
      exact byte_keep_va s0 _ _ (dt_nv _) hal hst _ _ _ hb (hAB _ _ _ hb)
  · rw [hc'] at hc; cases hc

/-- **Instance** (rule 6): `PutsArgSingle` at every table of
`putsglobal.ll`, i.e. at any `puts(@s)` head. That head is reached at `F0 globalP`:
`AALinksF0PutsRunHyp.global_puts_reached_F0`. -/
theorem putsArgSingle_global (F : FTab) : AARelocObsLogged.PutsArgSingle globalP F := by
  intro x hR _ iid dt f t e pa anns obs md cc hc fv _ _ _ sp he
  obtain ⟨addr, aid, rfl, rfl, hev, -⟩ := global_head (F6.reach4_of_reach6 hR) hc
  have hsp := RunHypF3Reach.EvalTo.det he hev
  cases hsp
  exact ⟨aid, rfl⟩

/-- `@s`'s bytes are integer bytes: none carries an allocation id. -/
theorem bsS_noPtr (j : Nat) (hj : j < 3) (pp : Vellvm.Semantics.Interfaces.Pointer.ptr) (idx : N) :
    bsS[j]'(by rw [bsS_len]; exact hj) ≠ BYTE_Pointer pp idx := by
  have e3 := bsS_eq'
  match j, hj with
  | 0, _ => simp only [e3]; intro h; cases h
  | 1, _ => simp only [e3]; intro h; cases h
  | 2, _ => simp only [e3]; intro h; cases h

set_option maxRecDepth 10000 in
/-- **Instance** (rule 6): `PutsScanOk E` at every exemption `E` and table of `putsglobal.ll`. The
scanned bytes are `@s`'s (`k < 3`: the prefix `h`, `i` is non-zero and byte `2` is `\0`), and they are
integer bytes, so the byte at `k` is never a pointer byte. -/
theorem putsScanOk_global (E : N → Prop) (F : FTab) : PutsStrF6.PutsScanOk E globalP F := by
  intro x hR _ iid dt f t e pa anns obs md cc hc fv _ _ _ sp he k hpre _ _ pp idx aid' hrd
  obtain ⟨addr, aid, rfl, rfl, hev, hbytes⟩ := global_head (F6.reach4_of_reach6 hR) hc
  have hsp := RunHypF3Reach.EvalTo.det he hev
  cases hsp
  have hload : ∀ j n (hj : j < 3), bsS[j]'(by rw [bsS_len]; exact hj) = cb n →
      RunsTo F (GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j)) x.st
        (DVALUE_Base (DVALUE_I 8 (cbv n))) x.st := by
    intro j n hj hn
    have hb := hbytes j hj
    rw [hn] at hb
    intro T O r hr K; exact load_cb F x.st addr aid j n hb r hr K
  by_cases hk3 : k < 3
  · have hb := hbytes k hk3
    have hrd' : read_byte_raw_mem (Equiv.Ops.memV x.st.1) (Z.ofInt (addr.toInt + k)) =
        some (BYTE_Pointer pp idx, aid') := hrd
    rw [hb] at hrd'
    injection hrd' with h
    injection h with h1 _
    exact absurd h1 (bsS_noPtr k hk3 pp idx)
  · obtain ⟨b, hb, hnz⟩ := hpre 2 (by omega)
    have h2 : bsS[2]'(by rw [bsS_len]; omega) = cb 0 := by simp only [bsS_eq']; rfl
    have := (RunHypF3Reach.RunsTo.det hb (hload 2 0 (by omega) h2)).1
    cases this
    rw [z0] at hnz; cases hnz

/-- **Instance**: `PutsByteOwned` on `putsglobal.ll` at every table, as the lemma
`putsByteOwned_of_single` at `putsArgSingle_global`. -/
theorem putsByteOwned_global (F : FTab) : AARelocObsLogged.PutsByteOwned globalP F :=
  AARelocObsLogged.putsByteOwned_of_single inF6_global (putsArgSingle_global F)

/-! ## Mutation: `PutsArgSingle` is needed

At a `puts` head whose argument has the wildcard provenance (`sp = (8, none)`), the `i8` load at `sp`
runs whatever the byte's owner, so the scanned byte may belong to an unlogged allocation (`5`) and
hold a pointer (into `3`). Everything `PutsByteOwned` asks of the head holds there except
`PutsArgSingle`'s conclusion, and `PutsByteOwned`'s conclusion fails. -/

/-- A pointer byte (fragment `0` of a pointer into allocation `3`). -/
def pb : Vellvm.Semantics.MemoryBytes.memory_byte :=
  .BYTE_Pointer (Z.ofInt 4, some [N.ofNat 3]) (N.ofNat 0)

/-- The state whose only byte, at address `8`, is `pb`, owned by allocation `5`; no locals. -/
def stPB : FusedS :=
  (Equiv.Ops.VState.setMem Vellvm.Semantics.Interfaces.Memory.initial_state
      (set_byte_raw_mem (Memory_stack_memory (state_memory_stack
        Vellvm.Semantics.Interfaces.Memory.initial_state)) (Z.ofInt 8) (pb, some (N.ofNat 5))),
    (PutsStrF6Examples.stWith pb).2)

theorem readPB :
    read_byte_raw_mem (F6.vmem stPB.1) (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) =
      some (pb, some (N.ofNat 5)) := by
  simp only [stPB, F6.vmem, Equiv.Ops.VState.setMem, read_byte_raw_mem, set_byte_raw_mem,
    Equiv.Bridge.IM_find_add']
  simp [Equiv.Bridge.Num.Z_ofInt_toInt]

set_option maxRecDepth 10000 in
/-- The `i8` load through the wildcard pointer `(8, none)` runs at `stPB`. -/
theorem wild_runs (F : FTab) : ∃ d, RunsTo F
    (GlueF4.strByteLoad (Z.ofInt 8, none) (Z.of_nat 0)) stPB d stPB := by
  obtain ⟨d, hd⟩ := Equiv.Whole.FnF4AggI64RunHypMem912.load_i8_total pb
  refine ⟨d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F _ _ 0 _ d ?_⟩
  have e : Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int)) = Z.ofInt 8 := by
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  have hb := readPB
  rw [e] at hb ⊢
  have hs : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8)) =
      N.ofNat 1 := by with_unfolding_all rfl
  have hr : Equiv.Ops.runMemE (Read_byte (Z.ofInt 8, none)) stPB.1 = .raise_ret (stPB.1, pb) := by
    simp only [F6.vmem, read_byte_raw_mem] at hb
    simp [Read_byte, read_byte_raw, read_byte_raw_mem, Equiv.Ops.runMemE, hb,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, Pure.pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance,
      Vellvm.Semantics.Interfaces.Provenance.access_allowed,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]
  have hp1 : (List.range (N.ofNat 1).toNat).map
      (fun j : Nat => (Z.ofInt ((Z.ofInt 8).toInt + j), (none : Option (List N)))) =
      [(Z.ofInt 8, none)] := by
    rw [show (N.ofNat 1).toNat = 1 from rfl]
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  have hrb : Equiv.Ops.runMemE (read_bytes (Z.ofInt 8, none) (N.ofNat 1)) stPB.1 =
      .raise_ret (stPB.1, [pb]) := by
    simp only [read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift,
      Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq, hp1]
    show Equiv.Ops.runMemE (Vellvm.Utils.ListUtil.map_monad_acc.loop _ [] _) _ = _
    show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      (Vellvm.Semantics.Interfaces.Memory.read_byte _) _) _ = _
    rw [Equiv.Ops.runMemE_bind, show Vellvm.Semantics.Interfaces.Memory.read_byte
      (Z.ofInt 8, none) = Read_byte (Z.ofInt 8, none) from rfl, hr]
    rfl
  have hl : Equiv.Ops.runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
      (Equiv.Ops.vptr (Z.ofInt 8, none)))) stPB.1 =
      Bind.bind (Equiv.Ops.runMemE (read_bytes (Z.ofInt 8, none)
        (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8)))) stPB.1)
        (fun r => (fun v => (r.1, v)) <$> memory_bytes_to_dvalue r.2 (DTYPE_Base (DTYPE_I 8))) := by
    simp only [handle_memoryM, read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind,
      Equiv.Ops.runMemE_lift]
    rfl
  rw [Equiv.Ops.memM_interp_eq_runMemE, hl, hs, hrb]
  show Vellvm.Semantics.LLVMEvents.EOU_to_itree ((fun v => (stPB.1, v)) <$>
    memory_bytes_to_dvalue [pb] (DTYPE_Base (DTYPE_I 8))) = _
  rw [hd]; rfl

/-- **Mutation** (rule 6 for `PutsArgSingle`): at a position whose state is `stPB`
and whose log is empty (no globals), with `puts`' argument `sp = (8, none)` (wildcard, so
`PutsArgSingle`'s conclusion `∃ aid, sp.2 = some [aid]` fails), every other input of
`PutsByteOwned`'s body (not `PutsByteOwned p F` at a program: the position is not a reached
`call @puts` head) holds at `k = 0`: the guard `LogClosedAt`, the empty prefix, the `i8` load at
`sp` runs (`hk`), the byte's owner is not the wildcard (`hown`), and the byte is a pointer byte. Its
body's conclusion fails: the owner `5` is not in `logG`. So `putsByteOwned_of_single` needs
`PutsArgSingle`. -/
theorem putsArgSingle_needed (q : Vellvm.Syntax.CFG.mcfg dtyp) (hq : q.m_globals = []) (F : FTab)
    (x : VPos) (hst : x.st = stPB) (hlog : ∀ a, x.log a = none) :
    AALogClosed.LogClosedAt q x ∧
    ¬ (∃ aid, ((Z.ofInt 8, none) : Equiv.Bridge.VPtr).2 = some [aid]) ∧
    (∃ d, RunsTo F (GlueF4.strByteLoad (Z.ofInt 8, none) (Z.of_nat 0)) x.st d x.st) ∧
    (∀ mb aid', read_byte_raw_mem (F6.vmem x.st.1)
      (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) = some (mb, aid') → aid'.isSome) ∧
    read_byte_raw_mem (F6.vmem x.st.1) (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) =
      some (BYTE_Pointer (Z.ofInt 4, some [N.ofNat 3]) (N.ofNat 0), some (N.ofNat 5)) ∧
    ¬ (∃ a0, some (N.ofNat 5) = some a0 ∧ (GlueF4.logG q x a0).isSome = true) := by
  have hrd : read_byte_raw_mem (F6.vmem x.st.1) (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) =
      some (pb, some (N.ofNat 5)) := by rw [hst]; exact readPB
  have hns : ¬ (∃ aid, ((Z.ofInt 8, none) : Equiv.Bridge.VPtr).2 = some [aid]) := by
    rintro ⟨_, h⟩; cases h
  have hk : ∃ d, RunsTo F (GlueF4.strByteLoad (Z.ofInt 8, none) (Z.of_nat 0)) x.st d x.st := by
    rw [hst]; exact wild_runs F
  refine ⟨(AARelocObsLoggedExamples.putsObs_unowned_closed q x hq (a := N.ofNat 3) ?_ ?_ (hlog _)).1,
    hns, hk, ?_, hrd, ?_⟩
  · intro i v hv
    rw [hst] at hv
    simp [stPB, PutsStrF6Examples.stWith, locals, Maps.lookup] at hv
    unfold RM.find RM.empty at hv; simp [Std.TreeMap.get?_eq_getElem?] at hv
  · intro z mb aid0 _ _; exact hlog _
  · intro mb aid' h; rw [hrd] at h; cases h; rfl
  · rintro ⟨a0, h, hs⟩
    cases h
    simp [GlueF4.logG, hlog, GlueF4.globalLogE, hq] at hs

/-- `putsArgSingle_needed`'s position exists: any position with `stPB` and the empty log. -/
theorem putsArgSingle_needed_inst (q : Vellvm.Syntax.CFG.mcfg dtyp) (hq : q.m_globals = []) (F : FTab)
    (x0 : VPos) : AALogClosed.LogClosedAt q { x0 with st := stPB, log := fun _ => none } :=
  (putsArgSingle_needed q hq F { x0 with st := stPB, log := fun _ => none } rfl (fun _ => rfl)).1


end Equiv.Whole.AALinksF0PutsExamples

import Equiv.Differences.D0044
import Equiv.Differences.D0050
import Equiv.Differences.Vellvm.D0044
import Equiv.Ops.InitModuleNoOom
import Equiv.Whole.Defs
import Equiv.Whole.UBFreeF4AlignLUBFree

/-!
# D-0044: E3 for every oracle on (b) and (d), and the control

D-0044 (DIFFERENCES.md) is a zero-byte `load`/`store` through a dead, out-of-bounds or null
pointer: Vellvm accesses no byte and returns `i32 0`, LLVM2Lean refuses the access. The E3 replay
(`Equiv.Whole.E3`) at one oracle does not prove that no oracle reaches Vellvm's end. This module
proves it for every oracle:

* `not_E3_d`: (d), `load {}, ptr null` then `store [0 x i32] zeroinitializer, ptr null`. The
  null test of `Mem.check` reads no address, so the first access is UB "null pointer dereference"
  at every oracle.
* `not_E3_b`: (b), `store [0 x i32] zeroinitializer` at `alloca i32` + 8. When the `alloca` fails
  (an oracle that answers out of memory) the call ends in that error; when it succeeds the store is
  8 bytes into a 4-byte block, which `checkZero`'s `zeroRefused` refuses (`B.store_err`). Either
  way the run does not return.
* `E3_ctl` (rule 6): on D-0044-ctl.ll (zero-size accesses at an `alloca i32`'s start and one past
  its end) E3 holds at `Orc.zero`, so `not_E3_b`/`not_E3_d` turn on the refused access.

Vellvm's side is `ObsV (runV …)` of each program, proved by `vstep` (`obs_runV_b`, `obs_runV_d`,
`obs_runV_ctl`). The generic step is `not_E3_of_noRet`: if LLVM2Lean's run from the start never
ends in `ret`, no oracle agrees with a Vellvm `ret`. `End.Agree` ignores UB reasons, so this is
stated on "not `ret`", not on a reason.

(a) (`malloc`, `free`, `load {}`) and (c) (`store {}` through a returned callee's `alloca`) are
proved in `D0044E3ac` (`not_E3_a`, `not_E3_c`).
-/

section VSide
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv Equiv.Whole Equiv.Sim Equiv.Sim.Examples
open Equiv.Differences.Vellvm.D0044
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option linter.unusedSimpArgs false

namespace Equiv.Differences.D0044E3
open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
theorem conv_linked_d :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0044_d] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_d)) := by
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp only [D0044_d, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, metadata_defs, callee_attrs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
theorem obs_runV_d : ObsV (runV D0044_d) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_linked_d, conv_D0044_d, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
theorem conv_linked_b :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0044_b] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_b)) := by
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp only [D0044_b, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, metadata_defs, callee_attrs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
theorem obs_runV_b : ObsV (runV D0044_b) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_linked_b, conv_D0044_b, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
theorem conv_linked_ctl :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0044_ctl] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_ctl)) := by
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp only [D0044_ctl, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, metadata_defs, callee_attrs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
theorem obs_runV_ctl : ObsV (runV D0044_ctl) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_linked_ctl, conv_D0044_ctl, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.D0044E3
end VSide

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Sim.InstrF4Mem (blockStep_load4_err blockStep_store4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (blockStep_alloca1_err)

namespace Equiv.Differences.D0044E3
set_option maxRecDepth 100000

/-- `initModule` of a module with no global and no kernel returns, with no live byte. -/
theorem init_ret0 {m : Module} (hk : m.kernels = []) (hg : m.globals = #[]) (o : Orc) :
    ∃ s₁, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), s₁) ∧
      Equiv.Ops.PlaceOk.liveBytes s₁.mem ≤ 0 := by
  letI : Who := Who.main
  obtain ⟨u, s1, h, hl⟩ := Equiv.Ops.InitModuleNoOom.initModule_QT (m := m) hk
    (by simp [hg]) (by simp [hg]) (by simp [hg]) 0 (by simp [hg, Equiv.Ops.InitModuleNoOom.gsum])
    o St.init (Nat.le_of_eq Equiv.Ops.InitModuleNoOom.liveBytes_init)
  exact ⟨s1, h, by simpa [hg, Equiv.Ops.InitModuleNoOom.gsum] using hl⟩

theorem heval0 {m : Module} (hg : m.globals = #[]) : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
    ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
  simp [hg]

namespace D
open Equiv.Differences.D0044 (progD)

theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule progD : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l s₂, (haveI : Who := Who.main; (Module.call {} progD ⟨.fn 0, [], [], {}⟩).run o s₁) =
      .ret l (.error (.ub "null pointer dereference"), s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval0 rfl) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval0 rfl) hrun
  rw [run_call_fn (fn := progD.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 progD.funcs[0] s₁ (by decide +kernel) hA
  generalize enterSt {} 0 (progD.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hb' : (blockStep (fnBody {} progD (Module.call {} progD) 0 progD.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} progD (Module.call {} progD) 0 progD.funcs[0] 0
        (.ret (some (.const (.int 32 0#32)))) #[]
        [.load (.struct false []) (.const (.null 0)) 1 false {} none {},
         .store (.arr 0 (.int 32)) (.const (.zero (.arr 0 (.int 32)))) (.const (.null 0)) 4 false none {}])).run o s := by
    rw [fnBody_insts (b := progD.funcs[0].blocks[0]) rfl]; rfl
  have hv : s.mem.loadU (.struct false []) (.val Ptr.null) (alignOr (.struct false []) 1) =
      .error (.ub "null pointer dereference") := by
    have h1 : (Ty.struct false []).storable = true := by decide
    simp [Mem.loadU, Mem.deref, Mem.check, Ptr.null, h1, bind, Except.bind, Mem.ub]
  rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ Ptr.null o s hAs (EvalsTo.of_pure (by simp)) _ hv] at hb'
  exact ⟨_, _, runBM_error (b := progD.funcs[0].blocks[0]) rfl
    (by rw [← hb', fnBody_insts (b := progD.funcs[0].blocks[0]) rfl]; rfl)⟩

theorem noRet (o : Orc) :
    ∃ l r s, runL progD 0 (pure []) o = .ret l (r, s) ∧ ∀ v, r ≠ .ok (.ret v) := by
  obtain ⟨s₁, hi, -⟩ := init_ret0 (m := progD) rfl rfl o
  obtain ⟨l, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc),
    fun v h => by cases h⟩

end D

namespace B
open Equiv.Differences.D0044 (progB)

theorem gepM [Who] (o : Orc) (s : St) (q : Ptr) :
    Equiv.Ops.runMG o (gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.val q)
      [⟨64, .val 8#64⟩] 0) s =
      .ok (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 8) }) := by
  have := Equiv.Ops.gep_noflags (.int 8) (.val q) [⟨64, .val 8#64⟩] o s
  rw [this]
  have hb : Equiv.Ops.idxBits [⟨64, PVal.val 8#64⟩] = some [(8, true, true)] := by decide
  have ht : Equiv.Ops.termsE (Ty.int 8) [8] = .ok [8] := by decide
  have hu : Equiv.Ops.termsE (Ty.int 8) [8 % 2 ^ 64] = .ok [8] := by decide
  simp only [hb, List.map_cons, List.map_nil, ht, hu]
  rfl

/-- A zero-size access past the end of a live block is refused (`checkZero`: misaligned, or
`zeroRefused`'s `size < off`). -/
theorem check_zero_past {m : Mem} {q : Ptr} {k : BlockMeta} {a : Nat} {acc : Mem.Access}
    (hk : m.meta? q.blk = some k) (hs : k.size < q.off.toNat) :
    ∀ k', m.check q 0 a acc ≠ .ok k' := by
  intro k' h
  by_cases hq0 : q.blk = 0
  · simp [Mem.check, hq0, Mem.ub] at h
  have hz : Mem.zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ q acc := .inr (.inr (.inl hs))
  simp only [Mem.check, hq0, ite_false, hk, ite_true] at h
  unfold Mem.checkZero at h
  split at h
  · simp [Except.map] at h
  · simp [Except.map] at h

theorem store_err {m : Mem} {q : Ptr} {k : BlockMeta} {t : Ty} {v : Val} {a : Nat} (ht : t.storeSize = 0)
    (hk : m.meta? q.blk = some k) (hs : k.size < q.off.toNat) :
    ∃ e, m.store t (.val q) v a = .error e := by
  cases h : m.store t (.val q) v a with
  | error e => exact ⟨e, rfl⟩
  | ok m' =>
    exfalso
    simp only [Mem.store, Mem.deref, bind, Except.bind, ht] at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    rename_i k' hc
    exact check_zero_past hk hs k' hc

theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule progB : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} progB ⟨.fn 0, [], [], {}⟩).run o s₁) =
      .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval0 rfl) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval0 rfl) hrun
  rw [run_call_fn (fn := progB.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 progB.funcs[0] s₁ (by decide +kernel) hA
  generalize enterSt {} 0 (progB.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hfin : ∀ l e s', (blockStep (fnBody {} progB (Module.call {} progB) 0 progB.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} progB (Module.call {} progB) 0 progB.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := progB.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := progB.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} progB (Module.call {} progB) 0 progB.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} progB (Module.call {} progB) 0 progB.funcs[0] 0
        (.ret (some (.const (.int 32 0#32)))) #[]
        [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 0)
           [(64, .const (.int 64 8#64))] 0,
         .store (.arr 0 (.int 32)) (.const (.zero (.arr 0 (.int 32)))) (.loc 1) 4 false none {}])).run o s := by
    rw [fnBody_insts (b := progB.funcs[0].blocks[0]) rfl]; rfl
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} progB (Module.call {} progB) 0 progB.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    exact ⟨_, _, _, hfin _ _ _ (hb'.trans h)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} progB (Module.call {} progB) 0 progB.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    obtain ⟨k, hk, hks⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide +kernel
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} progB (Module.call {} progB) 0 progB.funcs[0] 0 _ _ _ _ _ _ _
      (.val q) [⟨64, .val 8#64⟩] o s2 (EvalsTo.of_pure (by simp)) (by simp), gepM] at hb'
    dsimp only at hb'
    have hqo : q.off = 0 := by rw [hq]
    have hz : ((Opd.const (.zero (.arr 0 (.int 32)))).eval
        (((#[] : Env).push (.ptr (.val q))).push (.ptr (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 8) })))
        : M Val) = pure (.agg []) := by rfl
    obtain ⟨e, he⟩ := store_err (m := s2.mem) (t := .arr 0 (.int 32)) (v := .agg []) (a := alignOr (.arr 0 (.int 32)) 4)
      (q := { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + 8) }) (by decide) hk
      (by simp only [hks, hqo]; decide)
    rw [blockStep_store4_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o s2 hA2 hz (EvalsTo.of_pure (by simp))
      (.inr (.inl ⟨_, rfl⟩)) e he] at hb'
    exact ⟨_, _, _, hfin _ _ _ hb'⟩

theorem noRet (o : Orc) :
    ∃ l r s, runL progB 0 (pure []) o = .ret l (r, s) ∧ ∀ v, r ≠ .ok (.ret v) := by
  obtain ⟨s₁, hi, -⟩ := init_ret0 (m := progB) rfl rfl o
  obtain ⟨l, e, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc),
    fun v h => by cases h⟩
end B

open Equiv.Bridge (PtrMap)

theorem obsL_ne_ret {l : List Event} {r : Except Outcome Ret} {s : St}
    (hr : ∀ v, r ≠ .ok (.ret v)) (out : Out) (w : Val) : ObsL (.ret l (r, s)) ≠ .fin out (.ret w) := by
  intro h
  simp only [ObsL] at h
  rcases hev : L.events l with ⟨o, _ | sc⟩ <;> rw [hev] at h <;> simp only [Obs.fin.injEq] at h
  · obtain ⟨-, h⟩ := h
    rcases r with e | x
    · cases e <;> simp [L.finish] at h
    · rcases x with v | _ <;> simp [L.finish] at h; exact hr _ (by rw [h])
  · exact absurd h.2 (by simp)

theorem not_E3_of_noRet {ι : PtrMap} {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    {f : FnId} {v}
    (hs : startL m file = some (f, pure [])) (hV : ObsV (runV p) (.fin {} (.ret v)))
    (hL : ∀ o, ∃ l r s, runL m f (pure []) o = .ret l (r, s) ∧ ∀ v, r ≠ .ok (.ret v)) :
    ¬ E3 ι p m file := by
  rintro ⟨f', args, hs', oV, hV', o, hA⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs').symm
  rw [ObsV.unique hV' hV] at hA
  obtain ⟨l, r, s, hr, hne⟩ := hL o
  rw [hr] at hA
  revert hA
  generalize hob : ObsL (.ret l (r, s)) = ob
  cases ob with
  | div c => simp [Agree]
  | fin out e =>
    cases e <;> simp [Agree, End.Agree]
    exact fun _ _ => obsL_ne_ret hne _ _ hob


/-! ## The statements -/

theorem start_d : startL Equiv.Differences.D0044.progD "D-0044-d.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Differences.D0044.progD.funcs[0]) (by decide +kernel)
    (by rfl) (by rfl)

theorem start_b : startL Equiv.Differences.D0044.progB "D-0044-b.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Differences.D0044.progB.funcs[0]) (by decide +kernel)
    (by rfl) (by rfl)

theorem start_ctl : startL Equiv.Differences.D0044.progCtl "D-0044-ctl.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Differences.D0044.progCtl.funcs[0]) (by decide +kernel)
    (by rfl) (by rfl)

/-- **D-0044 (d)**: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_d (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044_d Equiv.Differences.D0044.progD "D-0044-d.ll" :=
  not_E3_of_noRet start_d obs_runV_d D.noRet

/-- **D-0044 (b)**: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_b (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044_b Equiv.Differences.D0044.progB "D-0044-b.ll" :=
  not_E3_of_noRet start_b obs_runV_b B.noRet

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of D-0044-ctl.ll at `Orc.zero`, in the kernel: `ret 0` with no output. -/
theorem ctl_run0 : Equiv.Differences.D0050.quietRet (Exec.run {} Equiv.Differences.D0044.progCtl
    (Exec.callSetup Equiv.Differences.D0044.progCtl 0 []) Orc.zero (fun _ _ _ => ()) 1000 ()) =
    some (.int 32 (.val 0)) := by decide +kernel

/-- **Rule 6**: on the control D-0044-ctl.ll, E3 holds (both `i32 0` at `Orc.zero`), so
`not_E3_b`/`not_E3_d` turn on the refused zero-size access. -/
theorem E3_ctl (ι : PtrMap) :
    E3 ι Equiv.Differences.Vellvm.D0044.D0044_ctl Equiv.Differences.D0044.progCtl "D-0044-ctl.ll" := by
  refine ⟨0, pure [], start_ctl, _, obs_runV_ctl, Orc.zero, ?_⟩
  obtain ⟨s, hr⟩ := Equiv.Differences.D0050.quietRet_some ctl_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} _ 0 [] Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 0)⟩

end Equiv.Differences.D0044E3

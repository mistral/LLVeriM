import Equiv.Differences.D0044E3
import Equiv.Sim.FreeErrSite
import Equiv.Whole.LibCallL4

/-!
# D-0044 (a) and (c): E3 for every oracle

Vellvm's side, as Vellvm in Lean runs each file (`Whole.runV`, after `link_all`): `ret 0`
(`obs_runV_a`, `obs_runV_c`). LLVM2Lean's side is stated per program as `A.NoRetStmt` /
`C.NoRetStmt` (the run of `main` from `startL` never ends in `ret`, at any oracle), and
`not_E3_a_of` / `not_E3_c_of` turn each into `¬ E3 ι …` for every `ι` (`not_E3_of_noRet`).

* (c) is proved: `not_E3_c`. `C.callee`: `@f`'s `alloca` fails (the call ends in error), or `@f`
  returns a pointer to its frame's block, which its `ret` marks dead. `C.main_call`: the
  `store {}` through that pointer is refused (`checkZero`, a write to a dead block,
  `C.store_dead_err`), whatever the address.
* (a) is proved: `not_E3_a`. `A.main_call`, by the oracle's success draw for `malloc(8)`:
  - the draw fails: `malloc` returns null (`A.mallocSite_null`), `free(null)` is a no-op
    (`HeapSite.freeSite_null_run`), and the `load {}` through null is refused (`A.check_null`);
  - `Mem.malloc` errors: the call ends in error (`A.mallocSite_err`);
  - `malloc` returns `q`: `free(q)` errors (`A.freeSite_err`), or frees the block
    (`HeapSite.freeSite_run`, `A.free_ok_freed`), and `checkZero` refuses the zero-size `load {}`
    from a freed block whatever the address (`A.check_zero_freed`).

Rule 6: the control `E3_ctl` (D-0044-ctl.ll, `ret 0` on both sides) is in `D0044E3.lean`.
-/

section VSide
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Equiv Equiv.Whole Equiv.Sim Equiv.Sim.Examples
open Equiv.Differences.Vellvm.D0044
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Differences.D0044E3

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
/-- (a)'s `mcfg` after Vellvm in Lean's `link_all`. -/
theorem conv_linked_a :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0044] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044)) := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc"))
      (callee_attrs D0044) = some ([], [[]]) := by
    simp only [D0044, vstr]; rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "free"))
      (callee_attrs D0044) = some ([], [[]]) := by
    simp only [D0044, vstr]; rfl
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs D0044 = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp only [D0044, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, h0, h1, metadata_defs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
/-- (a), Vellvm side, as Vellvm in Lean runs the file (`Whole.runV`): `i32 0`. -/
theorem obs_runV_a : ObsV (runV D0044) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_linked_a, conv_D0044, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq,
    Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp, Std.TreeMap.maxKey?_eq_getLast?_keys]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG in
set_option maxRecDepth 10000 in
/-- (c)'s `mcfg` after Vellvm in Lean's `link_all`. -/
theorem conv_linked_c :
    convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [D0044_c] []))) =
      convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS D0044_c)) := by
  simp only [link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp only [D0044_c, vstr, resolve_definition, expand_declaration, resolve_block,
    expand_fn_attrs, resolve_metadata_list, resolve_instr, resolve_terminator, resolve_metadata,
    merge_callee_attrs, expand_annotations, merge_arg_attrs,
    Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find, metadata_defs, callee_attrs,
    attribute_groups, List.map, List.foldl]
  rfl

set_option maxRecDepth 200000 in
/-- (c), Vellvm side, as Vellvm in Lean runs the file: `i32 0`. -/
theorem obs_runV_c : ObsV (runV D0044_c) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 0)))) := by
  unfold runV
  vstep [conv_linked_c, conv_D0044_c, memory_bytes_to_dvalue_array_eq, memory_bytes_to_dvalue_struct_eq, Vellvm.Semantics.MemoryBytes.poison_split, poison_of_dtyp,
    default_dvalue_of_dtyp_base_eq, default_dvalue_of_dtyp_struct_eq, default_dvalue_of_dtyp_array_eq,
    Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base, Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp_i]
  simp only [ObsV_Tau, ObsV_Ret, and_self]

end Equiv.Differences.D0044E3
end VSide

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Bridge (PtrMap)
open Equiv.Sim.InstrF4Mem (blockStep_store4_err blockStep_load4_err EvalsTo)

namespace Equiv.Differences.D0044E3

theorem start_a : startL Equiv.Differences.D0044.progA "D-0044.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Differences.D0044.progA.funcs[0]) (by decide +kernel)
    (by rfl) (by rfl)

theorem start_c : startL Equiv.Differences.D0044.progC "D-0044-c.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := Equiv.Differences.D0044.progC.funcs[1]) (by decide +kernel)
    (by rfl) (by rfl)

/-- (a)'s LLVM2Lean side at every oracle: the run of `main` does not end in `ret`. When `malloc`
fails the `load {}` is through null; when it succeeds, `free` kills the block and the `load {}` is
refused by `checkZero` (dead block). -/
def A.NoRetStmt : Prop :=
  ∀ o, ∃ l r s, runL Equiv.Differences.D0044.progA 0 (pure []) o = .ret l (r, s) ∧
    ∀ v, r ≠ .ok (.ret v)

/-- (c)'s LLVM2Lean side at every oracle: the run of `main` does not end in `ret`. Either `@f`'s
`alloca` fails, or it returns a pointer to its frame's block, which `ret` ends, and the
`store {}` to it is refused by `checkZero` (dead block). -/
def C.NoRetStmt : Prop :=
  ∀ o, ∃ l r s, runL Equiv.Differences.D0044.progC 1 (pure []) o = .ret l (r, s) ∧
    ∀ v, r ≠ .ok (.ret v)

namespace C
open Equiv.Differences.D0044 (progC)
set_option maxRecDepth 100000

/-- `@main`'s call of `@f`. -/
abbrev cC : Call := match progC.funcs[1].blocks[0]!.insts with | [.call c, _] => c | _ => default

/-- A zero-size store to a dead block is refused (`checkZero`'s `zeroRefused`, write to a dead
block). -/
theorem check_zero_dead {m : Mem} {q : Ptr} {k : BlockMeta} {a : Nat}
    (hk : m.meta? q.blk = some k) (hd : k.live = .dead) :
    ∀ k', m.check q 0 a .write ≠ .ok k' := by
  intro k' h
  by_cases hq0 : q.blk = 0
  · simp [Mem.check, hq0, Mem.ub] at h
  have hz : Mem.zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ q .write :=
    .inr (.inl ⟨rfl, .inr (.inl hd)⟩)
  simp only [Mem.check, hq0, ite_false, hk, ite_true] at h
  unfold Mem.checkZero at h
  split at h
  · simp [Except.map] at h
  · simp [Except.map] at h

theorem store_dead_err {m : Mem} {q : Ptr} {k : BlockMeta} {t : Ty} {v : Val} {a : Nat}
    (ht : t.storeSize = 0) (hk : m.meta? q.blk = some k) (hd : k.live = .dead) :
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
    exact check_zero_dead hk hd k' hc

/-- `@f`'s call: its `alloca` fails, or it returns a pointer to its block, dead after the frame's
pop. -/
theorem callee (o : Orc) (s : St) (hact : s.active = [1]) :
    (∃ l e s', (haveI : Who := Who.main; (Module.call {} progC ⟨.fn 0, [], [], {}⟩).run o s) =
      .ret l (.error e, s')) ∨
    (∃ q k s', (haveI : Who := Who.main; (Module.call {} progC ⟨.fn 0, [], [], {}⟩).run o s) =
      .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem.meta? q.blk = some k ∧ k.live = .dead ∧
      s'.accessFree = s.accessFree) := by
  letI : Who := Who.main
  rw [run_call_fn (fn := progC.funcs[0]) rfl rfl (by simp [hact]) (by simp [FrameRoom])]
  generalize hs1 : enterSt {} 0 (progC.funcs[0].attrs.meet {}) s = s1
  have hb' : (blockStep (fnBody {} progC (Module.call {} progC) 0 progC.funcs[0] (0, #[]))).run o s1 =
      (blockStep (instsB {} progC (Module.call {} progC) 0 progC.funcs[0] 0
        (.ret (some (.loc 0))) #[] [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false])).run o s1 := by
    rw [fnBody_insts (b := progC.funcs[0].blocks[0]) rfl]; rfl
  cases hal : (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s1 FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := Equiv.Whole.UBFreeF4AlignLUBFree.blockStep_alloca1_err {} progC (Module.call {} progC) 0 progC.funcs[0] 0 _ #[] _ o s1 _ 4
      rfl (by decide +kernel) e hal
    have h2 := hb'.trans h
    left
    exact ⟨_, _, _, runBM_error (b := progC.funcs[0].blocks[0]) rfl
      (by rw [← h2, fnBody_insts (b := progC.funcs[0].blocks[0]) rfl]; rfl)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} progC (Module.call {} progC) 0 progC.funcs[0] 0 _ #[] _ o s1 _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s1.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s1 FVM.ChoiceKind.int).setMem
      (MemInst.charged s1.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    obtain ⟨k, hk⟩ : ∃ k, s2.mem.meta? q.blk = some k := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]
    obtain ⟨m', hp, hm'⟩ : ∃ m', s2.mem.popFrame = .ok m' ∧
        m'.meta? q.blk = some { k with live := .dead } := by
      have hk2 := hk
      rw [hm2', hm2] at hk2 ⊢
      refine ⟨_, rfl, ?_⟩
      show (Mem.endAll _ _).meta? q.blk = _
      rw [Mem.meta?_endAll, hk2]
      simp [hq]
    have he : (((Opd.loc 0).eval ((#[] : Env).push (.ptr (.val q))) : M Val) >>= fun w =>
        checkAttrs s!"return value of @{progC.funcs[0].name}" progC.funcs[0].retAttrs w).run o s2 =
        .ret [] (.ok (.ptr (.val q)), s2) := by
      have hra : progC.funcs[0].retAttrs = {} := by decide +kernel
      have hev : ((Opd.loc 0).eval ((#[] : Env).push (.ptr (.val q))) : M Val) = pure (.ptr (.val q)) := by
        simp
      rw [hra, hev, pure_bind, checkAttrs_empty_ptr]
      have : (s2.mem.addrOf q).isSome = true := by simp [Mem.addrOf, hk]
      have hg : (getMem : M Mem).run o s2 = .ret [] (.ok s2.mem, s2) := rfl
      simp only [FVM.SemM.run_bind, hg, FVM.T.ret_bind, FVM.T.prepend_nil]
      simp [this]
    have hl := run_leaveU_ret (fn := progC.funcs[0]) (ρ := (#[] : Env).push (.ptr (.val q)))
      (v := .ptr (.val q)) (o := o) rfl rfl rfl rfl rfl hp
    right
    refine ⟨q, _, _, run_runBM_ret (hb'.trans (run_blockStep_ret he hl)), hm', rfl, ?_⟩
    simp only [StG.accessFree, HeapReg.quiet_mem]
    rw [← hs2, ← hs1]; rfl

theorem thenK_err [Who] {α : Type} (l : List Event) (e : Outcome) (s₂ : St)
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    Equiv.Sim.Call.thenK (.ret l (.error e, s₂)) kL = .ret l (.error e, s₂) := by
  unfold Equiv.Sim.Call.thenK; simp

theorem thenK_ret [Who] {α : Type} (l : List Event) (r : Ret) (s₂ : St)
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) :
    Equiv.Sim.Call.thenK (.ret l (.ok r, s₂)) kL = T.prepend l (kL r s₂) := by
  unfold Equiv.Sim.Call.thenK; simp

/-- `@main`'s run: `@f`'s call errors, or the `store {}` through its dead pointer is refused. -/
theorem main_call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule progC : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} progC ⟨.fn 1, [], [], {}⟩).run o s₁) =
      .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval0 rfl) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval0 rfl) hrun
  rw [run_call_fn (fn := progC.funcs[1]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 1 progC.funcs[1] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 1 (progC.funcs[1].attrs.meet {}) s₁ = s at hAs
  have hact : s.active = [1] := by rw [← hs]; simp [enterSt, hQ.1]
  have hfin : ∀ l e s', (blockStep (fnBody {} progC (Module.call {} progC) 1 progC.funcs[1] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} progC (Module.call {} progC) 1 progC.funcs[1]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := progC.funcs[1].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := progC.funcs[1].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} progC (Module.call {} progC) 1 progC.funcs[1] (0, #[]))).run o s =
      (blockStep (instsB {} progC (Module.call {} progC) 1 progC.funcs[1] 0
        (.ret (some (.const (.int 32 0#32)))) #[]
        [.call cC, .store (.struct false []) (.const (.zero (.struct false []))) (.loc 0) 1 false none {}])).run o s := by
    rw [fnBody_insts (b := progC.funcs[1].blocks[0]) rfl]; rfl
  have hC : Equiv.Sim.CallF4.CallF4 (o := o) progC (#[] : Env) cC 0 progC.funcs[0] [] s :=
    { callee := rfl, func := rfl, fty := rfl, varargs := rfl, argAttrs := rfl, attrs := rfl,
      retAttrs := rfl, md := rfl, cc := rfl, fnParams := by decide +kernel, fnRet := by decide +kernel,
      len := rfl,
      eval := by intro j a w ha hw; simp at hw
      plain := by intro w hw; simp at hw }
  obtain ⟨kL, hcall, hkL⟩ := Equiv.Sim.CallF4.blockStep_call4 (cfg := {}) (call := Module.call {} progC)
    (f := 1) (caller := progC.funcs[1]) (lb := 0)
    (k := fun v => instsB {} progC (Module.call {} progC) 1 progC.funcs[1] 0 (.ret (some (.const (.int 32 0#32))))
      ((#[] : Env).push v)
      [.store (.struct false []) (.const (.zero (.struct false []))) (.loc 0) 1 false none {}])
    hC (by decide) (by decide)
  have hb2 := hb'.trans hcall
  rw [show cC.args.map (·.ty) = [] from rfl] at hb2
  rcases callee o s hact with ⟨l, e, s', hc⟩ | ⟨q, k, s', hc, hk, hd, hA'⟩
  · rw [hc, thenK_err] at hb2
    exact ⟨_, _, _, hfin _ _ _ hb2⟩
  · rw [hc, thenK_ret, hkL _ _ (Equiv.Sim.CallF3.plainVS_ptr hk)] at hb2
    have hA2 : s'.accessFree = true := hA'.trans hAs
    have hz : ((Opd.const (.zero (.struct false []))).eval ((#[] : Env).push (.ptr (.val q))) : M Val) =
        pure (.agg []) := by rfl
    obtain ⟨e, he⟩ := store_dead_err (m := s'.mem) (t := .struct false []) (v := .agg [])
      (a := alignOr (.struct false []) 1) (q := q) (by decide) hk hd
    rw [blockStep_store4_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o s' hA2 hz (EvalsTo.of_pure (by simp))
      (.inr (.inl ⟨_, rfl⟩)) e he] at hb2
    simp only [T.prepend_nil] at hb2
    exact ⟨_, _, _, hfin _ _ _ hb2⟩

theorem noRet : NoRetStmt := by
  intro o
  obtain ⟨s₁, hi, -⟩ := init_ret0 (m := progC) rfl rfl o
  obtain ⟨l, e, s₂, hc⟩ := main_call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc),
    fun v h => by cases h⟩

end C

namespace A
section
open Equiv.Ops Equiv.Ops.HeapSite
variable [Who]

/-- **`malloc`'s execution when the oracle's success draw fails** (`o.int … = 1`) and no `errnomem`
excludes writes: it returns null, the memory unchanged (the failing branch `HeapCallExec.mallocExec_run`
excludes). `errnoSet` also stores `ENOMEM` into the running thread's `errno` object
(`Libc.errnoStore`, `IR/Sem/Libc/Base.lean:366-377, 394-402`); `hEn` says there is none
(`errnoHere?` is `none`), as on a module without the `errno` global. -/
theorem mallocExec_null (e : EnvFrame) (dc : Decl)
    (nb : BitVec 64) (o : Orc) (s : St)
    (hfail : o.int (HasTicks.tick s .int) = 1)
    (hE : (e.attrs.mem.errnomem.excludes .write || s.acts.any (·.errnomem.excludes .write)) = false)
    (hEn : s.addrs.errno = none) :
    (Libc.execAlloc {} .malloc e dc [.int 64 (.val nb)] : M Libc.Res).run o s =
      .ret [] (.ok (.ret (.ptr (.val Ptr.null))), HasTicks.bump (HasTicks.bump s .int) .int) := by
  unfold Libc.execAlloc Libc.natArg Libc.heapAlloc Libc.allocOk Libc.allocSucceeds Libc.heapFits
  simp only [Val.asInt_int, bind_assoc, pure_bind, access_mem, memAccess_malloc]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, SemM.run_choose]
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, run_liftMem]
  have hm : (HasTicks.bump (HasTicks.bump s ChoiceKind.int) ChoiceKind.int).mem = s.mem := rfl
  simp only [Orc.get, hm, show (o.int (HasTicks.tick s ChoiceKind.int) != 1 && true) = false by
    simp [hfail]]
  simp only [Mem.malloc, Bool.not_false, Bool.true_or, ↓reduceIte, T.ret_bind, T.prepend_nil]
  simp [Libc.errnoSet, Libc.isNullVal, Libc.isNullArg]
  have hE1 : e.attrs.mem.errnomem.excludes Access.write = false := by simp_all
  have hE2 : ∀ x ∈ s.acts, x.errnomem.excludes Access.write = false := by
    intro x hx; simp only [Bool.or_eq_false_iff, List.any_eq_false] at hE; simpa using hE.2 x hx
  rw [SemM.run_bind, run_get]
  simp only [T.ret_bind, T.prepend_nil]
  have : ¬ (¬nb.toNat = 0 ∧ (e.attrs.mem.errnomem.excludes Access.write = true ∨
      ∃ x, x ∈ ((HasTicks.bump (HasTicks.bump s ChoiceKind.int) ChoiceKind.int).setMem s.mem).acts ∧
        x.errnomem.excludes Access.write = true)) := by
    rintro ⟨-, h | ⟨x, hx, h⟩⟩
    · simp [hE1] at h
    · have := hE2 x hx; simp [this] at h
  simp only [this, ↓reduceIte]
  split
  · rfl
  · have hn : Libc.errnoHere? ((HasTicks.bump (HasTicks.bump s ChoiceKind.int)
        ChoiceKind.int).setMem s.mem) = none := by
      simp only [Libc.errnoHere?]; split
      · exact hEn
      · rfl
    simp only [Libc.errnoStore, map_eq_pure_bind, bind_assoc]
    rw [SemM.run_bind, run_get]
    simp only [T.ret_bind, T.prepend_nil, hn]
    rfl

/-- **`malloc`'s environment step on a failing draw**: null, memory and activations unchanged (the
null direction of `HeapSite.malloc_env_ok`). -/
theorem malloc_env_null (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hfail : o.int (HasTicks.tick s .int) = 1)
    (hE : s.acts.any (·.errnomem.excludes .write) = false) (hEn : s.addrs.errno = none) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val Ptr.null))))), s') ∧ s'.mem = s.mem ∧
      s'.acts = s.acts ∧ s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  have hE' : (e.attrs.mem.errnomem.excludes .write ||
      (pushed e.attrs s).acts.any (·.errnomem.excludes .write)) = false := by
    simp only [pushed, ha.mem]
    show (false || ((e.attrs.envAct _).errnomem.excludes .write || s.acts.any _)) = false
    rw [hE]
    simp only [FnAttrs.envAct, ha.mem]
    rfl
  have hx := mallocExec_null e dc nb o (pushed e.attrs s) hfail hE' hEn
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude e dc nb o s ha hargs hpa hK, withLimits, exitLimits, Libc.Res.endsRun, Libc.exec,
    run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  repeat' constructor

/-- **A call of `@malloc` on a failing draw** (the null direction of `HeapSite.mallocSite_run`). -/
theorem mallocSite_null (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hfail : o.int (HasTicks.tick s .int) = 1)
    (hE : s.acts.any (·.errnomem.excludes .write) = false) (hEn : s.addrs.errno = none) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret (.ptr (.val Ptr.null))), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, hm, hac, hk1, hk2, hk3⟩ := malloc_env_null m
    { decl := d, args := [.int 64 (.val nb)], argTys := tys, attrs := dc.attrs.meet site }
    dc nb o s hd hb hrep rfl rfl hat rfl hpa hK ht hfail hE hEn
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hm, hac, hk1, hk2, hk3⟩

end

open Equiv.Differences.D0044 (progA)
set_option maxRecDepth 100000
theorem check_zero_freed {m : Mem} {q : Ptr} {k : BlockMeta} {a : Nat}
    (hk : m.meta? q.blk = some k) (hd : k.live = .freed) :
    ∀ k', m.check q 0 a .read ≠ .ok k' := by
  intro k' h
  by_cases hq0 : q.blk = 0
  · simp [Mem.check, hq0, Mem.ub] at h
  have hz : Mem.zeroRefused k.fixed ⟨k.live, k.hidden, m.reused k, k.noModRef⟩ q .read := .inl hd
  simp only [Mem.check, hq0, ite_false, hk, ite_true] at h
  unfold Mem.checkZero at h
  split at h
  · simp [Except.map] at h
  · simp [Except.map] at h

theorem check_null {m : Mem} {n a : Nat} {acc : Mem.Access} : ∀ k', m.check Ptr.null n a acc ≠ .ok k' := by
  intro k' h; simp [Mem.check, Ptr.null, Mem.ub] at h

theorem loadU_err {m : Mem} {q : Ptr} {t : Ty} {a : Nat}
    (hc : ∀ k', m.check q t.storeSize a .read ≠ .ok k') : ∃ e, m.loadU t (.val q) a = .error e := by
  cases h : m.loadU t (.val q) a with
  | error e => exact ⟨e, rfl⟩
  | ok v =>
    exfalso
    simp only [Mem.loadU, Mem.deref, bind, Except.bind] at h
    split at h <;> try simp at h
    split at h <;> try simp at h
    rename_i k' hc'
    exact hc k' hc'

section
open Equiv.Ops Equiv.Ops.HeapSite
variable [Who]

theorem malloc_env_err (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc) (s : St)
    (err : Outcome)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .error err) :
    ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error err, s') := by
  have hx := mallocExec_run {} rfl e dc nb o (pushed e.attrs s) hok hmax hb0
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  have ht1 : HasTicks.tick (HasTicks.bump (pushed e.attrs s) .int) .int =
      HasTicks.tick (HasTicks.bump s .int) .int := rfl
  rw [ht1, hr] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude e dc nb o s ha hargs hpa hK, withLimits, exitLimits, Libc.Res.endsRun, Libc.exec,
    run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  simp [mallocOut]

theorem mallocSite_err (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (err : Outcome)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .error err) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
      .ret [] (.error err, s') := by
  obtain ⟨s', hs⟩ := malloc_env_err m
    { decl := d, args := [.int 64 (.val nb)], argTys := tys, attrs := dc.attrs.meet site }
    dc nb o s err hd hb hrep rfl rfl hat rfl hpa hK hok hmax hb0 hr
  exact ⟨s', call_env_err m d dc _ tys site o s s' _ _ hd hs⟩

theorem freeSite_err (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (err : Outcome)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (pushed (dc.attrs.meet site) s).freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, ((pushed (dc.attrs.meet site) s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .error err) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [] (.error err, s') := by
  obtain ⟨s', hs⟩ := free_env_err m
    { decl := d, args := [.ptr (.val q)], argTys := tys, attrs := dc.attrs.meet site }
    dc q a o s err hd hb hrep rfl rfl hat rfl hpa hK hp ha0 hq hff hcut hfam hr
  exact ⟨s', call_env_err m d dc _ tys site o s s' _ _ hd hs⟩

end

theorem malloc_ok_meta {m m' : Mem} {n c : Nat} {q : Ptr} (hmax : n < Mem.maxAlloc)
    (hr : m.malloc .malloc n 16 true c = .ok (q, m')) :
    ∃ k, m'.meta? q.blk = some k ∧ k.kind = .heap .malloc ∧ k.live = .alive ∧ q.off = 0 ∧
      q.blk = m.blocks.size := by
  unfold Mem.malloc at hr
  simp only [Bool.not_true, Bool.false_or, show ¬ Mem.maxAlloc ≤ n by omega, decide_false] at hr
  obtain ⟨x, -, hp, hm⟩ := Mem.alloc_eq_ok hr
  subst hp hm
  simp [Mem.meta?_push]

theorem free_ok_freed {m m'' : Mem} {fam : Fam} {q : Ptr} (hq : q ≠ Ptr.null)
    (hr : m.free fam (.val q) = .ok m'') : ∃ k, m''.meta? q.blk = some k ∧ k.live = .freed := by
  unfold Mem.free at hr
  simp only [hq, ↓reduceIte] at hr
  split at hr
  · simp [Mem.ub] at hr
  · rename_i k hk
    split at hr
    · simp [Mem.ub] at hr
    split at hr
    · simp [Mem.ub] at hr
    split at hr
    · simp [Mem.ub] at hr
    cases hr
    exact ⟨{ k with live := .freed }, by simp [Mem.setLive, hk], rfl⟩



/-- `@main`'s calls `malloc(8)` and `free(%p)`, and its `load {}` of `%p`. -/
abbrev cM : Call := ⟨.external 0, ⟨[.int 64], .ptr 0, false⟩, [⟨.int 64, .const (.int 64 8#64), {}⟩], {}, {}, .none, {}, none⟩
abbrev cF : Call := ⟨.external 1, ⟨[.ptr 0], .void, false⟩, [⟨.ptr 0, .loc 0, {}⟩], {}, {}, .none, {}, none⟩
abbrev ldA : Inst := .load (.struct false []) (.loc 0) 1 false {} none {}

/-- `accessFree` reads only the activations and the tagged blocks, when every activation gives
`errnomem` `readwrite`: then the `errno` conjunct (`IR/Sem/State.lean:1365-1367`) holds
whatever `addrs.errno` is. -/
theorem accessFree_congr {s s' : St} (h1 : s'.acts = s.acts) (h2 : s'.tagged = s.tagged)
    (h3 : s.acts.all (·.errnomem == .readwrite) = true) :
    s'.accessFree = s.accessFree := by
  simp only [StG.accessFree, HeapReg.quiet_mem, h1, h2, h3, Bool.or_true]

/-- `initModule` of a module with no global and no kernel leaves no `errno` object
(`Start.errnoAddr` finds no `__llvm2lean.errno` global, `IR/Sem/Libc/Start.lean:324-326`). -/
theorem init_errno_none {m : Module} (hg : m.globals = #[]) (hk : m.kernels = []) {o : Orc}
    {s₁ : St} (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret [] (.ok (), s₁)) :
    s₁.addrs.errno = none := by
  letI : Who := Who.main
  have hQ : QT (fun _ => True) (IR.initModule m) (fun _ s => s.addrs.errno = none) := by
    unfold IR.initModule
    rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
    dsimp only
    rw [hg]
    simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
    rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
    refine (QT.allocCode (J := fun _ => True) (fun _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) _).bind fun funcs => QT.pure_pre fun _ => ?_
    refine (QT.allocCode (J := fun _ => True) (fun _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial) _).bind fun decls => QT.pure_pre fun _ => ?_
    refine QT.bind (R := fun _ _ => True) ?_ fun bl => ?_
    · refine QT.forIn_list (fun _ _ => True) fun x _ b => ?_
      refine (QT.forIn_list (fun _ _ => True) fun l _ b' => ?_).bind fun r =>
        QT.pure _ fun _ _ => trivial
      refine QT.chooseInt.bind fun c => ?_
      refine (QT.liftMem (Q := fun _ _ => True) fun s hs => ?_).bind fun p =>
        QT.pure _ fun _ _ => trivial
      obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok s.mem c Bool.false Bool.true
      rw [h]; trivial
    refine (QT.modify (Q := fun _ s => s.addrs.errno = none) fun s _ => ?_).bind fun _ =>
      QT.pure () fun _ h => h
    simp [StG.setAddrs, Start.errnoAddr, hg]
  obtain ⟨_, s', h, hs'⟩ := hQ o St.init trivial
  rw [hrun] at h
  cases h
  exact hs'

/-- `@main`'s run on (a) ends in an error at every oracle. -/
theorem main_call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule progA : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} progA ⟨.fn 0, [], [], {}⟩).run o s₁) =
      .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval0 rfl) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval0 rfl) hrun
  have hW := (Equiv.Ops.noHeap_initModule_run progA hrun).1
  rw [run_call_fn (fn := progA.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 progA.funcs[0] s₁ (by decide +kernel) hA
  have hLM : Equiv.Ops.HeapSite.LiveMarks (enterSt {} 0 (progA.funcs[0].attrs.meet {}) s₁) :=
    Equiv.Ops.HeapSite.liveMarks_enter {} 0 _ (Equiv.Ops.HeapSite.liveMarks_nil hQ.2.2)
  generalize hs : enterSt {} 0 (progA.funcs[0].attrs.meet {}) s₁ = s at hAs hLM
  have hacts : s.acts = [(progA.funcs[0].attrs.meet {}).act s₁.mem.blocks.size] := by
    rw [← hs]; simp [enterSt, hQ.2.2]
  have hm0 : (progA.funcs[0].attrs.meet {}).mem = {} := rfl
  have hP : Equiv.Ops.HeapSite.PlainActs s.acts := by
    rw [hacts]; intro a ha; simp at ha; subst ha; exact Equiv.Ops.HeapSite.act_plain _ _ hm0
  have hE : s.acts.any (·.errnomem.excludes .write) = false := by
    rw [hacts]; simp [FnAttrs.act, hm0]; rfl
  have hErw : s.acts.all (·.errnomem == .readwrite) = true := by
    rw [hacts]; simp [FnAttrs.act, hm0]
  have hEn : s.addrs.errno = none := by
    rw [← hs]; exact (init_errno_none (m := progA) rfl rfl hrun : s₁.addrs.errno = none)
  have hWs : s.mem.Wf := by
    rw [← hs]
    obtain ⟨a, b, c, d, ⟨p1, p2, p3, p4⟩⟩ := hW.pushFrame
    exact ⟨a, b, c, d, ⟨p1, p2, p3, p4⟩⟩
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hP
  have hfin : ∀ l e s', (blockStep (fnBody {} progA (Module.call {} progA) 0 progA.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} progA (Module.call {} progA) 0 progA.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := progA.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := progA.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} progA (Module.call {} progA) 0 progA.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
        (.ret (some (.const (.int 32 0#32)))) #[] [.call cM, .call cF, ldA])).run o s := by
    rw [fnBody_insts (b := progA.funcs[0].blocks[0]) rfl]; rfl
  have hd0 : progA.decls[0]? = some progA.decls[0] := by rfl
  have hd1 : progA.decls[1]? = some progA.decls[1] := by rfl
  obtain ⟨kL, hcall, hkL⟩ := LibCallL4.blockStep_declCall_k (cfg := {}) (m := progA) (o := o)
    (call := Module.call {} progA) (f := 0) (caller := progA.funcs[0]) (lb := 0) (ρ := #[])
    (k := fun v => instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
      (.ret (some (.const (.int 32 0#32)))) ((#[] : Env).push v) [.call cF, ldA])
    (vs := [.int 64 (.val 8#64)]) (s := s) (fty := ⟨[.int 64], .ptr 0, false⟩)
    (args := [⟨.int 64, .const (.int 64 8#64), {}⟩]) (tk := .none) (cc := none)
    hd0 (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by intro h; cases h) rfl (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, LibCallL4.plainVAt_of (Equiv.Sim.HeapCallSim4.plainV_int _) o s⟩)
  have hb2 := hb'.trans hcall
  rw [show cM.args.map (·.ty) = [.int 64] from rfl] at hb2
  -- the `free` call, from any state where its argument passes the empty checks
  have hfreeK : ∀ (q : Ptr) (s2 : St), LibCallL4.PlainVAt o s2 (.ptr (.val q)) →
      ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
        (.ret (some (.const (.int 32 0#32)))) ((#[] : Env).push (.ptr (.val q))) [.call cF, ldA])).run o s2 =
        Equiv.Sim.Call.thenK ((Module.call {} progA ⟨.decl 1, [.ptr (.val q)], [.ptr 0], {}⟩).run o s2) kL ∧
      ∀ (w : Val) (s₃ : St), LibCallL4.PlainVAt o s₃ w →
        kL (.ret w) s₃ = (blockStep (instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
          (.ret (some (.const (.int 32 0#32)))) (((#[] : Env).push (.ptr (.val q))).push w) [ldA])).run o s₃ := by
    intro q s2 hq
    obtain ⟨kL, h1, h2⟩ := LibCallL4.blockStep_declCall_k (cfg := {}) (m := progA) (o := o)
      (call := Module.call {} progA) (f := 0) (caller := progA.funcs[0]) (lb := 0)
      (ρ := (#[] : Env).push (.ptr (.val q)))
      (k := fun v => instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
        (.ret (some (.const (.int 32 0#32)))) (((#[] : Env).push (.ptr (.val q))).push v) [ldA])
      (vs := [.ptr (.val q)]) (s := s2) (fty := ⟨[.ptr 0], .void, false⟩)
      (args := [⟨.ptr 0, .loc 0, {}⟩]) (tk := .none) (cc := none)
      hd1 (by decide +kernel) rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by intro h; cases h) rfl (by
        intro p hp
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
        subst hp
        refine ⟨?_, hq⟩
        have hev : ((Opd.loc 0).eval ((#[] : Env).push (.ptr (.val q))) : M Val) = pure (.ptr (.val q)) := by
          simp
        rw [hev]; rfl)
    exact ⟨kL, h1, fun w s₃ hw => h2 w s₃ hw (by intro h; cases h)⟩
  -- the `load {}` through `q`, refused by `check`
  have hload : ∀ (q : Ptr) (w : Val) (s3 : St), s3.accessFree = true →
      (∀ k', s3.mem.check q (Ty.struct false []).storeSize (alignOr (.struct false []) 1) .read ≠ .ok k') →
      ∃ e, (blockStep (instsB {} progA (Module.call {} progA) 0 progA.funcs[0] 0
          (.ret (some (.const (.int 32 0#32)))) (((#[] : Env).push (.ptr (.val q))).push w) [ldA])).run o s3 =
        .ret [] (.error e, s3) := by
    intro q w s3 hA3 hc
    obtain ⟨e, he⟩ := loadU_err hc
    exact ⟨e, blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 (EvalsTo.of_pure (by simp)) e he⟩
  have hpa0 : ∀ a ∈ progA.decls[0].paramAttrs, a = {} := by
    rw [show progA.decls[0].paramAttrs = [{}] by decide +kernel]; simp
  have hpa1 : ∀ a ∈ progA.decls[1].paramAttrs, a = {} := by
    rw [show progA.decls[1].paramAttrs = [{}] by decide +kernel]; simp
  have hEP0 : Equiv.Ops.HeapSite.EnvPlain (progA.decls[0].attrs.meet {}) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hEP1 : Equiv.Ops.HeapSite.EnvPlain (progA.decls[1].attrs.meet {}) :=
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hnull : (s.mem.addrOf Ptr.null).isSome = true := by
    have := hWs.nonnull
    simp [Mem.addrOf, Mem.meta?, Ptr.null, this]
  by_cases hdraw : o.int (HasTicks.tick s .int) = 1
  · obtain ⟨s2, hc, hm2, hac2, -, -, hta2⟩ := mallocSite_null progA 0 progA.decls[0] 8#64 [.int 64] {} o s
      hd0 (by decide +kernel) (by decide +kernel) hEP0 hpa0 hK (by decide +kernel) hdraw hE hEn
    have hq2 : LibCallL4.PlainVAt o s2 (.ptr (.val Ptr.null)) := LibCallL4.plainVAt_ptr (by rw [hm2]; exact hnull)
    rw [hc, C.thenK_ret, hkL _ _ hq2 (by intro h; cases h)] at hb2
    obtain ⟨kF, hF1, hF2⟩ := hfreeK Ptr.null s2 hq2
    rw [hF1] at hb2
    obtain ⟨a0, ha0⟩ : ∃ a, (PPtr.val Ptr.null).addr? s2.mem = some a := by
      rw [hm2]; exact Option.isSome_iff_exists.1 hnull
    obtain ⟨s3, hc3, hm3, hac3, -, -, hta3⟩ := Equiv.Ops.HeapSite.freeSite_null_run progA 1 progA.decls[1] a0
      [.ptr 0] {} o s2 hd1 (by decide +kernel) (by decide +kernel) hEP1 hpa1
      (by rw [hac2]; exact hK) (by decide +kernel) ha0
    rw [hc3, C.thenK_ret, hF2 _ _ (LibCallL4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit o s3)] at hb2
    have hA3 : s3.accessFree = true := by
      rw [accessFree_congr (s := s) (by rw [hac3, hac2]) (by rw [hta3, hta2]) hErw]; exact hAs
    obtain ⟨e, he⟩ := hload Ptr.null .unit s3 hA3 check_null
    rw [he] at hb2
    simp only [T.prepend_nil] at hb2
    exact ⟨_, _, _, hfin _ _ _ hb2⟩
  have hmax : (8#64 : BitVec 64).toNat < Mem.maxAlloc := by decide
  cases hr : s.mem.malloc .malloc (8#64 : BitVec 64).toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) with
  | error err =>
    obtain ⟨s2, hc⟩ := mallocSite_err progA 0 progA.decls[0] 8#64 [.int 64] {} o s err
      hd0 (by decide +kernel) (by decide +kernel) hEP0 hpa0 hK hdraw hmax hWs.nonnull hr
    rw [hc, C.thenK_err] at hb2
    exact ⟨_, _, _, hfin _ _ _ hb2⟩
  | ok r =>
    obtain ⟨q, m'⟩ := r
    obtain ⟨s2, hc, hm2, hac2, -, -, hta2⟩ := Equiv.Ops.HeapSite.mallocSite_run progA 0 progA.decls[0] 8#64
      [.int 64] {} o s q m' hd0 (by decide +kernel) (by decide +kernel) hEP0 hpa0 hK (by decide +kernel)
      hdraw hmax hWs.nonnull hr
    obtain ⟨k, hk, hkind, -, hoff, hblk⟩ := malloc_ok_meta hmax hr
    have hW' : m'.Wf := hWs.malloc hr
    have hq2 : LibCallL4.PlainVAt o s2 (.ptr (.val q)) :=
      LibCallL4.plainVAt_ptr (by rw [hm2]; simp [Mem.addrOf, hk])
    rw [hc, C.thenK_ret, hkL _ _ hq2 (by intro h; cases h)] at hb2
    obtain ⟨kF, hF1, hF2⟩ := hfreeK q s2 hq2
    rw [hF1] at hb2
    have hqb : q.blk ≠ 0 := by rw [hblk]; exact Nat.pos_iff_ne_zero.1 hWs.nonnull
    have hqn : q ≠ Ptr.null := fun h => hqb (congrArg Ptr.blk h)
    have hp : (PPtr.val q).addr? s2.mem = some (k.addr + q.off) := by
      rw [hm2]; simp [PPtr.addr?, Mem.addrOf, hk]
    have hfam : ∀ k' fam, s2.mem.fixedOf q.blk = some k' → k'.kind = .heap fam → fam = .malloc := by
      intro k' fam h1 h2
      rw [hm2] at h1; simp [Mem.fixedOf, hk] at h1; subst h1
      rw [hkind] at h2; cases h2; rfl
    have hP2 : Equiv.Ops.HeapSite.PlainActs s2.acts := by rw [hac2]; exact hP
    have hff := Equiv.Ops.HeapSite.hff_of_plain hP2 (a := progA.decls[1].attrs.meet {}) (by decide +kernel)
      (by rw [hac2]; exact Equiv.Ops.HeapSite.nofreeYoung_malloc_live hLM hmax hr) (some q)
    have hcut := Equiv.Ops.HeapSite.hcut_of_plain hP2 (progA.decls[1].attrs.meet {}) q.blk
    have ha0 : k.addr + q.off ≠ 0 := by
      have hnz := (hW'.placed.base q.blk k hk hqb).nonnull
      intro h; apply hnz
      have h' : k.addr = 0 := by simpa [hoff] using h
      simp [h']
    cases hfr : s2.mem.free .malloc (.val q) with
    | error err =>
      obtain ⟨s3, hc3⟩ := freeSite_err progA 1 progA.decls[1] q (k.addr + q.off) [.ptr 0] {} o s2 err
        hd1 (by decide +kernel) (by decide +kernel) hEP1 hpa1 (by rw [hac2]; exact hK) hp ha0 hqn hff hcut hfam hfr
      rw [hc3, C.thenK_err] at hb2
      exact ⟨_, _, _, hfin _ _ _ hb2⟩
    | ok m'' =>
      obtain ⟨s3, hc3, hm3, hac3, -, -, hta3⟩ := Equiv.Ops.HeapSite.freeSite_run progA 1 progA.decls[1] q
        (k.addr + q.off) [.ptr 0] {} o s2 m'' hd1 (by decide +kernel) (by decide +kernel) hEP1 hpa1
        (by rw [hac2]; exact hK) (by decide +kernel) hp ha0 hqn hff hcut hfam hfr
      rw [hc3, C.thenK_ret, hF2 _ _ (LibCallL4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit o s3)] at hb2
      have hA3 : s3.accessFree = true := by
        rw [accessFree_congr (s := s) (by rw [hac3, hac2]) (by rw [hta3, hta2]) hErw]; exact hAs
      obtain ⟨k3, hk3, hl3⟩ := free_ok_freed hqn hfr
      obtain ⟨e, he⟩ := hload q .unit s3 hA3 (by
        rw [hm3, show (Ty.struct false []).storeSize = 0 by decide]
        exact check_zero_freed hk3 hl3)
      rw [he] at hb2
      simp only [T.prepend_nil] at hb2
      exact ⟨_, _, _, hfin _ _ _ hb2⟩

/-- **(a)'s LLVM2Lean side**: at every oracle the run of `main` ends in an error (`main_call`). -/
theorem noRet : NoRetStmt := by
  intro o
  obtain ⟨s₁, hi, -⟩ := init_ret0 (m := progA) rfl rfl o
  obtain ⟨l, e, s₂, hc⟩ := main_call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc),
    fun v h => by cases h⟩

end A

/-- **D-0044 (a)**, given `A.NoRetStmt`: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_a_of (h : A.NoRetStmt) (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044 Equiv.Differences.D0044.progA "D-0044.ll" :=
  not_E3_of_noRet start_a obs_runV_a h

/-- **D-0044 (c)**, given `C.NoRetStmt`: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_c_of (h : C.NoRetStmt) (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044_c Equiv.Differences.D0044.progC "D-0044-c.ll" :=
  not_E3_of_noRet start_c obs_runV_c h

/-- **D-0044 (c)**: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_c (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044_c Equiv.Differences.D0044.progC "D-0044-c.ll" :=
  not_E3_c_of C.noRet ι

/-- **D-0044 (a)**: no oracle makes LLVM2Lean agree with Vellvm's `ret 0`. -/
theorem not_E3_a (ι : PtrMap) :
    ¬ E3 ι Equiv.Differences.Vellvm.D0044.D0044 Equiv.Differences.D0044.progA "D-0044.ll" :=
  not_E3_a_of A.noRet ι

end Equiv.Differences.D0044E3

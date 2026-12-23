import Equiv.Whole.LibIntrInvF5

/-!
# The `memcpy`/`memmove` and `malloc` cases of `localsInLogG_lib5`

`WalkLibF4`'s transfer chain at F5, for `WalkLibLocalsF5.localsInLogG_lib5`:

* `atomRun_ptr_origin5`: `RelF4.atomRun_ptr_origin` at `atomD5`; the extra `float`/`double`
  literal arm returns no pointer (`denote_float_syntax_as_float`).
* `srcPtr_logged5`: `RelF4.srcPtr_logged` at `tatomD5`.
* `localsInLogG_lib5_transfer`: `RelF4.localsInLogG_lib4_transfer` at `f5frD?`, over
  `LibIntrInvF5.libIntr_run_inv5`, `InF5Facts.memIntrCallOk_walk5` and `InF5Facts.callOkD5_of_f5frD`.
* `localsInLogG_libFresh5`: `RelF4.localsInLogG_libFresh` at `f5frD?`.
* `localsInLogG_lib5_malloc`: `RelF4.localsInLogG_lib4_malloc` at `f5frD?`, over `localsInLogG_libFresh5`.

The F4 helpers that do not read the fragment (`atomVal4_ptr_origin`, `owner_logged`,
`globalLogE_of_ptr`, `logG_of_globalLogE`, `localsInLogG_libGen`) are used as they are.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr LLVM2Lean.IR FVM
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.RelF3 (nextPos)
open Equiv.Whole.RelF4 (LocalsInLogG)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibTransferF5
open Equiv.Whole.RelF4 Equiv.Whole.RelF3 Equiv.Sim.InstrF2

open Equiv.Whole.RelF3 Equiv.Sim.InstrF2 in
/-- **`RelF4.atomRun_ptr_origin` at F5** (`atomD5`; the `float`/`double` literal returns no
pointer). `atomVal4_ptr_origin` from a run: an F5 atom (`atomD5`) whose run (`denote_exp'`) returns a
pointer `sp` is `null`-like (provenance `some []`), a local's value that `sp` occurs in, or `@g`'s
value. -/
theorem atomRun_ptr_origin5 {ctx : CallE ~> CFGtop} {gl : List global_id} {t : dtyp} {e : exp dtyp}
    {s s1 : FusedS} {sp : Equiv.Bridge.VPtr} (hat : Equiv.Corr.atomD5 gl e = true)
    (h : TauTo (VRun ctx (denote_exp' (some t) e) s) (Ret (s1, DVALUE_Base (DVALUE_Pointer sp)))) :
    sp.2 = some [] ∨ (∃ y v', Equiv.Corr.mentionsD y e = true ∧ Maps.lookup y (locals s) = some v' ∧
      sp ∈ dvPtrs v') ∨
    (∃ g, e = EXP_Ident (ID_Global g) ∧
      Maps.lookup g (globals s) = some (DVALUE_Base (DVALUE_Pointer sp))) := by
  have hs : s1 = s := Equiv.Whole.LibIntrInvF5.KeepS.atom5 ctx gl t e hat s s1 _ h
  subst hs
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at h; exact .inr (.inr ⟨g, rfl, vrun_gread_ret h⟩)
    | ID_Local y =>
      rw [denote_exp'_local] at h
      exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by
        exact vrun_lread_ret h)
  | EXP_Integer n =>
    rw [denote_exp'_int] at h
    obtain ⟨hr, -⟩ := vrun_eou_ret h
    exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by
      simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, atomVal2,
        Equiv.Sim.VInstr.atomVal, hr])
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at h; cases (vrun_ret_ret h).1
    · rw [denote_exp'_true] at h; cases (vrun_ret_ret h).1
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at h
    obtain ⟨hr, -⟩ := vrun_eou_ret h
    exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by
      simp only [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, atomVal2, hr])
  | EXP_Undef =>
    rw [denote_exp'_undef] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Poison =>
    rw [denote_exp'_poison] at h
    obtain ⟨heq, -⟩ := vrun_ret_ret h
    exact RelF4.atomVal4_ptr_origin _ _ (some t) _ sp (by rw [← heq]; rfl)
  | EXP_Struct es =>
    rw [denote_exp'_struct] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Array es =>
    rw [denote_exp'_array] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Vector es =>
    rw [denote_exp'_vector] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    obtain ⟨heq, -⟩ := vrun_ret_ret h2
    unfold canonicalize_agg at heq; split at heq
    · cases heq
    · split at heq <;> cases heq
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at h
    obtain ⟨_, _, -, h2⟩ := vrun_bind_ret h
    cases (vrun_ret_ret h2).1
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at h
    obtain ⟨hr, -⟩ := vrun_eou_ret h
    unfold denote_float_syntax_as_float at hr
    split at hr
    · split at hr <;> cases hr
    · split at hr <;> cases hr
    · cases hr
    · cases hr
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at hat

open Equiv.Whole.RelF3 in
/-- **`RelF4.srcPtr_logged` at F5** (`tatomD5`). The source operand of a `memcpy`/`memmove` call: a pointer it evaluates to has provenance
`some []`, or `some [aid]` with `aid` in `logG` (a non-`argv` local by `hLv`/`hLG`, a global by
`hgp`). -/
theorem srcPtr_logged5 {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {t : dtyp} {e : exp dtyp} {sp : Equiv.Bridge.VPtr}
    {ctx : CallE ~> CFGtop} {s1 : FusedS}
    (hval : TauTo (VRun ctx (denote_exp' (some t) e) x.st) (Ret (s1, DVALUE_Base (DVALUE_Pointer sp))))
    (hat : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) (t, e) = true)
    (hme : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hLG : LocalsInLogG q x ex)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid]) :
    sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ (GlueF4.logG q x aid).isSome = true := by
  have hat5 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hat; exact hat.2
  rcases atomRun_ptr_origin5 hat5 hval with h | ⟨y, v', hm, hl, hp⟩ | ⟨g, rfl, hl⟩
  · exact .inl h
  · have hey : ex ≠ some y := fun h => by rw [hme y h] at hm; cases hm
    rcases hLv y v' hl sp hp with ⟨aid, ha⟩ | h
    · exact .inr ⟨aid, ha, hLG y v' hl hey aid (LiveBridgeF3.mem_dvAids_of_mem_dvPtrs ha hp)⟩
    · exact .inl h
  · have hg : g ∈ Equiv.Corr.globNamesD q := by
      simp [Equiv.Corr.tatomD5, Equiv.Corr.atomD5] at hat; exact hat.2
    obtain ⟨p, aid, hl', ha⟩ := hgp g hg
    rw [hl] at hl'; cases hl'
    exact .inr ⟨aid, ha, RelF4.logG_of_globalLogE (RelF4.globalLogE_of_ptr hg hl ha)⟩

open Equiv.Whole.RelF3 in
/-- **`RelF4.localsInLogG_lib4_transfer` at F5** (`hD : f5frD?`; otherwise F4's statement word for
word). F4's docstring: **The `memcpy`/`memmove` case of `localsInLogG_lib4`**.
By `libIntr_run_inv` the call is `IVoid` (`memIntrCallOk`),
so the locals and globals are kept and `logAfterLib` keeps the log. A byte after the call is an old
byte, or a copy of an old byte that the source pointer may access (`intrTransfer_kept`), whose owner is
in `logG` by `srcPtr_logged` and `owner_logged`. Same premises as `localsInLogG_lib4`, plus the family
and `hgp` (an `@g` pointer has provenance `some [aid]`: `GlobalsLog`, an internal premise). -/
theorem localsInLogG_lib5_transfer {q : mcfg dtyp} {ex : Option local_id} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      (∃ aid, p.2 = some [aid]) ∨ p.2 = some [])
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hzr, hrM, rfl⟩ :=
    Equiv.Whole.LibIntrInvF5.libIntr_run_inv5 (q := q) F i x.top.va x.st st' n hli hD hi hrun
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  have hnm : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free" := by
    have hm : (string% "malloc") = string.ofString "malloc" := by decide +kernel
    have hf : (string% "free") = string.ofString "free" := by decide +kernel
    constructor <;> rintro rfl
    · rw [← hm, Equiv.Ops.heap_names_intrinsic.1] at hn; rcases hn with h | h <;> cases h
    · rw [← hf, Equiv.Ops.heap_names_intrinsic.2.1] at hn; rcases hn with h | h <;> cases h
  have hmc := Equiv.Whole.InF5Facts.memIntrCallOk_walk5 hD hd hvb him n hli hnm
  have hvoid : ∃ k, id = IVoid k := by
    cases id with
    | IVoid k => exact ⟨k, rfl⟩
    | IId k => simp [Equiv.Corr.memIntrCallOk] at hmc
  obtain ⟨k, rfl⟩ := hvoid
  have hco := Equiv.Whole.InF5Facts.callOkD5_of_f5frD hD hd hvb him ⟨_, _, _, _, rfl⟩
  have hargs : ∀ a ∈ args, Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) a.1 = true := by
    intro a ha
    simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.all_eq_true] at hco
    exact (hco.1.1.1.1.1.2 a ha).1
  have hlog' : log' = x.log := by
    unfold GlueF4.logAfterLib at hlog
    simp only at hlog
    exact hlog
  subst hlog'
  have hkept := Equiv.Sim.MemTransferKept.intrTransfer_kept dt n _ x.top.va hn x.st.1 hrM
  refine RelF4.localsInLogG_libGen x c _ x.log rfl (Equiv.Whole.RunHypF3.LogExt.refl _)
    (fun aid h => .inl h) ?_ ?_ hLG hMLG
  · intro j u hu hj aid ha
    exact .inl ⟨j, u, hu, hj, ha⟩
  · intro a mb aid0 hr
    rcases hkept a (mb, some aid0) hr with h | ⟨sp, hsp, z', o, hz, hac⟩
    · exact .inl h
    · right; left
      rw [Equiv.Sim.Call.callArgs, List.map_snd_zip (by simp [hlen])] at hsp
      have h1 : 1 < args.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hsp).1
      have ha1 : args[1]? = some args[1] := List.getElem?_eq_getElem h1
      have hv1 := hzr args[1] _ (List.mem_iff_getElem?.2 ⟨1, by
        rw [List.getElem?_zip_eq_some]; exact ⟨ha1, hsp⟩⟩)
      have hsrc := srcPtr_logged5 (x := x) (ex := ex) hv1 (hargs args[1] (List.mem_of_getElem? ha1))
        (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
          have := this.2 args[1] (List.mem_of_getElem? ha1)
          simpa using this) hLG hLv hgp
      obtain ⟨aid1, rfl, h1⟩ := RelF4.owner_logged hMF hsrc hz hac
      exact ⟨z', aid1, hz, h1⟩

open Equiv.Whole.RelF3 in
/-- **`RelF4.localsInLogG_libFresh` at F5** (`hD : f5frD?`; otherwise F4's statement word for word).
F4's docstring: **A library call's newly logged id had no byte**
(`localsInLogG_libGen`'s `hfresh`). Only
`malloc` logs (`logAfterLib`), at its result's id; by `libIntr_run_inv` and `malloc_intr_aid` that is
`next_provenance` of Vellvm's counter, which `ProvBound` makes neither mapped nor Vellvm-only, while
every byte's id is one or the other (`MemRel.bytesV`). As `RelF4Walk.localsInLogG_fresh` for
`alloca`. -/
theorem localsInLogG_libFresh5 {q : mcfg dtyp} {μ : Equiv.Bridge.MemMap} {mem : Mem} (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true) (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem) :
    ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠
        some (mb, some aid) := by
  intro aid
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
    Equiv.Whole.LibIntrInvF5.libIntr_run_inv5 F i x.top.va x.st st' n hli hD hi hrun
  unfold GlueF4.logAfterLib at hlog
  split at hlog
  · rename_i y dt' f t e pa anns' obs heq
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
    obtain ⟨rfl, ⟨-, rfl⟩, rfl, -, -⟩ := heq
    split at hlog
    · rename_i hm
      obtain ⟨-, -, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
      intro haid
      by_cases he : aid = aidN
      · subst he
        have hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc := by
          have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
              (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
            simpa [GlueF4.libIntr?] using hli
          simp only [GlueF4.isMallocExp, hf] at hm
          rw [string_eqb_true' hm]; exact Equiv.Sim.MallocSim4.lookup_malloc
        obtain ⟨addr, rfl⟩ := malloc_intr_aid _ _ _ _ _ _ _ hn hσ
        simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
        cases hw
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        refine .inr fun a mb hr => ?_
        rcases hMF.inv.rel.bytesV a mb _ hr with ⟨aid', h1, hvo⟩ | ⟨aid', b, base', k, h1, hb, -⟩
        · cases h1; exact hMF.inv.prov.fresh_not_vonly hvo
        · cases h1; rw [hMF.inv.prov.fresh] at hb; cases hb
      · exact .inl (by simpa [he] using haid)
    · subst hlog; exact .inl
  · subst hlog; exact .inl

open Equiv.Whole.RelF3 in
/-- **`RelF4.localsInLogG_lib4_malloc` at F5** (`hD : f5frD?`; otherwise F4's statement word for
word). F4's docstring: **The `malloc` case of `localsInLogG_lib4`**. Through
`localsInLogG_libGen`: the globals are kept (`callWrite`); the
log grows by `hext` (`libLive4`'s, in `walk_lib_ok4`'s scope); `hfresh` is `localsInLogG_libFresh`;
the result local is a pointer whose one aid is the one `logAfterLib` logs, and the other locals are
old; a byte of the new heap block is poison (`mbAids = []`), and every other byte is old. Uses only
`libIntr_run_inv` (proved, `LibInv.libIntr_run_inv'`). -/
theorem localsInLogG_lib5_malloc {q : mcfg dtyp} {ex : Option local_id} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x) {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc) :
    LocalsInLogG q (nextPos x c st' log') ex ∧ GlueF4.MemInLogG q (nextPos x c st' log') := by
  have hfresh := localsInLogG_libFresh5 F x i st' log' n hli hrun hlog hD hi hMF
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hdvs, -, hσ, rfl⟩ :=
    Equiv.Whole.LibIntrInvF5.libIntr_run_inv5 F i x.top.va x.st st' n hli hD hi hrun
  obtain ⟨hlen, addr, bytes, hpb, rfl, rfl⟩ := malloc_intr_shape _ _ _ _ _ _ _ hn hσ
  refine RelF4.localsInLogG_libGen x c _ log' (callWrite_globals _ _ _) hext hfresh ?_ ?_ hLG hMLG
  · intro j w hj hexj aid haid
    cases id with
    | IVoid _ => exact .inl ⟨j, w, hj, hexj, haid⟩
    | IId y =>
      simp only [Equiv.Sim.Call.callWrite, locals_withLocals] at hj
      by_cases hjy : j = y
      · subst hjy
        rw [Equiv.Sim.RMLaw.lookup_add_eq] at hj
        cases hj
        refine .inr (.inr ?_)
        have hlen1 : args.length = 1 := by
          simp only [Equiv.Sim.Call.callArgs, List.length_zip, List.length_map, hdvs] at hlen
          omega
        obtain ⟨⟨⟨t, e⟩, pa⟩, rfl⟩ : ∃ a, args = [a] := by
          match args, hlen1 with
          | [a], _ => exact ⟨a, rfl⟩
        unfold GlueF4.logAfterLib at hlog
        have hf : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
            (EXP_Ident (ID_Global (Name n)) : exp dtyp) = some n := by
          simpa [GlueF4.libIntr?] using hli
        have hm : GlueF4.isMallocExp (EXP_Ident (ID_Global (Name n)) : exp dtyp) = true := by
          simp only [GlueF4.isMallocExp, hf]; exact eqb_malloc_of_lookup n hn
        simp only [hm, ite_true] at hlog
        obtain ⟨-, -, w, base, aidN, -, -, hw, hp, rfl⟩ := hlog
        simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw
        cases hw
        simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl⟩ := hp
        simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at haid
        subst haid
        simp
      · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm hjy)] at hj
        exact .inl ⟨j, w, hj, hexj, haid⟩
  · intro a mb aid0 ha
    rw [callWrite_fst] at ha
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ a = Z.ofInt (addr.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      rw [Equiv.Bridge.read_allocHeap_in _ _ _ _ _ hj] at ha
      simp only [Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨hmb, -⟩ := ha
      have := hpb _ (List.getElem_mem hj)
      rw [this] at hmb; subst hmb
      exact .inr (.inr fun aid h => by
        rw [Vellvm.Semantics.MemoryBytes.poison_memory_byte, GlueF4.mbAids, mbitAids_psn] at h
        cases h)
    · simp only [not_exists, not_and] at hin
      rw [Equiv.Bridge.read_allocHeap_out _ _ _ _ _ (fun j hj => hin j hj)] at ha
      exact .inl ha

end Equiv.Whole.WalkLibTransferF5

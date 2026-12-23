import Equiv.Whole.WalkLibTransferF5
import Equiv.Whole.CallStepF6
import Equiv.Whole.ArgvSealedOpDeep

/-!
# A library call keeps `LocalsInLogG`/`MemInLogG` at F6

`WalkLibLocalsF5.localsInLogG_lib5` and its `WalkLibTransferF5` callees at F6: the fragment premise
`hD : f5frD? fr q` becomes `InF6 p` (on `q = lower p`), and `MemF3` becomes `RelF6.MemF6`. The
proofs are F5's, with F6's fragment facts in place of F5's:

* `declOkD_of_inF6`, `noIntrDefs6`, `intr_declared6`, `memIntr_hdecl6`, `instrMd_of_inF6`: the
  declaration, no-intrinsic-definition and metadata clauses of `fxfr? 6` on `lower p`
  (`InF5Facts.f5frD?_declOk`, `intr_declared5`, `memIntr_hdecl5`, `instrOkD5_of_f5frD`'s metadata);
* `memIntrCallOk_walk6` (`InF5Facts.memIntrCallOk_walk5`), over `CallStepF6.callOkD5_of_inF6`;
* `libIntr_run_inv6` (`LibIntrInvF5.libIntr_run_inv5'`). Duplicate of `libIntr_run_inv6` in
  `F6MemTypingStep`;
* `owner_logged6`: `RelF4.owner_logged`, which reads only `MemF3.inv`, over `MemInv`;
* `localsInLogG_lib6_transfer`, `localsInLogG_libFresh6`, `localsInLogG_lib6_malloc`: the
  `WalkLibTransferF5` twins;
* `localsInLogG_lib6'`: `WalkLibLocalsF5.localsInLogG_lib5`'s dispatcher. `WalkLibF6.localsInLogG_lib6`
  is this lemma.

**Wild**. The leaf premise `hLv` is `RelF6.LeafProv6 wild`, so a local may
hold a wildcard pointer at `wild := true`. `srcPtr_logged6` is `srcPtr_logged5` with that leaf and a
third conclusion `sp.2 = none`. `localsInLogG_lib6_transfer` and `localsInLogG_lib6'` take two more
premises, the head (`hcode : x.top.code = i :: c`) and `hNW : ¬ F6.BadWild F x`: a `memcpy`/`memmove`
whose source evaluates to a wildcard pointer is `BadWild` (`ArgvSealedF6.evalTo_of_run` gives the
evaluation), so that case is refuted. `malloc` and `free` do not read the leaf.

The F4/F5 helpers that do not read the fragment or the memory relation (`localsInLogG_libGen`, `intr_from`, `malloc_intr_shape`, ...) are used as they are.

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
open Equiv.Whole.RelF6 (MemF6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibLocalsF6
open Equiv.Whole.RelF4 Equiv.Whole.RelF3 Equiv.Sim.InstrF2

/-! ## F6's fragment facts on `lower p` -/

section Frag
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr (lower defNamesD declNamesD globNamesD declOkD VDef VBlock)

/-- The declarations of `lower p` are `declOkD`, for `p` in F6 (`InF5Facts.f5frD?_declOk`). -/
theorem declOkD_of_inF6 {p : Prog} (hp : InF6 p) :
    (lower p).m_declarations.all declOkD = true := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [List.all_eq_true, Equiv.Corr.LowerF4.lower_decls']
  intro vd hvd
  obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hvd
  have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
  exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p)
    (Equiv.Corr.LowerF4.groups_noNofree p) d (by simpa [tleX, tleOk] using this)

/-- No definition of `lower p` is named as a Vellvm intrinsic, for `p` in F6 (`fxfr?`'s
`is_intrinsic` clause). -/
theorem noIntrDefs6 {p : Prog} (hp : InF6 p) :
    (defNamesD (lower p)).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true] at h
  rw [Equiv.Corr.Lower.defNamesD_lower]
  exact h.1.2

/-- `InF5Facts.intr_declared5` at F6: a callee that is a Vellvm intrinsic is a declaration. -/
theorem intr_declared6 {p : Prog} (hp : InF6 p) {s : string}
    (hs : Name s ∈ defNamesD (lower p) ++ declNamesD (lower p))
    (hi : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s ≠ none) :
    (declNamesD (lower p)).contains (Name s) = true := by
  have hni := List.all_eq_true.1 (noIntrDefs6 hp)
  rcases List.mem_append.1 hs with hs | hs
  · have := hni _ hs
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at this
    cases hl : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s
    · exact absurd hl hi
    · rw [hl] at this; cases this
  · exact List.contains_iff_mem.2 hs

/-- `InF5Facts.memIntr_hdecl5` at F6. -/
theorem memIntr_hdecl6 {p : Prog} (hp : InF6 p) :
    ∀ s, Name s ∈ defNamesD (lower p) ++ declNamesD (lower p) →
      (Equiv.Corr.memIntr? s).isSome = true →
      (declNamesD (lower p)).contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true :=
  Equiv.Corr.memIntr_hdecl_of (declOkD_of_inF6 hp) (noIntrDefs6 hp)

/-- The metadata of an instruction of `lower p` is positional, for `p` in F6
(`InF5Facts.instrOkD5_of_f5frD`'s second half). -/
theorem instrMd_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {i : instr_id × instr dtyp}
    {md : Equiv.Corr.VMd} (hi : (i, md) ∈ vb.blk_code) : Equiv.Corr.mdPosOnly md = true := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ :=
    Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, hmd⟩ := he
  have hbx := hbs b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  rw [← hmd]; exact Equiv.Corr.Lower.md_ok _ _ _ (hbx.1.2 _ hm).2

/-- **`InF5Facts.memIntrCallOk_walk5` at F6**: a call of a memory intrinsic (an intrinsic other
than `malloc`/`free`) in `lower p` passes `memIntrCallOk`. -/
theorem memIntrCallOk_walk6 {p : Prog} (hp : InF6 p) {d : VDef}
    (hd : d ∈ (lower p).m_definitions) {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks)
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (n : string) (hli : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free") :
    Equiv.Corr.memIntrCallOk (id, ins) = true := by
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, hi⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  have hc := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hd hvb him ⟨_, _, _, _, rfl⟩
  have hmem : Name n ∈ defNamesD (lower p) ++ declNamesD (lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hc).name
  have hdecl := List.contains_iff_mem.1 (intr_declared6 hp hmem hi)
  obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
  have hok : declOkD vd = true := List.all_eq_true.1 (declOkD_of_inF6 hp) vd hvd
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
    simp only [declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
  have hm : Equiv.Corr.isMemIntrCall
      (INSTR_Call (t, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    simpa [Equiv.Corr.isMemIntrCall] using Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hi hn
  exact Equiv.Whole.InF5Facts.memIntrCall_of_callOkD5 (memIntr_hdecl6 hp) hc hm

end Frag

/-! ## A library-intrinsic call's run at F6 -/

section RunInv
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF4.LibInv
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics

/-- **`LibIntrInvF5.libIntr_run_inv5` at F6** (`InF6 p` for `f5frD?`; otherwise F5's statement
word for word): a `malloc`/`free`/memory-intrinsic call that Vellvm runs from `s` to `s'` is
`call @n(args)` with no operand bundles; its arguments evaluate in `s` and leave it unchanged; the
intrinsic handler maps `s`'s memory to a value `v` (`raise_ret`); and `s'` writes `v` to the call's
local (`callWrite`). -/
theorem libIntr_run_inv6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (F : Equiv.Whole.RunHypF3.FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧
      i ∈ vb.blk_code)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  obtain ⟨⟨id, ins⟩, md⟩ := i
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨dt, args, anns, obs, hins, hnone⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  subst hins
  obtain ⟨fam, hfam⟩ := Option.ne_none_iff_exists'.1 hnone
  have hc := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hd hvb him ⟨_, _, _, _, rfl⟩
  have hmdp := instrMd_of_inF6 hp hd hvb him
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc
  have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
  subst hobs
  have hargs := hP.argsOk
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hP.annsOk
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := metadata_range_posOnly md hmdp
  have hmemF : MemFam fam := by
    have hmem : Name n ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++
        Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
      List.contains_iff_mem.1 hP.name
    have hdecl := List.contains_iff_mem.1 (intr_declared6 hp hmem hnone)
    obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
    have hok : Equiv.Corr.declOkD vd = true :=
      List.all_eq_true.1 (declOkD_of_inF6 hp) vd hvd
    have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
      simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
    by_cases hm : n = string.ofString "malloc"
    · subst hm; rw [Equiv.Sim.MallocSim4.lookup_malloc] at hfam; cases hfam
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hf : n = string.ofString "free"
    · subst hf; rw [Equiv.Sim.FreeSim4.lookup_free] at hfam; cases hfam
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hs := Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hnone ⟨hm, hf⟩
    simp only [Equiv.Corr.memIntr?, hfam] at hs
    cases fam <;> simp at hs <;> simp [MemFam]
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq id dt n args anns md va fam hfam hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := LibInv.tauTo_bind_ret_inv4 h0
  obtain ⟨rfl, dvs, rfl, hlen, hz⟩ :=
    Equiv.Whole.LibIntrInvF5.callArgs_run5 (mcfg_ctx F) _ msg args hargs s s1 vs ha
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) dt n _ va fam hfam hmemF _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp' := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd
    (fun _ => Ret ()) (σ', s1.2) v
  simp only [VRunner, VRun_ret] at hp'
  have hs := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.ret_of hp' hk2)
  refine ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hz, hr, ?_⟩
  exact (Prod.mk.inj hs).1.symm

end RunInv

/-! ## The `memcpy`/`memmove`, fresh-id and `malloc` cases at F6 -/

open Equiv.Whole.RelF3 in
/-- **`RelF4.owner_logged` over `MemInv`** (it reads only `MemF3.inv`): the owner of a byte that a
pointer of provenance `some []` or `some [aid]` (with `aid` in `logG`) may access is `aid`. -/
theorem owner_logged6 {q : mcfg dtyp} {x : VPos} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (hinv : Equiv.Ops.MemInv μ x.st.1 mem) {sp : Equiv.Bridge.VPtr} {z : Z} {mb o}
    (hsp : sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧ (GlueF4.logG q x aid).isSome = true)
    (hr : read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory z = some (mb, o))
    (hac : Vellvm.Semantics.Interfaces.Provenance.access_allowed sp.2 o = true) :
    ∃ aid1, o = some aid1 ∧ (GlueF4.logG q x aid1).isSome = true := by
  cases o with
  | none =>
    exfalso
    rcases hinv.rel.bytesV z mb none hr with ⟨_, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
  | some aid1 =>
    refine ⟨aid1, rfl, ?_⟩
    rcases hsp with h | ⟨aid, h, hl⟩
    · rw [h] at hac
      simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
    · rw [h] at hac
      simp [Vellvm.Semantics.Interfaces.Provenance.access_allowed] at hac
      have e : aid1 = aid := by
        rw [Equiv.Bridge.Num.N_eqb_toNat, beq_iff_eq] at hac; exact Equiv.Bridge.Num.N_toNat_inj hac
      exact e ▸ hl

open Equiv.Whole.RelF3 in
/-- **`WalkLibTransferF5.srcPtr_logged5` at any `wild`**: the leaf premise is
`LeafProv6 wild` (at `wild := true` a local may hold a wildcard pointer, provenance `none`), and the
conclusion gains that third case. At `wild := false` the third case does not occur. -/
theorem srcPtr_logged6 {wild : Bool} {q : mcfg dtyp} {x : VPos} {ex : Option local_id}
    {t : dtyp} {e : exp dtyp} {sp : Equiv.Bridge.VPtr}
    {ctx : CallE ~> CFGtop} {s1 : FusedS}
    (hval : TauTo (VRun ctx (denote_exp' (some t) e) x.st) (Ret (s1, DVALUE_Base (DVALUE_Pointer sp))))
    (hat : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD q) (t, e) = true)
    (hme : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hLG : LocalsInLogG q x ex)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      Equiv.Whole.RelF6.LeafProv6 wild p)
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD q, ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid]) :
    sp.2 = some [] ∨ (∃ aid, sp.2 = some [aid] ∧ (GlueF4.logG q x aid).isSome = true) ∨
      sp.2 = none := by
  have hat5 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hat; exact hat.2
  rcases Equiv.Whole.WalkLibTransferF5.atomRun_ptr_origin5 hat5 hval with
    h | ⟨y, v', hm, hl, hp⟩ | ⟨g, rfl, hl⟩
  · exact .inl h
  · have hey : ex ≠ some y := fun h => by rw [hme y h] at hm; cases hm
    have hL := hLv y v' hl sp hp
    have hL' : (∃ aid, sp.2 = some [aid]) ∨ sp.2 = some [] ∨ sp.2 = none := by
      cases wild
      · rcases hL with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact hL
    rcases hL' with ⟨aid, ha⟩ | h | h
    · exact .inr (.inl ⟨aid, ha, hLG y v' hl hey aid (LiveBridgeF3.mem_dvAids_of_mem_dvPtrs ha hp)⟩)
    · exact .inl h
    · exact .inr (.inr h)
  · have hg : g ∈ Equiv.Corr.globNamesD q := by
      simp [Equiv.Corr.tatomD5, Equiv.Corr.atomD5] at hat; exact hat.2
    obtain ⟨p, aid, hl', ha⟩ := hgp g hg
    rw [hl] at hl'; cases hl'
    exact .inr (.inl ⟨aid, ha, RelF4.logG_of_globalLogE (RelF4.globalLogE_of_ptr hg hl ha)⟩)

open Equiv.Whole.RelF3 in
/-- **`WalkLibTransferF5.localsInLogG_lib5_transfer` at F6** (`InF6 p` and `MemF6` for `f5frD?` and
`MemF3`; otherwise F5's statement word for word). F4's docstring: **The `memcpy`/`memmove` case of `localsInLogG_lib4`**.
By `libIntr_run_inv` the call is `IVoid` (`memIntrCallOk`),
so the locals and globals are kept and `logAfterLib` keeps the log. A byte after the call is an old
byte, or a copy of an old byte that the source pointer may access (`intrTransfer_kept`), whose owner is
in `logG` by `srcPtr_logged` and `owner_logged`. Same premises as `localsInLogG_lib4`, plus the family
and `hgp` (an `@g` pointer has provenance `some [aid]`: `GlobalsLog`). -/
theorem localsInLogG_lib6_transfer {p : Equiv.Fragment.Prog} {ex : Option local_id} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x ex) (hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) (hF6 : Equiv.Fragment.InF6 p)
    (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ RelF3.dvPtrs v,
      Equiv.Whole.RelF6.LeafProv6 wild p)
    (hcode : x.top.code = i :: c) (hNW : ¬ Equiv.Whole.F6.BadWild F x)
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove) :
    LocalsInLogG (Equiv.Corr.lower p) (nextPos x c st' log') ex ∧ GlueF4.MemInLogG (Equiv.Corr.lower p) (nextPos x c st' log') := by
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hzr, hrM, rfl⟩ :=
    libIntr_run_inv6 hF6 F i x.top.va x.st st' n hli hi hrun
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  have hnm : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free" := by
    have hm : (string% "malloc") = string.ofString "malloc" := by decide +kernel
    have hf : (string% "free") = string.ofString "free" := by decide +kernel
    constructor <;> rintro rfl
    · rw [← hm, Equiv.Ops.heap_names_intrinsic.1] at hn; rcases hn with h | h <;> cases h
    · rw [← hf, Equiv.Ops.heap_names_intrinsic.2.1] at hn; rcases hn with h | h <;> cases h
  have hmc := memIntrCallOk_walk6 hF6 hd hvb him n hli hnm
  have hvoid : ∃ k, id = IVoid k := by
    cases id with
    | IVoid k => exact ⟨k, rfl⟩
    | IId k => simp [Equiv.Corr.memIntrCallOk] at hmc
  obtain ⟨k, rfl⟩ := hvoid
  have hco := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hF6 hd hvb him ⟨_, _, _, _, rfl⟩
  have hargs : ∀ a ∈ args, Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) a.1 = true := by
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
      have hsrc6 := srcPtr_logged6 (x := x) (ex := ex) hv1 (hargs args[1] (List.mem_of_getElem? ha1))
        (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at this
          have := this.2 args[1] (List.mem_of_getElem? ha1)
          simpa using this) hLG hLv hgp
      -- a wildcard source pointer is an access through a pointer with no allocation id: `BadWild`
      have hsrc : sp.2 = some [] ∨ ∃ aid, sp.2 = some [aid] ∧
          (GlueF4.logG (Equiv.Corr.lower p) x aid).isSome = true := by
        rcases hsrc6 with h | h | h
        · exact .inl h
        · exact .inr h
        · exfalso
          have hat : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) args[1].1.2 = true := by
            have := hargs args[1] (List.mem_of_getElem? ha1)
            simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this; exact this.2
          refine hNW ⟨args[1].1, sp, ?_, Equiv.Whole.ArgvSealedF6.evalTo_of_run hat hv1, ?_⟩
          · rcases args with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
            · simp at h1
            · simp at h1
            · simp only [Equiv.Whole.F6.headAccessOps, Equiv.Whole.RunHypF3.headAccess,
                Equiv.Whole.GlueF4.headMemIntr, hcode]
              rcases hn with h' | h' <;>
                simp [Equiv.Corr.memIntr?, h', Equiv.Whole.GlueF4.intrAccesses]
          · obtain ⟨z0, pr⟩ := sp
            simp only at h; subst h; rfl
      obtain ⟨aid1, rfl, h1⟩ := owner_logged6 hMF.inv hsrc hz hac
      exact ⟨z', aid1, hz, h1⟩

open Equiv.Whole.RelF3 in
/-- **`WalkLibTransferF5.localsInLogG_libFresh5` at F6** (`InF6 p` and `MemF6` for `f5frD?` and
`MemF3`; otherwise F5's statement word for word).
F4's docstring: **A library call's newly logged id had no byte**
(`localsInLogG_libGen`'s `hfresh`). Only
`malloc` logs (`logAfterLib`), at its result's id; by `libIntr_run_inv` and `malloc_intr_aid` that is
`next_provenance` of Vellvm's counter, which `ProvBound` makes neither mapped nor Vellvm-only, while
every byte's id is one or the other (`MemRel.bytesV`). As `RelF4Walk.localsInLogG_fresh` for
`alloca`. -/
theorem localsInLogG_libFresh6 {p : Equiv.Fragment.Prog} {μ : Equiv.Bridge.MemMap} {mem : Mem} (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hF6 : Equiv.Fragment.InF6 p) (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (hMF : MemF6 μ x.st.1 mem wild Ad) :
    ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠
        some (mb, some aid) := by
  intro aid
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, -, -, hσ, rfl⟩ :=
    libIntr_run_inv6 hF6 F i x.top.va x.st st' n hli hi hrun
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
/-- **`WalkLibTransferF5.localsInLogG_lib5_malloc` at F6** (`InF6 p` and `MemF6` for `f5frD?` and
`MemF3`; otherwise F5's statement word for word). F4's docstring: **The `malloc` case of `localsInLogG_lib4`**. Through
`localsInLogG_libGen`: the globals are kept (`callWrite`); the
log grows by `hext` (`libLive4`'s, in `walk_lib_ok4`'s scope); `hfresh` is `localsInLogG_libFresh`;
the result local is a pointer whose one aid is the one `logAfterLib` logs, and the other locals are
old; a byte of the new heap block is poison (`mbAids = []`), and every other byte is old. Uses only
`libIntr_run_inv` (proved, `LibInv.libIntr_run_inv'`). -/
theorem localsInLogG_lib6_malloc {p : Equiv.Fragment.Prog} {ex : Option local_id} {μ : Equiv.Bridge.MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x ex) (hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) x) (hF6 : Equiv.Fragment.InF6 p)
    (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hn : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc) :
    LocalsInLogG (Equiv.Corr.lower p) (nextPos x c st' log') ex ∧ GlueF4.MemInLogG (Equiv.Corr.lower p) (nextPos x c st' log') := by
  have hfresh := localsInLogG_libFresh6 F x i st' log' n hli hrun hlog hF6 hi hMF
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hdvs, -, hσ, rfl⟩ :=
    libIntr_run_inv6 hF6 F i x.top.va x.st st' n hli hi hrun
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


open Equiv.Whole.RelF3 in
/-- **`WalkLibLocalsF5.localsInLogG_lib5` at F6** (`InF6 p` and `MemF6` for `f5frD?` and `MemF3`;
otherwise F5's statement word for word): a `malloc`, `free` or `llvm.mem*` step keeps
`LocalsInLogG` and `MemInLogG`. F5's dispatcher, over this file's twins. -/
theorem localsInLogG_lib6' {p : Equiv.Fragment.Prog} {ex : Option local_id} {μ : Equiv.Bridge.MemMap}
    {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab)
    (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : GlueF4.logAfterLib F i x.st st' x.log log')
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x ex) (hMLG : GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false)
    (hF6 : Equiv.Fragment.InF6 p)
    (hi : ∃ d vb, d ∈ (Equiv.Corr.lower p).m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v,
      Equiv.Whole.RelF6.LeafProv6 wild p)
    (hcode : x.top.code = i :: c) (hNW : ¬ Equiv.Whole.F6.BadWild F x)
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log') :
    LocalsInLogG (Equiv.Corr.lower p) (nextPos x c st' log') ex ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) (nextPos x c st' log') := by
  by_cases hmal : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
  · exact localsInLogG_lib6_malloc F x i c st' log' n hli hrun hlog hext hLG hMLG hF6 hi hMF hmal
  by_cases htr : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memcpy ∨
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_memmove
  · exact localsInLogG_lib6_transfer F x i c st' log' n hli hrun hlog hLG hMLG hxa hF6 hi hMF hLv hcode hNW hgp htr
  -- `free`, `memset`: no new aid in a local or a byte
  have hnm : n ≠ string.ofString "malloc" := fun h => hmal (h ▸ Equiv.Sim.MallocSim4.lookup_malloc)
  have hlog' := RelF4.logAfterLib_not_malloc_eq F i x.st st' x.log log' n hli hnm hlog
  subst hlog'
  obtain ⟨id, dt, args, anns, md, dvs, σ', v, -, -, -, hr, rfl⟩ :=
    libIntr_run_inv6 hF6 F i x.top.va x.st st' n hli hi hrun
  have hcp : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memcpy :=
    fun h => htr (.inl h)
  have hmv : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n ≠ some .Intr_memmove :=
    fun h => htr (.inr h)
  obtain ⟨hbf, rfl⟩ := LibInv.intr_from _ _ _ _ _ _ _ hcp hmv hmal hr
  refine RelF4.localsInLogG_libGen x c _ x.log ?_ (Equiv.Whole.RunHypF3.LogExt.refl _) (fun _ h => .inl h)
    ?_ ?_ hLG hMLG
  · cases id <;> rfl
  · intro j u hu hj aid ha
    left
    cases id with
    | IId y =>
      simp only [Equiv.Sim.Call.callWrite, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hu
      split at hu
      · cases hu; simp [RelF3.dvAids, Vellvm.Semantics.Implementations.Memory.NONE] at ha
      · exact ⟨j, u, hu, hj, ha⟩
    | IVoid _ => exact ⟨j, u, hu, hj, ha⟩
  · intro a mb aid0 hb
    have hb' : read_byte_raw_mem (Equiv.Ops.memV σ') a = some (mb, some aid0) := by
      cases id <;> exact hb
    rcases hbf a mb (some aid0) hb' with h | h
    · exact .inl h
    · right; right
      intro aid ha
      rcases h with ⟨v, rfl⟩ | rfl
      · simp [GlueF4.mbAids] at ha
      · simp [GlueF4.mbAids, Vellvm.Semantics.MemoryBytes.poison_memory_byte, GlueF4.mbitAids] at ha



section Examples

/-! `srcPtr_logged6`'s conclusion at `wild := true` gains `sp.2 = none`. **Instance**: the wildcard
source pointer `(a, none)` (`wild_inside.ll`'s `%p`) meets it by that case (`srcCase6_wild`).
**Mutation**: it meets neither of `srcPtr_logged5`'s two cases, whatever the log says
(`not_srcCase5_wild`), so the third case is needed. `localsInLogG_lib6_transfer` refutes it at a
`memcpy`/`memmove` head through `¬ F6.BadWild`. -/

/-- **Instance**: the wildcard pointer meets `srcPtr_logged6`'s conclusion. -/
theorem srcCase6_wild (a : Z) (L : N → Prop) :
    (a, (none : Option (List N))).2 = some [] ∨ (∃ aid, (a, (none : Option (List N))).2 = some [aid] ∧ L aid) ∨
      (a, (none : Option (List N))).2 = none :=
  .inr (.inr rfl)

/-- **Mutation**: it does not meet `srcPtr_logged5`'s (F5's two cases). -/
theorem not_srcCase5_wild (a : Z) (L : N → Prop) :
    ¬ ((a, (none : Option (List N))).2 = some [] ∨ ∃ aid, (a, (none : Option (List N))).2 = some [aid] ∧ L aid) := by
  simp

end Examples

end Equiv.Whole.WalkLibLocalsF6

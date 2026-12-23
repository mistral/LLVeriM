import Equiv.Whole.CallPremData
import Equiv.Whole.UBFreePrefixLockCallTarget
import Equiv.Whole.EntryF2
import Equiv.Whole.CallGlue
import Equiv.Whole.UBFreeF4ConverseAllocSize

/-!
# The arity of an F4 call

At a `Reach4` position whose head is a call, every `CallPrem` of it passes as
many arguments as the definition `dfg` that its function value `fv` denotes has parameters.

Proof.
1. `CallPremData.callPrem_data`: the call is `@f(as)`, its call-time arguments are
   `callArgs as dvs` with `dvs.length = as.length`, and `@f` is bound to `fv`.
2. `name_of_lookup`: `@f` is `dfg`'s name. Every name of the entry table is bound to a pointer
   with its own allocation id (`MainEntryF4.Tab`), and a name outside the table is unbound.
3. `src_call`: the call is the lowering of a source call `@f(as0)` of a block of a source
   definition, with `as0.length = as.length` (`resolve_instr` and `tfmap` keep the arguments).
4. `fxfr?`'s `callX`: the prototype of `@f` in the signature table is the source definition
   `d0` of `dfg` (`find_sig`, names `Nodup`), and `sigX` gives `tyEqL ps (as0 types)`.
5. `ProtoRel` relates `ps` to LLVM2Lean's `fn.ty.params`, and `FuncRel.len` relates those to
   `df_args dfg`, at `dfg`'s index.
-/

namespace Equiv.Whole.PrefixLockCallArity

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Syntax.ModuleRefs Vellvm.Syntax.Traversal Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.IPtrInfinite Vellvm.Semantics.TopLevel
open Vellvm.Semantics.LLVMEvents Vellvm.Semantics.InterpretationStack Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT isCall)
open Equiv.Whole.GlueF4 (Reach4)
open Equiv.Whole.VNormRunner (CallPrem)
open Equiv.Fragment (defs defNames defSigs)
open Equiv.FragX (fxfr? defX blockX instrX callX sigX tyEqL blocksOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

theorem nodup_map_inj {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ a ∈ l, ∀ b ∈ l, g a = g b → a = b
  | [], _, a, ha, _, _, _ => by simp at ha
  | c :: l, h, a, ha, b, hb, he => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · rw [ha1, hb1]
    · subst ha1; exact (h.1 (by rw [he]; exact List.mem_map_of_mem hb1)).elim
    · subst hb1; exact (h.1 (by rw [← he]; exact List.mem_map_of_mem ha1)).elim
    · exact nodup_map_inj h.2 a ha1 b hb1 he

theorem tyEqL_len : ∀ {ps as : List typ}, tyEqL ps as = true → ps.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [tyEqL, Bool.and_eq_true] at h
    simp [tyEqL_len h.2]
  | [], _ :: _, h => by simp [tyEqL] at h
  | _ :: _, [], h => by simp [tyEqL] at h

/-- The signature table of `fxfr?` finds a definition's own prototype under its name. -/
theorem find_sig {p : Equiv.Fragment.Prog} (hnd : (defNames p).Nodup)
    {d0 : definition typ (block typ × List (block typ))} (hd0 : d0 ∈ defs p)
    (L : List (function_id × typ)) :
    (defSigs p ++ L).find? (fun d => d.1 == d0.df_prototype.dc_name) =
      some (d0.df_prototype.dc_name, d0.df_prototype.dc_type) := by
  rw [Equiv.Corr.Lower.defNames_eq] at hnd
  have hmem : (d0.df_prototype.dc_name, d0.df_prototype.dc_type) ∈ defSigs p :=
    List.mem_map_of_mem hd0
  rw [List.find?_append]
  obtain ⟨e, he⟩ : ∃ e, (defSigs p).find? (fun d => d.1 == d0.df_prototype.dc_name) = some e := by
    cases h : (defSigs p).find? (fun d => d.1 == d0.df_prototype.dc_name) with
    | some e => exact ⟨e, rfl⟩
    | none =>
      have := List.find?_eq_none.1 h _ hmem
      simp at this
  rw [he]
  have he1 := List.find?_some he
  have he2 := List.mem_of_find?_eq_some he
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 he2
  simp only [beq_iff_eq] at he1
  have := nodup_map_inj hnd d' hd' d0 hd0 he1
  subst this
  rfl

/-- **Step 2**: a global bound to the value of a definition's name, at a `Reach4` position, is that
name. -/
theorem name_of_lookup {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {F : FTab} {x : VPos}
    (hx : Reach4 p F x) {f : raw_id} {fv : dvalue} {d : definition dtyp (cfg dtyp)}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    (hf : Maps.lookup f x.st.2.2 = some fv)
    (hl : Maps.lookup (dc_name (df_prototype d)) x.st.2.2 = some fv) :
    f = dc_name (df_prototype d) := by
  obtain ⟨fv0, a, s0, x0, -, he, hs, -, -, -, hP⟩ := hx
  have hg : x.st.2.2 = s0.2.2 := hs.genv_eq.trans (Equiv.Whole.GlueF4.vMainEntry_genv_eq he)
  obtain ⟨df, -, -, -, -, -, -, hmain, hn, -⟩ := he
  rw [hg] at hf hl
  have hni := Equiv.Whole.HniFX.hni_of_F4 p hp
  obtain ⟨hM, hal, hv⟩ := Equiv.Whole.EntryPinReal.entry_hyps hp hc
  obtain ⟨F1, fv1, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl
      (Equiv.Whole.BaFX.mcfg_ba_F4 p hp) hM.nodup hni hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain rfl := Equiv.Whole.GlueF4.vpre_det hV hP.1
  have m2 := Equiv.Whole.EntryPinReal.def_mem_tab hni hd
  obtain ⟨a2, aid2, e2, -⟩ := hA.2.2.1 _ m2
  have hin : f ∈ (Equiv.Ops.MainEntryF4.declTab ((Equiv.Corr.lower p).m_declarations ++
      (Equiv.Corr.lower p).m_definitions.map df_prototype) ++
      Equiv.Ops.MainEntryF4.globTab (Equiv.Corr.lower p).m_globals).map Prod.fst := by
    refine Classical.byContradiction fun hn' => ?_
    rw [hA.2.2.2.1 f hn'] at hf
    cases hf
  obtain ⟨q1, m1, rfl⟩ := List.mem_map.1 hin
  have e1 : Maps.lookup q1.1 s1.2.2 = some (Equiv.Ops.vptr (a2, some [aid2])) := hf.trans (hl.symm.trans e2)
  exact hA.2.2.2.2.1 _ m1 _ m2 a2 a2 aid2 e1 e2

/-- **Step 3**: a call of a lowered block comes from a source call to the same global, with as
many arguments. -/
theorem src_call {p : Equiv.Fragment.Prog} {d : definition dtyp (cfg dtyp)}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {b : block dtyp} (hb : b ∈ blks (df_instrs d))
    {id : instr_id} {t : dtyp} {f : raw_id} {as : List (texp dtyp × List param_attr)}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)}
    (hi : ((id, INSTR_Call (t, EXP_Ident (ID_Global f)) as anns []), md) ∈ b.blk_code) :
    ∃ d1 ∈ defs p, Equiv.Corr.Lower.lowerDef ((resolve_module_refs p).flatMap type_defs_of)
        (metadata_defs p) (attribute_groups p) (callee_attrs p) d1 = d ∧
      ∃ b1 ∈ blocksOf d1, ∃ (id0 : instr_id) (t0 : typ) (as0 : List (texp typ × List param_attr))
        (anns0 : List (annotation typ)) (obs0 : List (operand_bundle typ)) (md0 : List (metadata typ)),
        ((id0, INSTR_Call (t0, EXP_Ident (ID_Global f)) as0 anns0 obs0), md0) ∈ b1.blk_code ∧
        as0.length = as.length := by
  rw [Equiv.Corr.Lower.lower_defs, List.mem_map] at hd
  obtain ⟨d1, hd1, rfl⟩ := hd
  refine ⟨d1, hd1, rfl, ?_⟩
  have hb' : b ∈ (Equiv.Corr.Lower.lowerDef ((resolve_module_refs p).flatMap type_defs_of)
      (metadata_defs p) (attribute_groups p) (callee_attrs p) d1).df_instrs.blks := hb
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hb'
  obtain ⟨b1, hb1, rfl⟩ := hb'
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm0, heq⟩ := hi
  simp only [Prod.mk.injEq] at heq
  obtain ⟨⟨-, heq⟩, -⟩ := heq
  cases i0 with
  | INSTR_Call fn0 as0 anns0 obs0 =>
    rcases fn0 with ⟨t0, e0⟩
    simp only [resolve_instr, merge_callee_attrs] at heq
    have key : ∀ (as1 : List (texp typ × List param_attr)) (anns1 : List (annotation typ)),
        as1.length = as0.length →
        tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
          (INSTR_Call (t0, e0) as1 (expand_annotations (attribute_groups p) anns1) obs0) =
          INSTR_Call (t, EXP_Ident (ID_Global f)) as anns [] →
        ∃ id0 t0 as0' anns0 obs0 md0,
          ((id0, INSTR_Call (t0, EXP_Ident (ID_Global f)) as0' anns0 obs0), md0) ∈ b1.blk_code ∧
          as0'.length = as.length := by
      intro as1 anns1 hlen h
      simp only [tfmap, instr.INSTR_Call.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, he⟩, has, -, -⟩ := h
      cases e0 with
      | EXP_Ident idt =>
        cases idt with
        | ID_Global f0 =>
          simp only [ft_exp] at he
          injection he with he
          injection he with he
          refine ⟨id0, t0, as0, anns0, obs0, md0, ?_, ?_⟩
          · have : f0 = f := he
            subst this; exact hm0
          · rw [← has, List.length_map, hlen]
        | ID_Local _ => simp [ft_exp] at he
      | _ => simp [ft_exp] at he
    split at heq
    · split at heq
      · exact ⟨b1, hb1, key _ _ (by
          rw [← List.length_map (f := Prod.fst), Equiv.Corr.LowerF4.merge_arg_fst, List.length_map]) heq⟩
      · exact ⟨b1, hb1, key _ _ rfl heq⟩
    · exact ⟨b1, hb1, key _ _ rfl heq⟩
  | _ => simp [resolve_instr, tfmap] at heq

/-- **Step 4**: the source calls of an F4 program pass as many arguments as their callee's
prototype has parameters (`fxfr?`'s `callX` and `sigX`). -/
theorem src_arity {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4 p)
    {d1 d0 : definition typ (block typ × List (block typ))} (hd1 : d1 ∈ defs p) (hd0 : d0 ∈ defs p)
    {b1 : block typ} (hb1 : b1 ∈ blocksOf d1) {id0 : instr_id} {t0 : typ}
    {as0 : List (texp typ × List param_attr)} {anns0 : List (annotation typ)}
    {obs0 : List (operand_bundle typ)} {md0 : List (metadata typ)}
    (hm0 : ((id0, INSTR_Call (t0, EXP_Ident (ID_Global d0.df_prototype.dc_name)) as0 anns0 obs0), md0) ∈
      b1.blk_code)
    {r : typ} {ps : List typ} {va : Bool} (hty : d0.df_prototype.dc_type = TYPE_Function r ps va) :
    ps.length = as0.length := by
  unfold Equiv.Fragment.InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, -⟩, hnd⟩, hdefs⟩, -⟩, -⟩ := hp
  have hnd' : (defNames p).Nodup := by
    exact List.Nodup.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)) (of_decide_eq_true hnd)
  have hx := hdefs d1 hd1
  unfold defX at hx
  simp only at hx
  generalize (if Equiv.Fragment.isMain _ = true then _ else _) = rt? at hx
  rcases rt? with _ | rt
  · simp at hx
  · simp only [Bool.and_eq_true, List.all_eq_true] at hx
    have hbx := hx.1.1.2 _ hb1
    unfold blockX at hbx
    simp only [Bool.and_eq_true, List.all_eq_true] at hbx
    have hix := (hbx.1.2 _ hm0).1
    simp only [instrX, Bool.or_eq_true] at hix
    rcases hix with (h | h) | h
    · cases id0 <;> simp [Equiv.Fragment.instrOk] at h
    · simp only [callX, Bool.and_eq_true] at h
      have hs1 := h.1.1.1.1.1.1.1
      rw [find_sig hnd' hd0] at hs1
      simp only [hty, sigX] at hs1
      cases va
      · simp only [Bool.and_eq_true] at hs1
        rw [tyEqL_len hs1.2, List.length_map]
      · simp at hs1
    · cases id0 <;> simp [Equiv.FragX.instrF3] at h

/-- **The arity of an F4 call**: at a `Reach4`
position whose head `i` is a call, a `CallPrem` of `i` whose function value `fv` denotes the
definition `dfg` passes `dfg`'s number of parameters. -/
theorem callArity_reach4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {file : String}
    {ws : List Equiv.Corr.FnWit} (hs : Equiv.Whole.UBFreeF4.Setting p m file)
    (hC : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) {F : FTab} {x : VPos}
    (hx : Equiv.Whole.GlueF4.Reach4 p F x) {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    {s1 : FusedS} {dt : dtyp} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {kV : exc ⊕ dvalue → CFGtop Unit} {dfg : definition dtyp (cfg dtyp)}
    (hc : x.top.code = i :: c) (hi : Equiv.Whole.RunHypF3.isCall i = true)
    (hP : CallPrem F (denote_instr i x.top.va) x.st dt cc fv args kV s1)
    (hfv : lookup_defn fv F = some (denote_function dfg))
    (hdm : dfg ∈ (Equiv.Corr.lower p).m_definitions)
    (hl : Maps.lookup (dc_name (df_prototype dfg)) x.st.2.2 = some fv) :
    (df_args dfg).length = args.length := by
  obtain ⟨-, id, t, f, as, anns, md, dvs, rfl, rfl, hlen, hf⟩ :=
    Equiv.Whole.CallPremData.callPrem_data hs hx hc hi hP
  have hfn := name_of_lookup hs.1 hs.2.2.1 hx hdm hf hl
  -- `dfg` is the lowering of the `k`-th source definition `d0`
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hdm
  have hdk' : (Equiv.Corr.lower p).m_definitions[k]? = some dfg := List.getElem?_eq_some_iff.2 ⟨hk, hdk⟩
  have hdk0 := hdk'
  rw [Equiv.Corr.Lower.lower_defs, List.getElem?_map] at hdk'
  obtain ⟨d0, hd0k, heq0⟩ := Option.map_eq_some_iff.1 hdk'
  have hd0 : d0 ∈ defs p := List.mem_of_getElem? hd0k
  have hf0 : f = d0.df_prototype.dc_name := by rw [hfn, ← heq0]; rfl
  subst hf0
  -- the source call and its arity
  obtain ⟨d, hd, b, hb, hiv⟩ := Equiv.Whole.CallPremState.Reach4.head_mem hx hc
  obtain ⟨d1, hd1, -, b1, hb1, id0, t0, as0, anns0, obs0, md0, hm0, has0⟩ := src_call hd hb hiv
  -- LLVM2Lean's `k`-th function: `ProtoRel` and `FuncRel`
  have hPR := hs.2.2.1.2
  have hk' : k < m.funcs.size := hPR.1 ▸ (List.getElem?_eq_some_iff.1 hd0k).1
  have hfk : m.funcs[k]? = some m.funcs[k] := Array.getElem?_eq_getElem hk'
  obtain ⟨-, r, ps, va, hty, -, -, hTL⟩ := Equiv.Whole.EntryF2.protoRel_at hPR hd0k hfk
  have hps := src_arity hs.1 hd1 hd0 hb1 hm0 hty
  obtain ⟨a, w, ha, -, hFR⟩ := Equiv.Whole.Scope.forall3_get hC.funcs (k := k) (b := m.funcs[k])
    (by simp)
  have haf : a = dfg := Option.some.inj (ha.symm.trans hdk0)
  subst haf
  have hlenA := hFR.len
  have hT := Equiv.Ops.tyList_len hTL
  simp only [List.length_map] at hT
  simp only [Equiv.Sim.Call.callArgs, List.length_zip, List.length_map, hlen, Nat.min_self]
  omega

end Equiv.Whole.PrefixLockCallArity

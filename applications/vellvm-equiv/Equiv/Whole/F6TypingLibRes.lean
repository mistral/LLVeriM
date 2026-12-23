import Equiv.Whole.F6TypingLocalsFit
import Equiv.Whole.LibIntrInvF5
import Equiv.Corr.FactsF6Heads
import Equiv.Whole.F6TypingLibResIo

/-!
# `LibResultLeaf`

`libResultLeaf` proves the leaf `LibResultLeaf` (`F6TypingLocalsFit`) from `LibCallStep`'s two
arms: `libRes_intr` (intrinsics) and `libRes_io` (`puts`/`putchar`), joined by `libRes_of`.
-/

namespace Equiv.Corr.FactsF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)

set_option autoImplicit false

/-- `libDecls`' `malloc` returns a pointer. -/
def mallocRetPtr : typ → Bool
  | TYPE_Function (TYPE_Pointer _) _ _ => true
  | _ => false

theorem libDecls_mallocRetPtr :
    (libDecls.find? (fun l => l.1 == nm "malloc")).all (fun x => mallocRetPtr x.2) = true := by
  decide +kernel

theorem mallocRetPtr_match {ft dt : typ}
    (h : (match ft, dt with
      | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
      | _, _ => false) = true) (hf : mallocRetPtr ft = true) :
    ∃ r ps va, dt = TYPE_Function (TYPE_Pointer r) ps va := by
  unfold mallocRetPtr at hf; split at hf <;> simp at hf
  cases dt with
  | TYPE_Function r ps va =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, hr⟩, -⟩ := h
    cases r <;> simp [tyEq] at hr
    exact ⟨_, ps, va, rfl⟩
  | _ => simp at h

/-- A declared `malloc` of F4+ returns a pointer (`libDecls`' prototype through `declOk`). -/
theorem mallocRet_of_declOk {p : Prog} {d : declaration typ} (h : declOk p d = true)
    (hm : d.dc_name = nm "malloc") : ∃ r, d.dc_type = TYPE_Function (TYPE_Pointer r) [TYPE_I 64] false := by
  obtain ⟨r0, hr0⟩ := mallocParams_of_declOk h hm
  simp only [declOk, Bool.and_eq_true] at h
  have h := h.1.1.1.1.1
  have hl := libDecls_mallocRetPtr
  rw [hm] at h
  revert h hl
  cases libDecls.find? (fun l => l.1 == nm "malloc") with
  | none => simp
  | some l =>
    intro h hl; rcases l with ⟨_, ft⟩
    obtain ⟨r, ps, va, he⟩ := mallocRetPtr_match h (by simpa using hl)
    rw [hr0] at he; cases he; exact ⟨r, hr0⟩

/-- **A call of the declared `malloc` is at `ptr`**: in a block of a definition of `lower p`, for
`p` in F6, a call `call dt @malloc(…)` has `dt = ptr` (`libDecls`' prototype through `declOk`, and
`callX`'s `sigX`). -/
theorem malloc_call_ptr {p : Prog} (hp : InF6 p) {d} (hd : d ∈ (lower p).m_definitions) {b}
    (hb : b ∈ blks (df_instrs d)) {id md} {dt : Vellvm.Syntax.DynamicTypes.dtyp} {args anns obs}
    (hi : ((id, INSTR_Call (dt, EXP_Ident (ID_Global (nm "malloc"))) args anns obs), md) ∈ b.blk_code) :
    dt = DTYPE_Base DTYPE_Pointer := by
  obtain ⟨ha, id0, i0, hx, he⟩ := instrX6_of_mem hp hd hb hi
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, hni⟩, -⟩ := hp'
  cases i0 with
  | INSTR_Call fn0 args0 anns0 obs0 =>
    obtain ⟨args', anns', hr, -⟩ := resolve_call_fst (attribute_groups p) (callee_attrs p) fn0 args0 anns0 obs0
    rw [hr] at he
    have hc : callX 6 (envOf p) ha id0 (INSTR_Call fn0 args0 anns0 obs0) = true := by
      simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
      rcases hx with (h | h) | ⟨-, h⟩
      · cases id0 <;> simp [instrOk] at h
      · cases id0 <;> exact h
      · cases id0 <;> simp [instrF3] at h
    rcases fn0 with ⟨t0, e0⟩
    simp only [tfmap] at he
    injection he with he1
    obtain ⟨hdt, hf0⟩ := Prod.mk.inj he1
    cases e0 <;> try (simp [callX] at hc; done)
    rename_i idt; cases idt <;> try (simp [callX] at hc; done)
    rename_i g
    rw [ft_exp] at hf0
    simp only [exp.EXP_Ident.injEq, ident.ID_Global.injEq] at hf0
    have hg : g = nm "malloc" := (ident.ID_Global.inj hf0).symm
    subst hg
    simp only [callX, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hf, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
    have hfd : (defSigs p).find? (fun d => d.1 == nm "malloc") = none := by
      cases h1 : (defSigs p).find? (fun d => d.1 == nm "malloc") with
      | none => rfl
      | some y =>
        exfalso
        have hm := List.mem_of_find?_eq_some h1
        have he := List.find?_some h1
        simp only [beq_iff_eq] at he
        simp only [defSigs, List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        have hn : d0.df_prototype.dc_name ∈ defNames p := by
          rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
        have := hni _ hn
        simp only at he; rw [he, LowerF4.malloc_intr] at this; cases this
    simp only [envOf, List.find?_append, hfd, Option.none_or] at hf
    revert hf
    cases hx : ((decls p).map (fun d => (d.dc_name, d.dc_type))).find? (fun d => d.1 == nm "malloc") with
    | none => simp
    | some y =>
      intro hf
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      simp only at he hf
      have hdc : declOk p d0 = true := by
        have := htle _ (LowerF4.mem_decls hd0)
        simpa [tleX, tleOk] using this
      obtain ⟨r, hr⟩ := mallocRet_of_declOk hdc he
      rw [hr] at hf
      simp only [sigX, Bool.and_eq_true] at hf
      have ht := hf.1
      cases t0 <;> simp [tyEq] at ht
      rw [hdt, Equiv.Corr.typ_to_dtyp_Pointer]
  | _ => simp [resolve_instr, tfmap] at he

end Equiv.Corr.FactsF6

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The intrinsic arm of `LibResultLeaf`**: a `LibCallStep.intr` step (`malloc`, `free`,
`llvm.mem*`) from a `Reach6` position of an F4/F5 program over the head call `((id, call dt fe …), md)`
writes `callWrite id v` with `v` fitting `dt`.
* `malloc`: `v` is a pointer (`RelF4.malloc_intr_aid`) and `dt = ptr` (`FactsF6.malloc_call_ptr`).
* `free`, `llvm.mem*`: the call is `call void` with no result (`freeCallOk`, `memIntrCallOk`), so
  the locals are unchanged and `v = NONE` fits `void`. -/
theorem libRes_intr {p : Equiv.Fragment.Prog} {F : FTab} {x y : VPos} {iid : instr_id} {dt : dtyp}
    {fe : exp dtyp} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    {c : code dtyp}
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (hx : Reach6 p F x)
    (hT : FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st))
    (hcode : x.top.code = ((iid, INSTR_Call (dt, fe) args anns obs), md) :: c)
    (hS : Equiv.Whole.GlueF4.LibCallStep F x y)
    (hn : ∃ n, Equiv.Whole.GlueF4.libIntr? ((iid, INSTR_Call (dt, fe) args anns obs), md) = some n) :
    ∃ v, fitsD dt v = true ∧ Equiv.Sim.VInstr.locals y.st =
      Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite iid v x.st) := by
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 fun h => h)
  have h6 : Equiv.Fragment.InF6 p := hp.elim (fun h => h.inF5.inF6) Equiv.Fragment.InF5.inF6
  obtain ⟨d, hd, hbm, -, -, -⟩ := hT
  obtain ⟨b, pre, hb, hbc⟩ :=
    (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix (reach4_of_reach6 hx)).1
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hvb : b ∈ blks (df_instrs d) := List.mem_of_find?_eq_some hb
  have hi : ((iid, INSTR_Call (dt, fe) args anns obs), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
  cases hS with
  | io fr i c' cs s s1 s' log dt' cc fv args' kV ld bs hc' hrun hni hlk hld =>
    obtain ⟨n, hn⟩ := hn
    simp only at hcode
    rw [hcode] at hc'
    obtain ⟨rfl, -⟩ := List.cons.inj hc'
    rw [hni] at hn; cases hn
  | intr fr i c' cs s s' log log' n hc' hli hrun hlog =>
    simp only at hcode ⊢
    rw [hcode] at hc'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
    obtain ⟨id', dt', args', anns', md', dvs, σ', v, he, -, -, hσ, rfl⟩ :=
      Equiv.Whole.LibIntrInvF5.libIntr_run_inv5' F _ fr.va s s' n hli hD ⟨d, b, hd, hvb, hi⟩ hrun
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at he
    obtain ⟨⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩ := he
    have hloc : ∀ w, Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite iid w (σ', s.2)) =
        Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite iid w s) := by
      intro w; cases iid <;> rfl
    by_cases hmal : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n = some .Intr_malloc
    · obtain ⟨addr, rfl⟩ := Equiv.Whole.RelF4.malloc_intr_aid _ _ _ _ _ _ _ hmal hσ
      have hnm : n = string.ofString "malloc" :=
        Equiv.Corr.FactsF6.string_eqb_true (Equiv.Whole.RelF4.eqb_malloc_of_lookup n hmal)
      subst hnm
      have hdt := Equiv.Corr.FactsF6.malloc_call_ptr h6 hd hvb hi
      subst hdt
      exact ⟨_, rfl, hloc _⟩
    · have hnm : n ≠ string.ofString "malloc" :=
        fun e => hmal (e ▸ Equiv.Sim.MallocSim4.lookup_malloc)
      have hvoid : ∃ k, iid = IVoid k ∧ dt = DTYPE_Base DTYPE_Void := by
        by_cases hfr : n = string.ofString "free"
        · subst hfr
          have hf := (Equiv.Whole.InF5Facts.heapCallOk_walk5 hD hd hvb hi).2 hli
          obtain ⟨k, _, _, _, _, he, hins, -⟩ := Equiv.Sim.FreeSim4.freeCallOk_parts hf
          simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at hins
          exact ⟨k, he, hins.1.1⟩
        · have hmc := Equiv.Whole.InF5Facts.memIntrCallOk_walk5 hD hd hvb hi n hli ⟨hnm, hfr⟩
          cases iid with
          | IId _ => simp [Equiv.Corr.memIntrCallOk] at hmc
          | IVoid k =>
            refine ⟨k, rfl, ?_⟩
            unfold Equiv.Corr.memIntrCallOk at hmc
            split at hmc
            · rename_i hm
              simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at hm
              exact hm.2.1.1
            · cases hmc
      obtain ⟨k, rfl, rfl⟩ := hvoid
      exact ⟨Vellvm.Semantics.Denotation.NONE, rfl, rfl⟩

/-- **The `puts`/`putchar` arm of `LibResultLeaf`** (the statement of `libRes_io`):
`LibResultLeaf` at a head call that is not an intrinsic (`libIntr? = none`), so the step is
`LibCallStep.io`. The call's result is an `i8` (`PrefixLockLibBodyRet.retO_puts`/`retO_putchar`) and
`dt` is the declared `i32` (`libDecls`' `puts`/`putchar` through `declOk` and `sigX`). -/
def LibIoResLeaf : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x y : VPos) (id : instr_id)
    (dt : dtyp) (fe : exp dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp))
    (c : code dtyp), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st) →
    x.top.code = ((id, INSTR_Call (dt, fe) args anns obs), md) :: c →
    Equiv.Whole.GlueF4.libIntr? ((id, INSTR_Call (dt, fe) args anns obs), md) = none →
    VStep6 (Equiv.Corr.lower p) F x y → Equiv.Whole.GlueF4.LibCallStep F x y →
    ∃ v, fitsD dt v = true ∧ Equiv.Sim.VInstr.locals y.st =
      Equiv.Sim.VInstr.locals (Equiv.Sim.Call.callWrite id v x.st)

/-- **`LibResultLeaf`** from its `puts`/`putchar` arm: the intrinsic arm is `libRes_intr`. -/
theorem libRes_of (hio : LibIoResLeaf) : LibResultLeaf := by
  intro p m F x y iid dt fe args anns obs md c hC hp hty hx hT hcode hV hS
  cases hn : Equiv.Whole.GlueF4.libIntr? ((iid, INSTR_Call (dt, fe) args anns obs), md) with
  | none => exact hio p m F x y iid dt fe args anns obs md c hC hp hty hx hT hcode hn hV hS
  | some n => exact libRes_intr hp hx hT hcode hS ⟨n, hn⟩

/-- **The `puts`/`putchar` arm**. Route:
`callOkD5_of_inF6'` + `callOkD5_parts`, `stO_callArgs5`, `libTable_lib`, `libIo_head_of_pin`,
`libBody_top`, and the `i8` result (`retO_puts`/`retO_putchar`) fitting the declared `i32`. -/
theorem libRes_io : LibIoResLeaf :=
  fun p m F x y iid dt fe args anns obs md c hC hp hty hx hT hcode hn hV hS =>
    LibResIo.libResult_io p m F x y iid dt fe args anns obs md c hC hp hty hx hT hcode hV hS hn

/-- **`LibResultLeaf`**. -/
theorem libResultLeaf : LibResultLeaf := libRes_of libRes_io

end Equiv.Whole.F6Typing

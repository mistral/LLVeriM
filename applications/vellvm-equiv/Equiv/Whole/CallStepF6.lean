import Equiv.Whole.RelF6Lock
import Equiv.Corr.FactsF6

/-!
# F6's call step (`RelF6Lock.CallStep6`)

`callStep6` proves `RelF6Lock.CallStep6`, the call step of F6's block lock, from `CorrWith`,
`InF6` and three named step hypotheses. It is `RelF4.call_step4`'s dispatch at F6: the head
instruction is a direct call of a non-intrinsic callee `@f`. That callee is either a definition
of `lower p` (`CallDef6`) or a declaration. A declaration is `puts` (`CallPuts6`) or `putchar`
(`CallPutchar6`).

* **Fragment facts, proved from `InF6`.**
  * `callX_six`: F6's calls are F5's.
  * `callOkD5_of_inF6`: every `call` of a block of a definition of `lower p` passes `callOkD5`.
    This is `InF5Facts.callOkD5_of_f5frD` without `f5frD?`. F6 has no Vellvm-side fragment, so it
    is `Equiv.Corr.LowerF5.callX5_ft` applied to the source block.
  * `libName_of_decl6`: a declared non-intrinsic callee is `puts` or `putchar`.
    This is `InF5Facts.libName_of_decl5`, from `declOkD` of the lowered declarations.
* **Named hypotheses.** Each is a `Prop` definition, not an axiom or a `sorry`.
  * `CallDef6`: the call of a definition, F5's `WalkCallF5.call_step5_def_gen` at F6.
    It needs a callee entry at `MemF6`/`InvF6`, F6's frame push (the lock, `AddrAgree`,
    `LiveAgree`), and argument simulation without `LocalsLive4`. `InvF6` does not give the
    liveness of every pointer that `OpdF5.call_sim5` takes. None of these exists yet.
  * `CallPuts6` and `CallPutchar6`: the library calls, `call_step5_puts`/`call_step5_putchar` at
    F6. Their conclusion is `StepF6Lib` (`LibStep6`, `MemF6` after the call).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6 StepF6Lib R_F6R stepF6_of_lib)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (CallStep6 Mid6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallStepF6

/-! ## Fragment facts: F6's calls on `lower p` -/

section Frag
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr (lower callOkD5 defNamesD declNamesD globNamesD hasAllocaD declOkD)
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn bare_of_defX)
open Equiv.Corr.FactsF6 (tyOk_six tatom_six defX6_parts defX6_of_inF6 lower_def_mem envOf)

/-- **F6's calls are F5's.** `callX k` only depends on `k` through `tatom k` (the arguments) and
`tyOk k` (the result), and both are the same at 6 as at 5 (`FactsF6.tatom_six`, `tyOk_six`). -/
theorem callX_six {env : Equiv.FragX.Env} {ha : Bool} {id : instr_id} {i : instr typ}
    (h : callX 6 env ha id i = true) : callX 5 env ha id i = true := by
  unfold callX at h ⊢
  split at h
  · rename_i t f args anns obs
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, fun a ha' => ?_⟩, h5⟩, ?_⟩, h7⟩, h8⟩
    · have := h4 a ha'
      exact ⟨tatom_six this.1, this.2⟩
    · revert h6; split <;> (intro h6; first | exact h6 | exact tyOk_six _ h6)
  · cases h

/-- The pieces of `fxfr? 6` that `callX5_ft` needs for `p`'s environment: the callees' attributes
are `immarg`-only (`CalleesImm`), every signature names a definition or a declaration
(`SigsIn`), and the memory intrinsics' and `malloc`/`free`'s prototypes are `libDecls`'
(`MemSigs`, `HeapSigs`). The proofs are `Equiv.Corr.LowerF5.lower_f5fr`'s, at `k = 6`. -/
theorem callEnv6 {p : Prog} (hp : InF6 p) :
    Equiv.Corr.LowerF4.CalleesImm (callee_attrs p) ∧
    SigsIn (envOf p).sigs (defNames p ++ (decls p).map (·.dc_name)) ∧
    Equiv.Corr.LowerF4.MemSigs (envOf p) ∧ Equiv.Corr.LowerF4.HeapSigs (envOf p) := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, hd⟩, hni⟩, -⟩ := h
  have hdc : ∀ d ∈ decls p, declOk p d = true := by
    intro d hd'
    have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
    simpa [tleX, tleOk] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Equiv.Corr.LowerF4.callees_imm
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro d rfl
      have := htle _ ht
      exact Equiv.Corr.LowerF4.imm_of_declOk (by simpa [tleX, tleOk] using this)
    · rintro d rfl
      have hd' : d ∈ defs p := by
        unfold defs; rw [List.mem_filterMap]; exact ⟨_, ht, rfl⟩
      obtain ⟨h1, h2⟩ := bare_of_defX (hd d hd')
      refine ⟨h1, ?_⟩
      simp only [List.all_eq_true] at h2 ⊢
      intro as has
      simp [List.isEmpty_iff.1 (h2 as has)]
  · intro f hf
    simp only [envOf] at hf
    rw [List.find?_append] at hf
    simp only [List.contains_append, Bool.or_eq_true]
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some x =>
      left
      have := Equiv.Corr.Lower.calls_rel p f (by rw [h1]; rfl)
      rwa [Equiv.Corr.Lower.defNamesD_lower] at this
    | none =>
      right
      rw [h1] at hf
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
      simp only [Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [List.mem_map] at hm
      obtain ⟨d, hd, rfl⟩ := hm
      simp only [beq_iff_eq] at he
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨d, hd, he⟩
  · intro f _ hmf x hx
    simp only [envOf] at hx
    rw [List.find?_append] at hx
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some y =>
      exfalso
      have hm := List.mem_of_find?_eq_some h1
      have he := List.find?_some h1
      simp only [beq_iff_eq] at he
      simp only [defSigs, List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      have hn : d0.df_prototype.dc_name ∈ defNames p := by
        rw [Equiv.Corr.Lower.defNames_eq]; exact List.mem_map_of_mem hd0
      have := hni _ hn
      simp only at he; rw [he, Equiv.Corr.LowerF4.memIntrinsic_intr hmf] at this; cases this
    | none =>
      rw [h1, Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      simp only at he ⊢
      exact Equiv.Corr.LowerF4.memProto_of_declOk (hdc d0 hd0) (by rw [he]; exact hmf)
  · intro f _ x hx
    simp only [envOf] at hx
    rw [List.find?_append] at hx
    cases h1 : (defSigs p).find? (fun d => d.1 == f) with
    | some y =>
      have hm := List.mem_of_find?_eq_some h1
      have he := List.find?_some h1
      simp only [beq_iff_eq] at he
      simp only [defSigs, List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      have hn : d0.df_prototype.dc_name ∈ defNames p := by
        rw [Equiv.Corr.Lower.defNames_eq]; exact List.mem_map_of_mem hd0
      have := hni _ hn
      simp only at he; rw [he] at this
      constructor <;> rintro rfl
      · rw [Equiv.Corr.LowerF4.malloc_intr] at this; cases this
      · rw [Equiv.Corr.LowerF4.free_intr] at this; cases this
    | none =>
      rw [h1, Option.none_or] at hx
      have hm := List.mem_of_find?_eq_some hx
      have he := List.find?_some hx
      simp only [beq_iff_eq] at he
      simp only [List.mem_map] at hm
      obtain ⟨d0, hd0, rfl⟩ := hm
      simp only at he ⊢
      exact ⟨fun hf => Equiv.Corr.LowerF4.mallocProto_of_declOk (hdc d0 hd0) (he.trans hf),
        fun hf => Equiv.Corr.LowerF4.freeProto_of_declOk (hdc d0 hd0) (he.trans hf)⟩

/-- **A `call` of a block of a definition of `lower p` passes `callOkD5`, for `p` in F6**
(`InF5Facts.callOkD5_of_f5frD` from `InF6`). The source instruction is `callX 6`, which is
`callX 5` (`callX_six`), and `Equiv.Corr.LowerF5.callX5_ft` lowers it. -/
theorem callOkD5_of_inF6 {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {vb : block dtyp} (hvb : vb ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp}
    {md : Equiv.Corr.VMd} (hi : ((id, i), md) ∈ vb.blk_code)
    (hc : ∃ fn args anns obs, i = .INSTR_Call fn args anns obs) :
    callOkD5 (defNamesD (lower p) ++ declNamesD (lower p)) (declNamesD (lower p))
      (globNamesD (lower p)) (hasAllocaD d) id i = true := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  obtain ⟨hCI, hs, hms, hhs⟩ := callEnv6 hp
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨hid, hi0⟩, -⟩ := he
  have hbx := hbs b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  have hx := (hbx.1.2 _ hm).1
  rw [Equiv.Corr.Lower.endo_iid] at hid
  subst hid
  obtain ⟨fn, args, anns, obs, rfl⟩ := hc
  cases i0 with
  | INSTR_Call fn0 args0 anns0 obs0 =>
    simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
    have hcx : callX 6 (envOf p) (hasAllocaDef d0) id0 (INSTR_Call fn0 args0 anns0 obs0) = true := by
      rcases hx with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · cases id0 <;> exact h
      · cases id0 <;> simp [instrF3] at h
    have := Equiv.Corr.LowerF5.callX5_ft (List.flatMap type_defs_of (resolve_module_refs p))
      (attribute_groups p) (callee_attrs p) hCI (envOf p) _ hs hms hhs (hasAllocaDef d0) id0
      (INSTR_Call fn0 args0 anns0 obs0) (callX_six hcx)
    rw [Equiv.Corr.LowerF3.hasAlloca_lower, Equiv.Corr.Lower.defNamesD_lower, Equiv.Corr.LowerF4.declNamesD_lower,
      Equiv.Corr.LowerF4.globNamesD_lower, ← hi0]
    exact this
  | _ => simp [resolve_instr, tfmap] at hi0

/-- **A declared callee that is not an intrinsic is `puts` or `putchar`, for `p` in F6**
(`InF5Facts.libName_of_decl5` from `InF6`): the lowered declarations are `declOkD`
(`Equiv.Corr.LowerF4.decl_ok4`), whose names are `libDecls`'. -/
theorem libName_of_decl6 {p : Prog} (hp : InF6 p) {f : function_id} (hf : f ∈ declNamesD (lower p))
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
      (.EXP_Ident (.ID_Global f) : exp dtyp) = none) :
    f = nm "puts" ∨ f = nm "putchar" := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨dcl, hdm, rfl⟩ := List.mem_map.1 hf
  have hok : declOkD dcl = true := by
    rw [Equiv.Corr.LowerF4.lower_decls', List.mem_map] at hdm
    obtain ⟨d, hd', rfl⟩ := hdm
    have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
    exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p) (Equiv.Corr.LowerF4.groups_noNofree p) d
      (by simpa [tleX, tleOk] using this)
  simp only [declOkD, Bool.and_eq_true, List.contains_iff_mem] at hok
  have hl := hok.1.1.1.1
  simp only [libDecls, List.map, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with h | h | h | h | h | h | h | h | h | h <;> rw [h] at hni ⊢
  all_goals first | exact .inl rfl | exact .inr rfl | (exfalso; exact absurd hni (by decide +kernel))

end Frag

/-! ## The named call steps and the dispatch -/

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The call of a definition, F6** (named hypothesis; `WalkCallF5.call_step5_def_gen` at F6):
at a `CallStep6` position whose head calls `@f`, a definition of `lower p`, F6's machine takes
the call (`StepF6`). At `wild`: `Mid6 … wild` to `StepF6 … wild` over
`R_F6R … wild`; the default is `wild := false`. -/
def CallDef6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    ∀ (id : instr_id) (dt : dtyp) (f : function_id)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global f)) args anns obs), md) :: rest' →
      Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (.EXP_Ident (.ID_Global f) : exp dtyp) = none →
      f ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) →
      StepF6 F m o (Equiv.Corr.lower p) (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild Rq Ad) μ x cv cl
        wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **The call of a library function `@g`, F6** (`WalkCallF5.call_step5_puts`/`_putchar` at
F6): a declaration `g` of `lower p` called at a `CallStep6` position steps as `StepF6Lib`. At
`wild`: from `Mid6 … wild`, over `R_F6R … wild`. -/
def CallLibAt6 (g : String) (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    ∀ (id : instr_id) (dt : dtyp)
      (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd) (rest' : code dtyp),
      x.top.code =
        ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm g))) args anns obs), md) :: rest' →
      Equiv.FragX.nm g ∈ Equiv.Corr.declNamesD (Equiv.Corr.lower p) →
      StepF6Lib F m o (Equiv.Corr.lower p) (fun μ x cv cl => R_F6R p ws m F genv o μ x cv cl wild Rq Ad) μ x cv cl
        Bx

/-- **`puts`, F6** (named hypothesis; `WalkCallF5.call_step5_puts` at F6). -/
abbrev CallPuts6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  CallLibAt6 p ws m F genv o "puts" wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **`putchar`, F6** (named hypothesis; `WalkCallF5.call_step5_putchar` at F6). -/
abbrev CallPutchar6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  CallLibAt6 p ws m F genv o "putchar" wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **The call step, F6** (`RelF4.call_step4` at F6). The head calls a non-intrinsic `@f`
(`callOkD5_of_inF6`: a direct call of a name of `lower p`). If `@f` is a definition, the step is
`CallDef6`. If it is a declaration, it is `puts` or `putchar` (`libName_of_decl6`), and the
step is `CallPuts6` or `CallPutchar6`. At any `wild`: the dispatch
reads only `Mid6`'s code and block, which do not depend on `wild`; likewise at any request map `Rq`,
address agreement `Ad` and excuse predicate `Bx`. -/
theorem callStep6 {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (hp : Equiv.Fragment.InF6 p)
    (hDef : CallDef6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) (hPuts : CallPuts6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hPutchar : CallPutchar6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) : CallStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM id dt fe args anns obs md rest' hcode hni
  have hM' := hM.toMid
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE,
    hV, hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, -⟩ := hM'
  obtain ⟨-, hpcode, -, -⟩ := hpos x rfl
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((id, INSTR_Call (dt, fe) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0, ← hpcode, hcode]; simp
  have hok := callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  match fe, hok with
  | .EXP_Ident (.ID_Global f), hok =>
    simp only [Equiv.Corr.callOkD5, Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hok
    rcases hok.1.1.1.1.1.1.1.1 with hfd | hfl
    · exact hDef hH hS hG hGLog hLib hR hM id dt f args anns obs md rest' hcode hni hfd
    · refine stepF6_of_lib ?_
      rcases libName_of_decl6 hp hfl hni with rfl | rfl
      · exact hPuts hH hS hG hGLog hLib hR hM id dt args anns obs md rest' hcode hfl
      · exact hPutchar hH hS hG hGLog hLib hR hM id dt args anns obs md rest' hcode hfl

end Steps

end Equiv.Whole.CallStepF6

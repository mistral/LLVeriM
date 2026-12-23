import Equiv.Whole.CallStepF6
import Equiv.Whole.PutsStrF6
import Equiv.Sim.CallF5
import Equiv.Sim.CallF6
import Equiv.Whole.LibIOPlainF4
import Equiv.Whole.InF5Facts
import Equiv.Whole.RelF4Lock
import Equiv.Whole.LibCallL4
import Equiv.Whole.WildPairsF6Push
import Equiv.Whole.WalkOkF6

/-!
# F6's library calls (`CallStepF6.CallPuts6` / `CallPutchar6`)

`callPuts6` and `callPutchar6` prove the two library-call hypotheses of `CallStepF6.callStep6`
from `CorrWith` and `InF6`. They are `WalkCallF5.call_step5_puts`/`call_step5_putchar` at F6:
`MemF6`/`InvF6` for `MemF3`/`InvF4`, F6's machine (`VStep6`, `OracleFrom6`, `Rq6`) for F5's, and the
fragment facts from `InF6` (`Corr.FactsF6`, `CallStepF6.callOkD5_of_inF6`) for `f5frD?`'s.

* `putchar(x)`: the argument is an `i32` operand, the call writes no memory and reads no internal
  answer (`Rq6 x = []` at a call head), so the resumed pair is `R_F6R` after one `VStep6` step.
* `puts(@g)`: the argument is a global's base pointer (`libArgsOkD`); the string read is
  `PutsStrF4.puts_string_cases` over `MemF6`. F6 has no `NoFrag4`, so a fragment byte in the
  string is one more case of the walk.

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
open Equiv.Whole.CallStepF6 (CallPuts6 CallPutchar6)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6 LiveF6 LocalsLiveF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (StepF6Lib R_F6R LibStep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Bridge (TyRel ValRel)
open Equiv.Sim.CallF3 (PlainVS)
open Equiv.Sim.InstrF4Mem (EvalsTo)
open Equiv.Sim.OpdF5 (atomVal5)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.CallLibF6

section PutcharTick
open Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOF4.L
local instance : Who := Who.main

/-- `LibIOPlainF4.putchar_env_full` with the counter: `putchar`'s environment step draws no
internal answer. -/
theorem putchar_env_tick5 (m : Module) (e : EnvFrame) (dc : Decl) (x : BitVec 32) (o : Orc) (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .putchar e dc : M (List Val)).run o s = .ret [] (.ok [.int 32 (.val x)], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .putchar e dc s.acts m = none) (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 [(Char.ofNat (x.toNat % 256)).toNat.toUInt8]]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 (x.toNat % 256))))))), s') ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hos1 : (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)).os.started = false := hos
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, putchar_run _ _ _ _ _ _ h0 hos1, builtinResult, hnr,
    exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl

/-- **`putchar` keeps the internal counter**: the post-state of `LibIOPlainF4.putchar_call`'s run
has the counter of its pre-state. -/
theorem putchar_call_tick5 (m : Module) (d : DeclId) (dc : Decl) (x : BitVec 32) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (r : Ret)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hrep : m.replaces? .putchar = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hos : s.os.started = false)
    (hs : (Module.call {} m ⟨.decl d, [.int 32 (.val x)], tys, site⟩ : M Ret).run o s =
      .ret es (.ok r, s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  let e : EnvFrame := { decl := d, args := [.int 32 (.val x)], argTys := tys, attrs := dc.attrs.meet site }
  obtain ⟨s'', hs'', hr⟩ := putchar_env_tick5 m e dc x o s h0 hd hb hrep rfl rfl
    (putchar_prelude _ dc x o s hat rfl hpa hK) hat.noreturn hpa (pending_none .putchar _ dc m s.acts hat hK ht) hos
  have := (call_env_ret m d dc _ tys site o s s'' _ _ hd hs'').symm.trans hs
  injection this with _ h2
  injection h2 with _ h3
  rw [← h3]; exact hr

end PutcharTick

section PutsTick
open Equiv.Whole.LibIOPlainF4 Equiv.Whole.LibIOPutsPlainF4 Equiv.Whole.LibIOF4.L LLVM2Lean.IR.Own
local instance : Who := Who.main

/-- `LibIOPutsPlainF4.puts_env_full` with the counter: `puts`'s environment step draws no
internal answer. -/
theorem puts_env_tick6 (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (bs : List UInt8) (o : Orc)
    (s : St)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hnr : e.attrs.noreturn = false) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hpend : Libc.pending .puts e dc s.acts m = none)
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)))
    (hos : s.os.started = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [Event.out 1 (bs ++ [10])]
        (.ok (.inr (.inl (.ret (.int 32 (.val (BitVec.ofNat 32 1)))))), s') ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size, puts_run {} e dc p bs o _ _ h0 hc hos,
    builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa, hpend]
  rfl

/-- **`puts` keeps the internal counter**: the post-state of `LibIOPutsPlainF4.puts_call`'s run
has the counter of its pre-state. -/
theorem puts_call_tick6 (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (bs : List UInt8) (es : List Event) (r : Ret)
    (h0 : ∀ n, o.env n = 0) (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.readCStr (.val q) none = .ok bs) (hpass : s.accessFree = true)
    (hos : s.os.started = false)
    (hs : (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret es (.ok r, s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  have hpass' : (pushEnv e s).accessFree = true :=
    Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem hat.mem hpass
  obtain ⟨s'', hs'', hr'⟩ := puts_env_tick6 m e dc (.val q) bs o s h0 hd hb hrep rfl rfl
    (puts_prelude _ dc q a o s hat rfl hpa hK hp) hat.noreturn hpa
    (pending_none _ _ dc m _ hat hK ht) (Equiv.Whole.LibIOF4.Puts.run_cStr_free hr hpass') hos
  have := (call_env_ret m d dc _ tys site o s s'' _ _ hd hs'').symm.trans hs
  injection this with _ h2
  injection h2 with _ h3
  rw [← h3]; exact hr'

end PutsTick

/-! ## Fragment and invariant facts at F6 -/

section Facts
open Equiv.Fragment Equiv.FragX
open Equiv.Corr (lower defNamesD declNamesD declOkD)

/-- `Rq6` at a `putchar` head: a call that is not `malloc` makes no request. -/
theorem rq6_putchar {x : VPos} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "putchar"))) args anns obs), md) :: rest') :
    Rq6 x = [] := by
  have hm : GlueF4.isMallocExp (.EXP_Ident (.ID_Global (nm "putchar")) : exp dtyp) = false := by
    decide +kernel
  have hh : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    split
    · rename_i h; simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := h
      simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      rw [hm]; rfl
    · rfl
  unfold Rq6; rw [hcode]
  cases id <;> simp [hh]

/-- `Rq6` at a `puts` head: a call that is not `malloc` makes no request. -/
theorem rq6_puts {x : VPos} {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "puts"))) args anns obs), md) :: rest') :
    Rq6 x = [] := by
  have hm : GlueF4.isMallocExp (.EXP_Ident (.ID_Global (nm "puts")) : exp dtyp) = false := by
    decide +kernel
  have hh : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    split
    · rename_i h; simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := h
      simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      rw [hm]; rfl
    · rfl
  unfold Rq6; rw [hcode]
  cases id <;> simp [hh]

/-- `Rq` at a `putchar` head, for any `F6.RqStd Rq`: `rq6_putchar` through `hRqN` (the head is not
`malloc`). -/
theorem rq_putchar {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) {x : VPos}
    {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "putchar"))) args anns obs), md) :: rest') :
    Rq x = [] := by
  have hm : GlueF4.isMallocExp (.EXP_Ident (.ID_Global (nm "putchar")) : exp dtyp) = false := by
    decide +kernel
  have hh : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    split
    · rename_i h; simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := h
      simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      rw [hm]; rfl
    · rfl
  rw [hRqN x hh]; exact rq6_putchar hcode

/-- `Rq` at a `puts` head, for any `F6.RqStd Rq`: `rq6_puts` through `hRqN`. -/
theorem rq_puts {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) {x : VPos}
    {id : instr_id} {dt : dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {rest' : code dtyp}
    (hcode : x.top.code =
      ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (nm "puts"))) args anns obs), md) :: rest') :
    Rq x = [] := by
  have hm : GlueF4.isMallocExp (.EXP_Ident (.ID_Global (nm "puts")) : exp dtyp) = false := by
    decide +kernel
  have hh : GlueF4.headMalloc x = none := by
    unfold GlueF4.headMalloc; rw [hcode]
    split
    · rename_i h; simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, h⟩, -⟩, -⟩ := h
      simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, -⟩ := h
      rw [hm]; rfl
    · rfl
  rw [hRqN x hh]; exact rq6_puts hcode

/-- The lowered declarations of an `InF6` program are `declOkD` (`InF5Facts.declOkD_of_inF5D` from
`InF6`). -/
theorem declOkD_of_inF6 {p : Prog} (hp : InF6 p) : ∀ d ∈ (lower p).m_declarations, declOkD d = true := by
  intro dcl hdm
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [Equiv.Corr.LowerF4.lower_decls', List.mem_map] at hdm
  obtain ⟨d, hd', rfl⟩ := hdm
  have := htle _ (Equiv.Corr.LowerF4.mem_decls hd')
  exact Equiv.Corr.LowerF4.decl_ok4 _ p _ (Equiv.Corr.Lower.groups_inert p) (Equiv.Corr.LowerF4.groups_noNofree p) d
    (by simpa [tleX, tleOk] using this)

/-- **The attributes of a declaration of an `InF6` program are empty**: no parameter attribute
and no return attribute, from `declOkD_of_inF6` and `DeclRel` (shared by
`putchar`/`puts` below and `ArgvStrChainPinDeclTie.declCallHead`). -/
theorem declAttrs_of_inF6 {p : Prog} (hp : InF6 p) {vd : declaration dtyp}
    {dc : LLVM2Lean.IR.Decl} (hvdm : vd ∈ (lower p).m_declarations)
    (hrel : Equiv.Corr.DeclRel vd dc) : (∀ a ∈ dc.paramAttrs, a = {}) ∧ dc.retAttrs = {} := by
  have hdok := declOkD_of_inF6 hp vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, hpa1⟩, hpa2⟩, -⟩, -⟩, -⟩ := hdok
  have hlsE : vd.dc_param_attrs.2.all List.isEmpty = true := by
    rw [List.all_eq_true] at hpa2 ⊢
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hrel.2.2.1.2.1
    have hr := hrel.2.2.1.1 i _ (List.getElem?_eq_getElem hit)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [Equiv.Sim.CallF4.pattr_immarg_nil hr (hpa2 _ hl)]; rfl
  refine ⟨?_, ?_⟩
  · have := hrel.2.2.1.all_empty hlsE
    simpa [List.all_eq_true] using this
  · have h := hrel.2.1
    rw [List.isEmpty_iff.1 hpa1] at h
    exact h.nil_eq

/-- No name of an `InF6` program is both declared and defined (`fxfr?`'s `names.Nodup`). -/
theorem decl_not_def6 {p : Prog} (hp : InF6 p) {f : function_id} (hf : f ∈ declNamesD (lower p))
    (hdef : f ∈ defNamesD (lower p)) : False := by
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hn := h.1.1.1.2
  rw [Equiv.Corr.Lower.defNamesD_lower] at hdef
  rw [Equiv.Corr.LowerF4.declNamesD_lower] at hf
  have h1 := (List.nodup_append.1 hn).1
  exact (List.nodup_append.1 h1).2.2 _ hdef _ hf rfl

end Facts

/-- `RelF4.mayRunThreads_F4` at F6 (`InF5Facts.heapEnv_of_corr5`'s third conjunct). -/
theorem mayRunThreads_F6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    m.mayRunThreads = false := by
  unfold LLVM2Lean.IR.Module.mayRunThreads
  rw [hC.target]
  have h1 : (LLVM2Lean.IR.Target.x86 == .nvptx) = false := by decide
  rw [h1, Bool.false_or, List.any_eq_false]
  intro dc hm
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  have hk : Equiv.Sim.HeapEnvF4.keptName vd.dc_name = true := (List.mem_filter.1 hvd).2
  have hq : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hok : Equiv.Corr.declOkD vd = true := declOkD_of_inF6 hp vd hq
  have hl : (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [hr.1] at hk hl
  obtain ⟨f, hf⟩ := Equiv.Sim.HeapEnvF4.keptLib_pinned hl hk
  have hh := hr.2.2.2.2.2.2
  simp only [Equiv.Corr.heapDeclOk, hf, decide_eq_true_eq] at hh
  have hname : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
    unfold LLVM2Lean.IR.Decl.builtin? at hh
    exact (Option.filter_eq_some_iff.1 hh).1
  have hpt : LLVM2Lean.IR.Libc.Fn.ofName? "pthread_create" = none := by decide +kernel
  have hne : (dc.name == "pthread_create") = false := by
    cases h : (dc.name == "pthread_create")
    · rfl
    · rw [beq_iff_eq] at h; rw [h, hpt] at hname; cases hname
  have hef : dc.isEnvFrame = false := by simp [LLVM2Lean.IR.Decl.isEnvFrame, hh]
  rw [hne, hef]; decide

/-- **An F6 module makes no system call** (`Module.noOsCalls`): the F6 form of
`RelF4.noOsCalls_of_setting`, through `WalkOkF6.noOsCalls_of_corrWith` and the builtin declarations of
an `InF6` program (`declsBuiltin_of_corr5`). Every call then keeps the OS state (`Module.call_keepsOs`). -/
theorem noOsCalls_F6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) : m.noOsCalls = true :=
  Equiv.Whole.WalkOkF6.noOsCalls_of_corrWith hC
    (Equiv.Corr.declsBuiltin_of_corr5 ⟨ws, hC⟩ (List.all_eq_true.2 (declOkD_of_inF6 hp)))

/-- A function of an `InF6` program has no `byval` parameter (its parameter attributes are empty,
`FactsF6.hA_of_inF6`). -/
theorem hcb_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} {w : FnWit} {d : VDef} {fn : Func}
    (hp : Equiv.Fragment.InF6 p) (hR : Equiv.Corr.FuncRel m w d fn)
    (hdm : d ∈ (Equiv.Corr.lower p).m_definitions) : fn.paramAttrs.all (·.byval.isNone) = true := by
  have h := Equiv.Corr.FuncRel.paramAttrs_empty hR (Equiv.Corr.FactsF6.hA_of_inF6 hp d hdm).2.1
  rw [List.all_eq_true] at h ⊢
  intro a ha
  have := h a ha
  simp only [decide_eq_true_eq] at this
  subst this; rfl

/-- The relation of a single call argument. -/
theorem argsRel_single {m : Module} {sc : Equiv.Corr.Scope} {cps : List LLVM2Lean.IR.ParamAttrs}
    {p0 : (dtyp × exp dtyp) × List param_attr} {a0 : LLVM2Lean.IR.Arg}
    (h : Equiv.Corr.ArgsRel m sc cps [p0] [a0]) :
    TyRel p0.1.1 a0.ty ∧ Equiv.Corr.OpdRel m sc p0.1.1 p0.1.2 a0.val := by
  cases h with
  | cons _ _ ht ho _ => exact ⟨ht, ho⟩

/-- **A non-pointer F5 argument** (`CallF5.arg_sim5`'s local and constant cases): no
`LocalsLive4`, `GlobalOpd` or `NotArgv` is needed off `ptr`. -/
theorem arg_sim6 [Who] {o : Orc} {μ : Equiv.Bridge.MemMap} {m : Module} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {gl : List global_id} {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg}
    (hE : EnvRel μ.ι sc Γ l ρ) (hty : TyRel dt a.ty) (hO : Equiv.Corr.OpdRel m sc dt e a.val)
    (hF : Equiv.Corr.tatomD5 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hc : Opd.check m Γ a.val a.ty = .ok ()) (hp : dt ≠ .DTYPE_Base .DTYPE_Pointer) :
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w := by
  obtain ⟨aty, av, aat⟩ := a
  simp only at hty hO hc ⊢
  have hF' := hF
  simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hF'
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, h1, h2, h3⟩ := Equiv.Sim.Instr.opd_sim (H := LLVM2Lean.IR.Mem) hE (.loc hx)
      (by simp [Equiv.Corr.atomD]) hty hc
    obtain ⟨dv', w', t', hl, hρ, -⟩ := hE.2.2 lvl x hx
    have hw : w' = w := Equiv.Sim.CallF4.evalsTo_inj (o := o) (s := s)
      (EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)) (EvalsTo.of_pure h2)
    subst hw
    have hlk : Maps.lookup x l = some dv := by
      simpa [atomVal] using h1
    refine ⟨dv, w', ?_, EvalsTo.of_pure h2, h3,
      Equiv.Sim.CallF3.plainVS_of_checkAttrs w' (Equiv.Sim.CallF5.checkAttrs_empty_tyD5 h3 hF'.1 hp "")⟩
    simp [atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hlk]
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hpo
    rcases hpo with (hpd | hloc) | ⟨hpf, -⟩
    · exfalso; apply hp; revert hpd; unfold Equiv.Corr.ptrD; split <;> simp_all
    · exfalso; cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
    · obtain ⟨dv, w, h1, he, h3⟩ := Equiv.Sim.OpdF5.const_sim5 (H := LLVM2Lean.IR.Mem)
        (ι := μ.ι) (l := l) (genv := genv) hK hF'.2 hF'.1 hpf
      exact ⟨dv, w, h1, EvalsTo.of_pure (by simpa [Opd.eval] using he), h3,
        Equiv.Sim.CallF3.plainVS_of_checkAttrs w (Equiv.Sim.CallF5.checkAttrs_empty_tyD5 h3 hF'.1 hp "")⟩

/-- **`LiveF6` after a library call that returns a pointer-free value** (`RelF4.liveF4_resume` at
the same map and memory, F6's stack disjunct). -/
theorem liveF6_resume_same {μ : Equiv.Bridge.MemMap} {ex : Option local_id} {x x2 : VPos} {ρ : Env}
    {mem : Mem} {v : dvalue} {wr : Val} {wild : Bool}
    (hold : LiveF6 μ ex x ρ mem wild)
    (hlocs : ∀ i u, Maps.lookup i (locals x2.st) = some u →
      Maps.lookup i (locals x.st) = some u ∨ u = v)
    (hvp : Equiv.Whole.RelF3.dvPtrs v = []) (hva : Equiv.Whole.RelF3.dvAids v = [])
    (hw : Equiv.Whole.RelF3.valNoprov wr = false) (hlog : x2.log = x.log)
    (hvm : Equiv.Whole.F6.vmem x2.st.1 = Equiv.Whole.F6.vmem x.st.1) :
    LiveF6 μ ex x2 (ρ.push wr) mem wild := by
  obtain ⟨⟨h0, h4, h1, hLM⟩, hSL, hHL, hAO, hPG, hAI, hMP⟩ := hold
  refine ⟨⟨fun i u hu q hq => ?_, ?_, fun i u hu aid ha => ?_, ?_⟩, ?_, ?_, ?_, hPG, ?_,
    MemPtrsF6Defs.MemPtrsLive6.congr hvm hlog hMP⟩
  · rcases hlocs i u hu with h | rfl
    · exact h0 i u h q hq
    · rw [hvp] at hq; cases hq
  · cases wild
    · intro w' hw'
      rcases Array.mem_push.1 (Array.mem_toList_iff.1 hw') with h | rfl
      · exact h4 w' (Array.mem_toList_iff.2 h)
      · exact hw
    · trivial
  · rcases hlocs i u hu with h | rfl
    · rcases h1 i u h aid ha with hG | hH | ⟨le, b, k, hle, hr⟩
      · exact .inl hG
      · refine .inr (.inl ?_)
        obtain ⟨b, r, k, fam, h1, h2, h3, h4, h5⟩ := hH
        exact ⟨b, r, k, fam, h1, h2, h3, h4, by rw [hlog]; exact h5⟩
      · exact .inr (.inr ⟨le, b, k, by rw [hlog]; exact hle, hr⟩)
    · rw [hva] at ha; cases ha
  · intro aid le hle; rw [hlog] at hle; exact hLM aid le hle
  · intro aid b base k h1 h2 h3; rw [hlog]; exact hSL aid b base k h1 h2 h3
  · intro aid b base k fam h1 h2 h3; rw [hlog]; exact hHL aid b base k fam h1 h2 h3
  · intro i u hu hex aid ha hG
    rcases hlocs i u hu with h | rfl
    · exact hAO i u h hex aid ha hG
    · rw [hva] at ha; cases ha
  · obtain ⟨a1, a2, a3⟩ := hAI
    exact ⟨a1, by rw [hlog]; exact a2, by rw [hlog]; exact a3⟩


/-- `RelF4.envRel_add_notin` at `wild`: writing a local outside
the scope keeps `EnvRel6 wild`; at `true` the pairing clause reads no level naming it. -/
theorem envRel6_add_notin {wild : Bool} {ι : Equiv.Bridge.PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {x : local_id} (v : dvalue)
    (h : Equiv.Whole.WildPairsF6.EnvRel6 wild ι sc Γ l ρ) (hx : x ∉ sc.filterMap id) :
    Equiv.Whole.WildPairsF6.EnvRel6 wild ι sc Γ (Maps.add x v l) ρ := by
  cases wild
  · exact Equiv.Whole.RelF4.envRel_add_notin v h hx
  · refine ⟨Equiv.Whole.RelF4.envRel_add_notin v h.1 hx, fun lvl y dv w hsc hl hρ => ?_⟩
    have hxy : x ≠ y := by
      rintro rfl; exact hx (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hsc, rfl⟩)
    rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy] at hl
    exact h.2 lvl y dv w hsc hl hρ

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`putchar(x)`, F6** (`WalkCallF5.call_step5_putchar` at F6): `CallStepF6.CallPutchar6` from
`CorrWith` and `InF6`. -/
theorem callPutchar6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop} :
    CallPutchar6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hRx hM id dt args anns obs md rest' hcode hf
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hUO, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := hcb_of_inF6 hp hR hdm
  have hRq6 : Rq x = [] := rq_putchar hRqN hcode
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "putchar"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inr (.inr (.inl hx))
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `putchar`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "putchar" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
      have hdef : Equiv.FragX.nm "putchar" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      exact decl_not_def6 hp hf hdef
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "putchar") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "putchar" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .putchar := by rw [hname]; rfl
  have hbi : dc.builtin? = some .putchar := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.putchar.ty := hrel.ty_eq hpin
  have hdok := declOkD_of_inF6 hp vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  obtain ⟨hpaE, hraE⟩ := declAttrs_of_inF6 hp hvdm hrel
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hFa := hparts.argsOk
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hpo : ∀ pr ∈ args, Equiv.Corr.opdPtrOkD pr.1 = true := by
    intro pr hpr
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pr, hpr, rfl⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `i32` argument
  have hpars : c.args.map (·.ty) = [.int 32] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .int 32 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  -- the argument (`arg_sim6`: a non-pointer F5 atom, no `LocalsLive4` needed)
  rw [ha0] at hARm
  obtain ⟨hT0', hO0⟩ := argsRel_single hARm
  have hF0 : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) p0.1 = true := by
    have h := List.all_eq_true.1 hFa p0 (List.mem_singleton_self _)
    simp only [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨dv0, w0, hv0, hev0, hV0, hpl0⟩ := arg_sim6 (o := o) (genv := globals st) hE.toEnvRel hT0' hO0 hF0
    (hpo p0 (List.mem_singleton_self _)) (hc a0 (by rw [ha0]; exact List.mem_singleton_self _))
    (fun h => by rw [h, ha0t] at hT0'; cases hT0')
  have hT0 := hT0'
  rw [ha0t] at hT0
  have hvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
      some [dv0] := by simp [hv0]
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ pr ∈ [a0].zip [w0],
      (pr.1.val.eval ρ : M Val).run o s = .ret [] (.ok pr.2, s) ∧ LibCallL4.PlainVAt o s pr.2 := by
    intro pr hpr
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hpr
    subst hpr
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb, htfe ht⟩) rfl hev
  -- Vellvm: `putchar`'s library entry, bound at `fv`
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar"),
      Vellvm.Semantics.Libraries.putchar_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions (Equiv.Corr.lower p).m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "putchar")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `putchar`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "putchar") = none := by
    decide +kernel
  -- the argument is an `i32` or `poison` (`i32_inv`; an integer of another width, `putchar_body`'s
  -- `isFalse` UB branch, is excluded by `TyRel`)
  rcases i32_inv hT0 hV0 with ⟨x32, rfl, rfl⟩ | ⟨rfl, rfl⟩
  rotate_left
  · -- putchar-poison: UB on both sides inside the call (`GlueF4.CallUb4`, StepF4's alternative 8):
    -- Vellvm's `putchar_body` raises UB at a non-integer (`putchar_poison_ub`, a `CallUbSpec`, reached
    -- under `CallUbLaw`), LLVM2Lean's `Libc.prelude` at a poison argument (`L.putchar_call_poison`)
    have hdvsP : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
        some [DVALUE_Base DVALUE_Poison] := hvs
    refine .inr (.inr (.inr ⟨string% "putc got non-i32 argument " ++ show_dvalue (DVALUE_Base DVALUE_Poison),
      "poison argument to a library function", s, ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsP hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact putchar_poison_ub F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) st)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, Equiv.Whole.LibIOF4.L.putchar_call_poison m dI dc _ {} o s hdI hbi hpaE]
      rfl
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    Equiv.Whole.LibIOPlainF4.putchar_call m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK ((mayRunThreads_F6 hC hp)) hos
  -- Vellvm: the call instruction up to its call event, `putchar`'s output, and the call's write
  have hdvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
      some [DVALUE_Base (DVALUE_I 32 x32)] := hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)])) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 st
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    putchar_call_tick5 m dI dc (Bridge.Int.toBV 32 x32) ([a0].map (·.ty)) {} o s s' _ _ h0 hdI hbi
      (replaces_putchar m) hplain.meet_empty hpaE hK ((mayRunThreads_F6 hC hp)) hos hs'
  -- F5's run machine: the `putchar` call as one `LibCallStep.io` at a library head
  have hstep : VStep6 (Equiv.Corr.lower p) F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hLH : GlueF4.LibHeadOK (Equiv.Corr.lower p) x := GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_putchar hf)
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))] (Equiv.Sim.Call.callPost id dt anns md) _
      [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)] hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inr rfl), hLH⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "putchar") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact putchar_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) x32 xst)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.F6.oracleFrom6_step hTr hstep
    rw [hRq6] at h1
    rw [htick]; simpa using h1
  refine .inr (.inl ⟨dt, anns_cconv anns, fv,
    [(p0.1.1, DVALUE_Base (DVALUE_I 32 x32))], kV, st, st,
    Vellvm.Semantics.Libraries.putchar_denotation,
    [Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 32 x32)], v8, dI, dc,
    [Val.int 32 (.val (Bridge.Int.toBV 32 x32))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256))), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inr rfl, hdI, .inr hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · rw [hs', Equiv.Whole.LibIOF4.V.putchar_bytes]; rfl
  · exact .step hstep (.refl _)
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "putchar") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩,
      Equiv.Whole.F6Mutations.Reach6.steps hRx (.step hstep (.refl _))⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    -- the call keeps the OS state: the module makes no system call (`WalkOkF6.noOsCalls_of_corrWith`, C2)
    have hos' : s'.os.started = false :=
      Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_F6 hC hp) _) hs' hos
    refine ⟨lb, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩],
      ρ.push (.int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))), s',
      ⟨b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "putchar"))) [p0] anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, hos'⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := Equiv.Whole.WildPairsF6.EnvRel6.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 ((Bridge.Int.toBV 32 x32).toNat % 256)))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel6_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF6_resume_same (v := v8) hInv.1 ?_ rfl rfl rfl rfl (by rw [hpst]; cases id <;> rfl)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm']; exact hInv.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨⟨hac' ▸ hActs.1.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.1.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
          hActs.2.of_acts_eq hac'⟩,
        ?_, by rw [hm']; exact hCG,
        fun x2 hx2 => by
          cases hx2
          rw [hm']
          exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv (hUO x rfl) (by rw [hpst]; cases id <;> rfl),
        htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- putchar-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, ite_true, v8]
          · simp only [h, ite_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- putchar-loglocals: `LocalsInLogG`/`MemInLogG` after `putchar` (the new local is an
        -- `i8`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

/-- The head instruction is a direct call of `@puts` (`callPuts6_rq`'s `hBB`). -/
def PutsHead (i : Equiv.Whole.RunHypF3.VInstrT) : Prop :=
  ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
    i = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md)

/-- A `@puts` head is not an intrinsic call (`puts` is not one of Vellvm's intrinsics), so it is not a
`malloc` head. -/
theorem libIntr_putsHead {i : Equiv.Whole.RunHypF3.VInstrT} (h : PutsHead i) : GlueF4.libIntr? i = none := by
  obtain ⟨id, dt, args, anns, obs, md, rfl⟩ := h
  simp only [GlueF4.libIntr?]; decide +kernel

/-- **`puts(@g)`, F6** (`WalkCallF5.call_step5_puts` at F6): `CallStepF6.CallPuts6` from `CorrWith`
and `InF6`, under the `argv` premise of `PutsStrF6` (`NullBlk` and no mapped label block are
`MemF6.glue`, `GlueInvF6`; `hglue : PutsGlue6 p F` is `PutsStrF6.putsGlue6`):

| premise | statement | discharged by |
|---------|-----------|---------------|
| `hargv` | `PutsStrF6.PutsArgv6 p F`: a global's bytes hold no `argv` pointer | |
| | | `ArgvSealedF6.argvSealed_reach6`, conjuncts 2 and 3; it takes |
| | | `hc : CorrWith ws (lower p) m`, `hp : InF6 p`, `hS0 : EntrySealedP p` and |
| | | `hW : NoWildAccess p` (clause 3 makes `@g`'s owner aid non-`ArgvHolder`, |
| | | clause 2 each `mbAids` entry, and `ArgvAid → ArgvHolder` by `.inl`) |

The string is read per byte (`PutsStrF6.puts_string_cases6`): an agreeing string is `LibStep6`
(`PutsStrF6.puts_agree6`), a non-`i8` byte is `ExcusedV6` (`GlueF4.BadPutsByte`), a fragment of an
`unnamed_addr` pointer is `ExcusedV6` (`F6.BadUnnamedPuts`), and
a string with no zero in its object is `CallUb4`. `GlueF6Step.UnnamedOk6` at `x` is `MidBlockF6`'s
own conjunct. -/
theorem callPuts6_scan {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] {E₀ E₁ : N → Prop}
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E₀ p F)
    (hscan : Equiv.Whole.PutsStrF6.PutsScanOk E₁ p F) (hEs : ∀ a, E a → E₀ a ∨ E₁ a)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) {Bx : VPos → Prop}
    (hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → PutsHead i → ¬ Bx x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x) :
    CallPuts6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hRx hM id dt args anns obs md rest' hcode hf
  have hBx : Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x → Bx x := fun hb =>
    Classical.byContradiction fun hn => hBB x _ rest' hRx hcode ⟨id, dt, args, anns, obs, md, rfl⟩ hn hb
  open Equiv.Whole.RelF4 Equiv.Sim.Instr in
  letI : Who := Who.main
  have hH' := hH
  obtain ⟨hfn, hd, hwf, hR, hbm, hty, hT⟩ := hH'
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcode0, hins, hCR, hE, hV,
    hFV, hFL, hMF, hGL, hAd, hPd, hInv, hrun, hfuel, hpos, hRoots, hActs, hLGx, hCG, hUO, hTr⟩, hos⟩ := hM
  obtain ⟨hpc, hpcode, hpt, hpst⟩ := hpos x rfl
  have hrest : rest = ((id, .INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) :: rest' :=
    hpcode.symm.trans hcode
  subst hrest
  have hW : Func.wf m cl.fn = .ok () := by
    obtain ⟨d', w', hd', hw', -, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hfn
    exact hW
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hw0 := hfacts.insts
  have hCR0 := hCR
  cases hCR0 with
  | @cons _ _ _ _ _ ic isr2 hI _ hCR2 =>
  rw [hins] at hw0
  obtain ⟨-, hw1⟩ := Equiv.Sim.CodeCall.wfList_append hw0
  obtain ⟨hwc, -⟩ := wfList_cons hw1
  have hI0 := hI
  cases hI0 with
  | @call _ _ _ _ _ _ _ c hCRel =>
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hcb : cl.fn.paramAttrs.all (·.byval.isNone) = true := hcb_of_inF6 hp hR hdm
  have hRq6 : Rq x = [] := rq_puts hRqN hcode
  have hci : ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (Equiv.FragX.nm "puts"))) args anns obs), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  obtain ⟨sN, hfe, hcno, hcal, hcty, hAR, hobs, hcc, hccs, hfaR, hrs, hmdv, hmd, htail⟩ := hCRel
  injection hfe with hfe; injection hfe with hfe; injection hfe with hfe
  subst hobs
  by_cases hx : GlueF4.ExcusedL4 o cl
  · exact .inr (.inr (.inl hx))
  have h0 : ∀ n, o.env n = 0 := by
    intro n; exact Classical.byContradiction fun hn => hx (.inr ⟨n, hn⟩)
  -- the callee is the declaration `puts`
  obtain ⟨dI, dc, hcE, hdI, hdn⟩ : ∃ dI dc, c.callee = .external dI ∧ m.decls[dI]? = some dc ∧
      string.ofString dc.name = string.ofString "puts" := by
    clear hAR hrs hcty hcno
    generalize c.callee = ce at hcal ⊢
    cases hcal with
    | @defined g fn hg hnm =>
      exfalso
      obtain ⟨dfg, -, -, -, -, -, hdgm, hnmg, -⟩ :=
        Equiv.Whole.CallGlue.callee_defn hC hT hg (Equiv.Corr.FactsF6.hA_of_inF6 hp)
      have hdef : Equiv.FragX.nm "puts" ∈ Equiv.Corr.defNamesD (Equiv.Corr.lower p) :=
        List.mem_map.2 ⟨dfg, hdgm, by rw [hnmg, hnm, ← hfe]; rfl⟩
      exact decl_not_def6 hp hf hdef
    | external hd hn => exact ⟨_, _, rfl, hd, hn.trans hfe.symm⟩
    | intrinsic hi =>
      exfalso
      have h0 : Equiv.Corr.memIntr? (string.ofString "puts") = none := by decide +kernel
      rw [← hfe, h0] at hi; cases hi
  -- the declaration's facts
  have hname : dc.name = "puts" := Equiv.Corr.ofString_inj hdn
  obtain ⟨vd, hvd, hrel⟩ := hC.decl_at hdI
  have hvdm : vd ∈ (Equiv.Corr.lower p).m_declarations := (List.mem_filter.1 hvd).1
  have hpin : Equiv.Corr.pinnedFn? dc.name = some .puts := by rw [hname]; rfl
  have hbi : dc.builtin? = some .puts := hrel.builtin hpin
  have hdty : dc.ty = LLVM2Lean.IR.Libc.Fn.puts.ty := hrel.ty_eq hpin
  have hdok := declOkD_of_inF6 hp vd hvdm
  simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hdok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hinert⟩, -⟩, -⟩ := hdok
  have hplain := LibIOPlainF4.declRel_plain hrel hinert
  obtain ⟨hpaE, hraE⟩ := declAttrs_of_inF6 hp hvdm hrel
  -- the call's facts (as `CallF4.call_sim4`)
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hwc
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hlibA := hparts.libArgs
  have hFa := hparts.argsOk
  have hann := hparts.annsOk
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hann
  have hnmD : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e) = false := by
    intro y hy
    have h := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hmem
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h2 := h.1.2 _ hci
    cases hh : args.any (fun ((_, e), _) => Equiv.Corr.mentionsD y e)
    · rfl
    · exact absurd (by simp only [Equiv.Corr.instrMentionsD]; rw [Bool.or_eq_true]; exact .inr hh) h2
  have hARm := argsRel_mask hnmD hAR
  have hpa0 : args.all (fun pr => pr.2.isEmpty) = true := by
    refine Equiv.Sim.CallF4.args_immarg_nil hAR ?_
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hpo : ∀ pr ∈ args, Equiv.Corr.opdPtrOkD pr.1 = true := by
    intro pr hpr
    have h := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hp hdm
    simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at h
    have h2 := (h vb hmem).1.2 _ hci
    simp only [Equiv.Corr.instrOpdsD, List.mem_map] at h2
    exact h2 _ ⟨pr, hpr, rfl⟩
  have hc : ∀ a ∈ c.args, Opd.check m _ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨hpa, hat, hlen⟩ := Equiv.Sim.Call.ArgsRel.attrs hAR hpa0
  have hra0 : ann_ret_attributes anns = [] := Equiv.Sim.Call.ann_ret_attributes_tail anns hann'
  have hfa : ann_fun_attributes anns = [] := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ Equiv.Sim.Call.tailTr_ne_musttail anns hann'
  have hfty : dc.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcE, hdI, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  have hva : c.fty.varargs = false := by rw [← hfty, hdty]; rfl
  have hcty' := hcty
  unfold Equiv.Corr.CallTyRel at hcty'
  rw [hva] at hcty'
  simp only [Bool.false_eq_true, ↓reduceIte] at hcty'
  obtain ⟨htyr, hpar⟩ := hcty'
  -- the single `ptr` argument (`args_sim6`, as `CallDefF6.callDef6`)
  have hgo : ∀ pa ∈ args, Equiv.Sim.InstrF4Mem.GlobalOpd m pa.1.2 := by
    intro pa hpa
    have h := List.all_eq_true.1 hFa pa hpa
    obtain ⟨⟨t0, e0⟩, at0⟩ := pa
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    have h := h.1.2
    cases e0 with
    | EXP_Ident i =>
      cases i with
      | ID_Global g =>
        exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using h)
      | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
    | _ => intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
  have hFt : args.all (fun pr => Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) pr.1 &&
      Equiv.Corr.opdPtrOkD pr.1) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro pr hpr'
    have := hFa pr hpr'
    simp only [Bool.and_eq_true] at this ⊢
    exact ⟨this.1, hpo pr hpr'⟩
  have hpars : c.args.map (·.ty) = [.ptr 0] := by rw [← hpar, ← hfty, hdty]; rfl
  obtain ⟨a0, ha0, ha0t⟩ : ∃ a0, c.args = [a0] ∧ a0.ty = .ptr 0 := by
    cases hca : c.args with
    | nil => rw [hca] at hpars; cases hpars
    | cons a0 t =>
      rw [hca] at hpars
      cases t with
      | nil => exact ⟨a0, rfl, by simpa using hpars⟩
      | cons _ _ => simp at hpars
  have hal : args.length = 1 := by rw [← hlen, ha0]; rfl
  obtain ⟨p0, rfl⟩ : ∃ p0, args = [p0] := by
    match args, hal with
    | [p0], _ => exact ⟨p0, rfl⟩
  -- `puts`' operand is `@g` (`libArgsOkD`), so `args_sim6L` reads no `NoNoprov ρ` (none at `wild`)
  have hlibA' : Equiv.Corr.libArgsOkD (Equiv.Corr.declNamesD (Equiv.Corr.lower p))
      (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (Equiv.FragX.nm "puts") [p0.1.2] = true := by
    simpa using hlibA
  obtain ⟨g, hge, hgn⟩ := puts_arg_global hf hlibA'
  obtain ⟨dvs, vsL, hvs, hl1, hl2, hpA⟩ :=
    Equiv.Sim.CallF6.args_sim6L (o := o) hE.toEnvRel
      (Equiv.Sim.CallF6.BlocksMapped.of_memRel hMF.inv.rel) hGL hMF.inv.wf.nonnull hARm hFt hgo
      (fun pr hpr y hy => by
        rw [List.mem_singleton] at hpr; subst hpr; rw [hge] at hy; cases hy) hc
  obtain ⟨dv0, rfl⟩ : ∃ dv0, dvs = [dv0] := by
    match dvs, hl1 with
    | [dv0], _ => exact ⟨dv0, rfl⟩
  obtain ⟨w0, rfl⟩ : ∃ w0, vsL = [w0] := by
    rw [ha0] at hl2
    match vsL, hl2 with
    | [w0], _ => exact ⟨w0, rfl⟩
  obtain ⟨hev0, hT0, hV0, hpl0, hO0, hat0, hsh0, hsrc0⟩ :=
    hpA 0 p0 a0 dv0 w0 rfl (by rw [ha0]; rfl) rfl rfl
  -- the argument is `@g`'s base pointer, its object's bytes covered `i8` reads (`puts_global_arg6`)
  obtain ⟨hFV0, hgst, hgs0⟩ := hFV
  have hat0g := hat0
  rw [hge] at hat0g hsrc0
  have hNA : Equiv.Whole.PutsStrF6.GlobBytesExcept6 E₀ st := by
    have := hargv x hRx; rwa [hpst] at this
  obtain ⟨addr, aid, bk, base, aa, kk, n, hdv0e, hw0e, hι, hn0, hvsz, hksz, hbyte, hvaB, haa, hkk, hhid,
      hkl, hpass⟩ :=
    Equiv.Whole.PutsStrF6.puts_global_arg6 (Equiv.Corr.FactsF6.globals_storeSize_pos_F6 p hp) hG hGLog
      hInv.2.2.1 hMF.inv hInv.2.2.2.2 hFL.2.2.2.2.2.1 hgst hNA hgn hat0g hsrc0
  have hck0 : s.mem.check (Equiv.Ops.blockPtr bk addr base) 1 1 .read = .ok kk := by
    have := (hbyte 0 hn0).2.2.2
    rwa [LLVM2Lean.IR.Ptr.add_zero] at this
  -- the F6 glue at `x`: the null block, no mapped label block; `UnnamedOk6` is `MidBlockF6`'s
  obtain ⟨hN, hlab⟩ := hMF.glue
  have hun := hUO x rfl
  -- (tail-hide): a `tail` call is only in a function without `alloca`
  have htfe : c.tail = .tail → LLVM2Lean.IR.TopFrameEmpty s.mem := by
    intro ht
    have hha : Equiv.Corr.hasAllocaD d = false := by
      rcases Equiv.Corr.tail_ok3 hann with h | ⟨_, h⟩ | h
      · rw [← htail, h] at ht; cases ht
      · exact h
      · rw [← htail, h] at ht; cases ht
    have hhl : Equiv.Corr.hasAllocaL cl.fn = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hblk⟩ := hR
      cases h : Equiv.Corr.hasAllocaL cl.fn
      · rfl
      · rw [Equiv.Corr.hasAllocaL_le hblk h] at hha; cases hha
    exact hFL.2.2.2.2.2.2 cl.fn hfn hhl
  obtain ⟨cE, cfty, cargs, cat, crat, ctk, cmd, ccc⟩ := c
  simp only at hcE hattrs hrattrs hmd hccs ha0 hfty hva hmt htfe
  subst hcE hattrs hrattrs hmd hccs ha0
  have hpaB : dc.paramAttrs.all (· == {}) = true := List.all_eq_true.2 fun a ha => by simp [hpaE a ha]
  have hev : ∀ pr ∈ [a0].zip [w0],
      (pr.1.val.eval ρ : M Val).run o s = .ret [] (.ok pr.2, s) ∧ LibCallL4.PlainVAt o s pr.2 := by
    intro pr hpr
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hpr
    subst hpr
    exact ⟨Equiv.Sim.CallF4.evalsTo_run hev0, hpl0⟩
  have hLc : ∀ X : CallTarget → M LLVM2Lean.IR.Ret, ∃ kL : LLVM2Lean.IR.Ret → St →
      FVM.T Event (Except Outcome ((Label × Env) ⊕ LLVM2Lean.IR.Ret) × St),
      (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ
        (fun v => instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push v) isr2)
        (.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩))).run o s =
        Equiv.Sim.Call.thenK ((Module.call {} m ⟨.decl dI, [w0],
          [a0].map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), LibCallL4.PlainVAt o s₂ w → (ctk = .tail → LLVM2Lean.IR.TopFrameEmpty s₂.mem) →
        kL (.ret w) s₂ = (blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term (ρ.push w) isr2)).run o s₂ := by
    intro X
    exact LibCallL4.blockStep_declCall_k hdI hfty hva hat hpaB hraE hplain.returnsTwice hmt
      (fun ht => ⟨hcb, htfe ht⟩) rfl hev
  -- Vellvm: `puts`'s library entry, bound at `fv`
  have hmemL : (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts"),
      Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions (Equiv.Corr.lower p).m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    refine List.any_eq_true.2 ⟨_, hf, ?_⟩
    simp only [decide_eq_true_eq]; rfl
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hfv : Maps.lookup (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "puts")) (globals st) = some fv := by
    show RM.find _ (globals st) = _
    rw [hgst]; exact hfvg
  -- LLVM2Lean: `puts`'s run
  -- every live action of `s` is kinds-free (`hK`): `ActsF4`'s `PlainActs`
  have hK : s.acts.all (·.kindsFree) = true := Equiv.Ops.HeapSite.hK_of_plain hActs.1.1
  have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "puts") = none := by
    decide +kernel
  subst hdv0e hw0e
  -- `puts_string_cases6`'s `hva` at `E`: the `E₀` half from the global's bytes (`hvaB`), the `E₁`
  -- half from the scan premise at `x` (`hscan`, the first pointer byte after a non-zero prefix)
  have hvaE : ∀ i < n, (∀ j < i, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
          st (DVALUE_Base (DVALUE_I 8 b)) st ∧
        Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false) →
      (∃ d, Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat i))
        st d st) →
      (∀ mb aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
        (Z.ofInt (addr.toInt + i)) = some (mb, aid') → aid'.isSome) →
      ∀ pp idx aid', read_byte_raw_mem (Memory_stack_memory (state_memory_stack st.1))
        (Z.ofInt (addr.toInt + i)) = some (BYTE_Pointer pp idx, aid') →
      ∀ k ∈ Equiv.Whole.GlueF4.mbAids (BYTE_Pointer pp idx), ¬ E k := by
    intro i hi hpre hk hown pp idx aid' hrd a ha hEa
    rcases hEs a hEa with h0 | h1
    · exact hvaB i hi _ _ hrd a ha h0
    · have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
          some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
        rw [hpst, hgst]; exact hat0
      have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
        Equiv.Whole.AALogClosed.logClosedAt_of_pair hcode
          (fun y hy => Equiv.Corr.instr_not_mentions_argv
            (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hmem hci) (hLGx x rfl)
      refine hscan x hRx hLC id dt _ p0.1.1 p0.1.2 p0.2 anns _ md rest' hcode fv
        (Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv)) hlk rfl (addr, some [aid])
        (fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0') i ?_ ?_ ?_ pp idx aid' ?_ a ha h1
      · intro j hjk; rw [hpst]; exact hpre j hjk
      · rw [hpst]; exact hk
      · rw [hpst]; exact hown
      · rw [hpst]; exact hrd
  -- the string, byte by byte (`PutsStrF6.puts_string_cases6`)
  rcases Equiv.Whole.PutsStrF6.puts_string_cases6 F μ st s.mem hMF.inv.rel
      (Equiv.Whole.RelF6.AdCarry.read hMF.addr) hN hlab addr aid bk
      base hι kk n hbyte hvaE with
    ⟨xs, hl, hnz, hLd, hP⟩ | ⟨k, hk, hj, dk, hdk, hbad⟩ |
      ⟨k, hk, hj, pp, idx, aid', c0, aidU, bU, baseU, hrb, hpoU, hιU, hunU⟩ | ⟨xs, hl, hnz, hLd, hP⟩
  rotate_left
  · -- (ii) a non-`i8` byte before any zero: `GlueF4.BadPutsByte` at `x` itself (D-0049)
    have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
        some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
      rw [hpst, hgst]; exact hat0
    refine .inl ⟨x, .refl x, hS, hBx (.inl (.inr (.inr (.inr (.inl ?_)))))⟩
    refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, dk,
      hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
      fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0', ?_, ?_, hbad⟩
    · intro j hjk; rw [hpst]; exact hj j hjk
    · rw [hpst]; exact hdk
  · -- (iii) a fragment of a pointer into an `unnamed` block before any zero: LLVM2Lean refuses its
    -- `i8` load, Vellvm prints it. `F6.BadUnnamedPuts` at `x` itself (`pg_uainit`, `pg_ua`,
    -- `pg_ua4`), the allocation an `UnnamedAid` by `UnnamedOk6` (`hun`)
    have hat0' : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some p0.1.1) p0.1.2 =
        some (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) := by
      rw [hpst, hgst]; exact hat0
    have hUA : Equiv.Whole.F6.UnnamedAid (Equiv.Corr.lower p) x.st aidU := hun aidU bU baseU hιU hunU
    refine .inl ⟨x, .refl x, hS, hBx (.inr (.inr (.inr (.inr (.inl (.inr (.inr ?_)))))))⟩
    refine ⟨id, dt, _, p0.1.1, p0.1.2, p0.2, anns, _, md, rest', fv, (addr, some [aid]), k, aid', pp,
      idx, c0, aidU, hcode, Equiv.Whole.PutsStrF4.evalTo_global (hpst ▸ hfv), hlk,
      fun r _ kk' => Equiv.Sim.OpdF5.VRun_atom5 r _ _ kk' _ _ hat0', ?_, ?_, hpoU, hUA⟩
    · intro j hjk; rw [hpst]; exact hj j hjk
    · rw [hpst]; exact hrb
  · -- (iv) no zero within `@g`'s object: UB on both sides inside the call (`GlueF4.CallUb4`). Vellvm:
    -- the `i8` load past the object (`Puts.puts_callUbSpec_past`); LLVM2Lean: `readCStr` past the
    -- block (`PutsUbF4L.puts_call_past`)
    have hdvsU : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
        some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
    obtain ⟨msg, hcus⟩ := Equiv.Whole.LibIOF4.Puts.puts_callUbSpec_past F fv hlk hT.1 dt p0.1.1
      (anns_cconv anns) μ s.mem st hMF.inv.rel addr aid bk base hι
      (xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y))
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact Equiv.Whole.LibIOF4.Puts.ne_zero_eq z (hnz z hz))
      hLd (by rw [List.length_map, hl]; exact hvsz)
    obtain ⟨msg', s', hL⟩ := Equiv.Whole.PutsUbF4L.puts_call_past m dI dc (Equiv.Ops.blockPtr bk addr base)
      xs ([a0].map (·.ty)) {} o s hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK aa haa hMF.inv.wf kk
      hkk hck0 hkl hnz (fun i hi => hP i (hl ▸ hi)) (by rw [hl]; exact hksz)
    refine .inr (.inr (.inr ⟨msg, msg', s', ?_, ?_⟩))
    · intro T O r hr _ _ hcu k
      refine (hV r hr k).trans ?_
      rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvsU hfv).trans ?_
      exact hcu _ _ st _ (by rw [hr]; exact hcus)
    · intro X
      obtain ⟨kL, hkL, -⟩ := hLc X
      rw [hrun X]
      show (blockStep (stepI {} m (GlueF4.declFix m X) cl.f cl.fn lb ρ _ _)).run o s = _
      rw [hkL, hL]
      rfl
  -- (i) the string agrees: both sides of `puts` (`PutsStrF6.puts_agree6`)
  let bsV : List Vellvm.Semantics.VellvmIntegers.int8 :=
    xs.map (fun y : BitVec 8 => Equiv.Bridge.Int.ofBV 8 y) ++ [Vellvm.Numeric.Integers.repr 8 10]
  have hszx : xs.length ≤ kk.size := by omega
  have hagree := fun {T O : Type} (r : Runner T O) (K : dvalue ⊕ dvalue → CFGtop T) =>
    Equiv.Whole.PutsStrF6.puts_agree6 r (anns_cconv anns) dt p0.1.1 K st addr aid bk base xs hnz hLd m dI dc
      aa ([a0].map (·.ty)) {} o s hP h0 hdI hbi (replaces_puts m) hplain.meet_empty hpaE hK
      (mayRunThreads_F6 hC hp) haa kk hkk hhid hck0 hkl hszx hpass hos
  obtain ⟨s', hs', hm', hac', hav', hat', haf', had'⟩ :=
    (hagree (VRunner (mcfg_ctx F) Unit) (fun _ => Ret ())).2
  -- Vellvm: the call instruction up to its call event, `puts`'s output, and the call's write
  have hdvs : [p0].mapM (fun pr => Equiv.Sim.OpdF5.atomVal5 (locals st) (globals st) (some pr.1.1) pr.1.2) =
      some [DVALUE_Base (DVALUE_Pointer (addr, some [aid]))] := by rw [hgst]; exact hvs
  let v8 : dvalue := DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.zero 8))
  let kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue) := fun y =>
    ITree.bind (Equiv.Sim.Call.callPost id dt anns md y) (fun _ => ITree.bind (denote_code rest' cv.va)
      (fun _ => denote_terminator vb.blk_term))
  have hVc : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → LibCallLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) ∧
      ∃ k' : Unit → MCFGbot O,
        TauTo (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]))
          (fun y => ITree.bind (kV y) k)) st) (Vis (.inl1 (IO_stdout bsV)) k') ∧
        TauTo (k' ()) (r.run (ITree.bind (kV (.inr v8)) k) st) := by
    intro T O r hr hlaw k
    refine ⟨(hV r hr k).trans ?_, ?_⟩
    · rw [bind_bind, denote_code_cons, bind_bind]
      refine (Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md cv.va hint
        hpa hfa _ st _ fv hdvs hfv).trans (.of_eq ?_)
      simp only [kV, bind_bind]; rfl
    · refine hlaw _ _ st _ (.inr v8) st ?_
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV st fun r K => (hagree r K).1
  have hpw : Equiv.Sim.InstrF2.PlainV (.int 32 (.val (BitVec.ofNat 32 1))) :=
    fun what _ => by
      unfold checkAttrsAll
      simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
      intro h; exact absurd rfl h
  have hfuel' : Equiv.Whole.RelF1.nCalls rest' < cl.fuel := by
    have hfn := Equiv.Whole.RelF1.nCalls_call [] rest' id dt
      (EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns [] md
    simp only [List.nil_append] at hfn
    omega
  have hrc := Equiv.Whole.LibIOF4.Puts.readCStr_of_loads s.mem (Equiv.Ops.blockPtr bk addr base) xs hnz
    hP kk hkk hhid hck0 hkl hszx
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    puts_call_tick6 m dI dc (Equiv.Ops.blockPtr bk addr base) aa ([a0].map (·.ty)) {} o s s' _ _ _ h0 hdI hbi
      (replaces_puts m) hplain.meet_empty hpaE hK (mayRunThreads_F6 hC hp) haa hrc hpass hos hs'
  -- F6's run machine: the `puts` call as one `LibCallStep.io` at a library head
  have hstep : VStep6 (Equiv.Corr.lower p) F x ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩ := by
    have hLH : GlueF4.LibHeadOK (Equiv.Corr.lower p) x := GlueF4.LibHeadOK.of_io hcode (GlueF4.libIO?_puts hf)
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    simp only at hpst hcode
    subst hpst
    refine ⟨.inr ⟨GlueF4.LibCallStep.io xtop _ rest' xcs xst xst
      (Equiv.Sim.Call.callWrite id v8 xst) xlog dt (anns_cconv anns) fv
      [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))] (Equiv.Sim.Call.callPost id dt anns md) _
      bsV hcode ?_
      (by simp only [GlueF4.libIntr?]; decide +kernel) hlk (.inl rfl), hLH⟩, by cases id <;> rfl⟩
    intro T O r hr hlaw k
    refine ⟨(Equiv.Sim.CallF5.VRun_call_to_event5 r id dt (string.ofString "puts") [p0] anns md xtop.va hint
        hpa hfa _ xst _ fv hdvs hfv), ?_⟩
    obtain ⟨k', h1, h2⟩ := hlaw _ _ xst _ (.inr v8) xst (by
      rw [hr]; exact puts_spec F fv hlk hT.1 dt p0.1.1 (anns_cconv anns) addr aid bsV xst fun r K => (hagree r K).1)
    exact ⟨k', h1, h2.trans (Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv k xst v8)⟩
  have htr' : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o
      ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩
      (FVM.HasTicks.tick s' .int) := by
    have h1 := Equiv.Whole.F6.oracleFrom6_step hTr hstep
    rw [hRq6] at h1
    rw [htick]; simpa using h1
  refine .inr (.inl ⟨dt, anns_cconv anns, fv,
    [(p0.1.1, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))], kV, st, st,
    Vellvm.Semantics.Libraries.puts_denotation,
    bsV, v8, dI, dc,
    [Val.ptr (.val (Equiv.Ops.blockPtr bk addr base))], [a0].map (·.ty), {},
    .int 32 (.val (BitVec.ofNat 32 1)), s, s',
    fun X => Classical.choose (hLc X), hVc, hlk, .inl rfl, hdI, .inl hbi, ?_, ?_, μ,
    ⟨{ x.top with code := rest' }, x.callers, Equiv.Sim.Call.callWrite id v8 st, x.log⟩,
    Equiv.Bridge.MemMap.Le.refl μ, ?_, rfl, Equiv.Whole.RunHypF3.LogExt.refl _,
    Equiv.Whole.RelF1.nCalls rest', hfuel', ?_⟩)
  · intro X
    rw [hrun X, Equiv.Whole.GlueF1.thenL_eq_thenK]
    exact (Classical.choose_spec (hLc X)).1
  · exact hs'
  · exact .step hstep (.refl _)
  · -- the resumed pair: `R_F5` mid-block after the call, the result slot dead (D-0019)
    have hpost : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind (kV (.inr v8)) k) st)
          (r.run (ITree.bind (ITree.bind (denote_code rest' cv.va) (fun _ => denote_terminator vb.blk_term)) k)
            (Equiv.Sim.Call.callWrite id v8 st)) := by
      intro T O r _ k
      simp only [kV, bind_bind]
      exact Equiv.Sim.Call.VRun_call_post r id dt anns md hfa hra hmdv _ st v8
    have hdead : ∀ x', id = .IId x' → x' ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d := by
      intro x' hid
      subst hid
      refine List.mem_flatMap.2 ⟨vb, hmem, List.mem_filterMap.2 ⟨_, hci, ?_⟩⟩
      have hc : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains (Equiv.FragX.nm "puts") = true :=
        List.contains_iff_mem.2 hf
      simp only [hc, Bool.and_true]
      rw [ite_eq_left_of_eq_true _ _ (by decide +kernel)]
    have hx : ∀ x', id = .IId x' → x' ∉ (sc0 ++ Equiv.Corr.codeSlots pre).filterMap _root_.id := by
      intro x' hid
      subst hid
      have hNall := Equiv.Whole.Scope.scope_nodup hR hW hsc
      rw [hcode0] at hNall
      have h := hNall
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at h ⊢
      exact Equiv.Whole.RelF1.nodup_mid_notMem (by simpa [Equiv.Corr.slotOf, List.append_assoc] using h)
    have hGK : GlueF4.GlobsKept s.mem s'.mem := by
      rw [hm']; exact GlueF4.GlobsKept.refl _
    have hFK : Equiv.Whole.GlueF3.FixedKept s.mem s'.mem := by
      rw [hm']; exact Equiv.Whole.GlueF3.FixedKept.refl _
    refine ⟨⟨⟨hS.1, hS.2.1, fun r hr k => ?_⟩, d, w, hH, hG, hGLog, hLib, Or.inr ?_⟩,
      Equiv.Whole.F6Mutations.Reach6.steps hRx (.step hstep (.refl _))⟩
    · rw [hpt, ← hS.2.1]
      exact hpost r hr k
    -- the call keeps the OS state: the module makes no system call (`WalkOkF6.noOsCalls_of_corrWith`, C2)
    have hos' : s'.os.started = false :=
      Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m (noOsCalls_F6 hC hp) _) hs' hos
    refine ⟨lb, isp ++ [.call ⟨.external dI, cfty, [a0], {}, {}, ctk, {}, none⟩],
      ρ.push (.int 32 (.val (BitVec.ofNat 32 1))), s',
      ⟨b, vb, sc0, pre ++ [((id, INSTR_Call (dt, EXP_Ident (ID_Global (Equiv.FragX.nm "puts"))) [p0] anns []), md)],
      rest', isr2, Equiv.Sim.Call.callWrite id v8 st,
      hb, hvb, hcur, hsc, by rw [hcode0]; simp, by rw [hins]; simp, ?_, ?_, hpost, ?_,
      Equiv.Whole.RelF3.framesF3_resume hFL ⟨hav', hac', hat', by rw [hm']⟩ (haf'.trans hFL.2.2.2.2.2.1), ?_,
      globalsLive4_resume hGL (Equiv.Bridge.MemMap.Le.refl μ) hFK hGK (by rw [had']), by rw [had']; exact hAd,
      hPd, ⟨?_, ?_, ?_, ?_, by rw [hm']; exact hInv.2.2.2.2⟩, fun X => ?_, Nat.le_refl _, ?_⟩, hos'⟩
    · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR2
    · rw [Equiv.Whole.RelF1.locals_callWrite]
      have hE' := Equiv.Whole.WildPairsF6.EnvRel6.push_none (t := cfty.ret)
        (w := .int 32 (.val (BitVec.ofNat 32 1))) hE
      cases id with
      | IId x' =>
        have hmx : (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d).contains x' = true := List.contains_iff_mem.2 (hdead x' rfl)
        have := envRel6_add_notin v8 hE' (by
          simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
            List.mem_append, not_or]
          exact ⟨not_mem_maskSc (hx x' rfl), by simp⟩)
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc, hdead x' rfl] using this
      | IVoid n =>
        simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, Equiv.Corr.slotOf,
          Inst.resultTy, maskSc] using hE'
    · exact ⟨by cases id <;> exact hFV0, by cases id <;> exact hgst, hgs0⟩
    · rw [hm']; cases id <;> exact hMF
    · rw [hm']
      refine liveF6_resume_same (v := v8) hInv.1 ?_ rfl rfl rfl rfl (by rw [hpst]; cases id <;> rfl)
      intro i u hu
      simp only [Equiv.Whole.RelF1.locals_callWrite] at hu
      rw [hpst]
      cases id with
      | IId x' =>
        simp only [Equiv.Sim.RMLaw.lookup_add] at hu
        split at hu
        · exact .inr (Option.some.inj hu).symm
        · exact .inl hu
      | IVoid _ => exact .inl hu
    · rw [hm']; exact hInv.2.1
    · rw [hm']; exact hInv.2.2.1
    · rw [hm']; exact hInv.2.2.2.1
    · exact (Classical.choose_spec (hLc X)).2 _ s' (LibCallL4.plainVAt_of hpw o s')
        (fun ht => hm' ▸ htfe ht)
    · refine ⟨fun x2 hx2 => ?_, ?_,
        ⟨⟨hac' ▸ hActs.1.1, Equiv.Ops.HeapSite.liveMarks_mono hActs.1.2 hac' (by rw [hm']; exact Nat.le_refl _)⟩,
          hActs.2.of_acts_eq hac'⟩,
        ?_, by rw [hm']; exact hCG,
        fun x2 hx2 => by
          cases hx2
          rw [hm']
          exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv (hUO x rfl) (by rw [hpst]; cases id <;> rfl),
        htr'⟩
      · cases hx2
        exact ⟨hpc, rfl, hpt, rfl⟩
      · -- puts-roots: closed by `rootsF4_push_nonptr` (an `i8` result is no root)
        have hsc : ∀ c, sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, c), md)]) =
            (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf id] := fun c => by
          simp [Equiv.Corr.codeSlots, List.append_assoc]
        rw [hsc]
        refine rootsF4_push_nonptr hRoots (fun _ h => by cases h) (fun i => ?_) hm' hac'
        rw [Equiv.Whole.RelF1.locals_callWrite]
        cases id with
        | IId x' =>
          simp only [Equiv.Corr.slotOf, Option.some.injEq, lvF4, Equiv.Sim.RMLaw.lookup_add]
          by_cases h : x' = i
          · simp only [h, ite_true, v8]
          · simp only [h, ite_false]
        | IVoid _ => simp [Equiv.Corr.slotOf]
      · -- puts-loglocals: `LocalsInLogG`/`MemInLogG` after `puts` (the new local is an
        -- `i8`, the log, globals and Vellvm memory unchanged; closed by `inLogG_of`)
        intro x2 hx2
        cases hx2
        refine inLogG_of (hLGx x rfl) rfl (by rw [← hpst]; cases id <;> rfl)
          (by rw [← hpst]; cases id <;> rfl) fun i u hu _ => ?_
        rw [Equiv.Whole.RelF1.locals_callWrite] at hu
        rw [hpst]
        cases id with
        | IId x' =>
          rw [Equiv.Sim.RMLaw.lookup_add] at hu
          split at hu
          · cases hu; exact .inr rfl
          · exact .inl hu
        | IVoid _ => exact .inl hu

/-- **`callPuts6` at one exemption** (`callPuts6_scan` at `E₀ := E`, `E₁ := False`, `putsScanOk_false`):
the whole-global premise `PutsExcept6 E` alone, as before the scan premise was split off. -/
theorem callPuts6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hargv : Equiv.Whole.PutsStrF6.PutsExcept6 E p F)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq) {Bx : VPos → Prop}
    (hBB : ∀ x i c, Reach6 p F x → x.top.code = i :: c → PutsHead i → ¬ Bx x →
      ¬ Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F x) :
    CallPuts6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  callPuts6_scan p ws m F genv o hC hp hargv (Equiv.Whole.PutsStrF6.putsScanOk_false p F)
    (fun _ h => .inl h) hRqN hBB

/-- **`callPutchar6` at `Rq6`** (`callPutchar6_rq` at `F6.rqStd_rq6`). -/
theorem callPutchar6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p) :
    CallPutchar6 p ws m F genv o wild :=
  callPutchar6_rq p ws m F genv o hC hp Equiv.Whole.F6.rqStd_rq6

/-- **`callPuts6` at `Rq6`** (`callPuts6_rq` at `F6.rqStd_rq6`). -/
theorem callPuts6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hargv : Equiv.Whole.PutsStrF6.PutsArgv6 p F) :
    CallPuts6 p ws m F genv o wild :=
  callPuts6_rq p ws m F genv o hC hp hargv Equiv.Whole.F6.rqStd_rq6 (fun _ _ _ _ _ _ hn => hn)

end Steps

end Equiv.Whole.CallLibF6

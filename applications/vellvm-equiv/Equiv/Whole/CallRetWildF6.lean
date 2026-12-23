import Equiv.Whole.CallDefF6

/-!
# Calls, returns and φ at `wild := true` (statements)

Full F6 lets a local hold an `inttoptr` result: Vellvm's wildcard pointer
`(a, none)`, related to LLVM2Lean's `noprov` (`PtrRel.noprovWild`). The F6a statements of the
call, return and φ steps carry `RelF6.NoprovOk6 false` (`NoNoprov`) and `LeafProv6 false`, which
exclude it. This file restates each of them at a `wild : Bool` parameter and edits no existing
statement. The in-place text indexed over
`(wild : Bool := false)` (`GlueF6Step.RetValOk6`/`LiveValF6`/`RetLive6`, `TermStepF6.RetProd6`,
`TermStepF6.liveF6_jump5`) is canonical, and the name here is
an `abbrev` of it with `wild` first. `GlueF6Step.AtTermF6 … wild` is the glue-layer text on the
walk relation, not here. The style is `PtrOpI2PF6`'s and `WalkOkF6.LivePtr6`'s: reducible
`Bool`-matched clauses whose `false` arm is the F6a text by `rfl`, named `Prop`s for the step
statements, the `false` instance from the existing theorems, and rule 6.

## Value-level clauses (`false` arm = F6a text)

| name | `false` arm | `true` arm |
|------|-------------|------------|
| `RetValOk6W` (abbrev of `RetValOk6 · wild`) | `valNoprov w = false` (`StepF6G`'s `wOk`) | `True` |
| `PtrShapeW` | `CallF3.PtrShape` (poison or `.val q` with a record) | also `.noprov a r sl st` |
| `ArgsOKrPW` | `GlueF3.ArgsOKrP` (`StepF6G` alt. 4's callee entry) | also a `noprov` under `{}` |
| `ArgLiveW`/`ArgsLiveW` | `CallArgsF6.ArgLiveF6`/`ArgsLiveF6` | `LeafProv6 true`, no `valNoprov` |
| `LiveValW`/`RetLiveW` (abbrevs of `LiveValF6`/`RetLive6 … wild`) | F6a's text | conjunct 1 is `LeafProv6 true` |

Each has a `.weaken` (`false` → `true`).

`CallF5.ArgSrc5` needs no wild form: its third disjunct's `valNoprov w = false` is about a
pointer-free constant, which is never `noprov` at any `wild`. Its local disjunct says nothing about
the value; the consumer (`CallArgsF6.argLive6_of_src`) reads `valNoprov` off `LiveF6`'s (L4), which
`ArgLiveW true` no longer asks.

## Step statements (named `Prop`s at `wild`)

* `ArgSim6W`/`ArgsSim6W`: `CallF6.arg_sim6`/`args_sim6` with `hN : NoprovOk6 wild ρ` and
  `PtrShapeW wild`. At `true` the `noprovNil`/`noprovWild` cases of `arg_sim6` (CallF6:178-183,
  refuted by `hN` at `false`) are real: a `noprov` local passed to a call. Its `PlainVS` holds
  (`checkDeref` returns the value when no byte is needed, `Sem/Frame.lean:828`, and `argPre` passes
  a `noprov` when `needOf = 0` and there is no `byval`, `:972`); `CallRetWildF6Examples` checks the
  `PlainVS` instance.
* `CallSim6W`: `CallF6.call_sim6` (CallF6:322's `hN`) with the same two substitutions; every other
  binder and conjunct is `call_sim6`'s.
* `RetProd6W`: an abbrev of `TermStepF6.RetProd6 … wild` (`AtTermF6 … wild`, `RetValOk6 · wild`,
  `RetLive6 … wild`).
* `CallDef6ResumeW`: `CallDefF6Ret.CallDef6Resume` with `InvF6 … wild` before and after,
  `RetLiveW wild` and `RetValOk6W wild`.
* `LiveJump6W`: `TermStepF6.liveF6_jump5` with `LiveF6 … wild` in and out and
  `hN : NoprovOk6 wild ρ'`. A φ of an `inttoptr` local copies a `(a, none)` leaf, which `LeafProv6
  true` admits.

`argSim6W_false`, `argsSim6W_false`, `callSim6W_false`, `retProd6W_false`, `callDef6ResumeW_false` and
`liveJump6W_false` give each at `false` from the existing theorem or as the existing `Prop` (by
`Iff.rfl`). None is proved at `true`.

## Design points for the consumers

1. **The callee's entry needs a wild disjunct.** `StepF6G`'s alternative 4 asks
   `ArgsOKrP s1.mem (argPairs fng.paramAttrs vs)`. A `noprov` argument is none of `ArgOK` (only
   `.val` pointers), poison or `ptrFreeTop`, so a call passing an `inttoptr` result cannot meet
   alternative 4 today. LLVM2Lean does enter with it (`needsRoot` is `false` off `.ptr (.val _)`,
   `Sem/Frame.lean:308`; `checkAttrs` under `{}` returns it). `ArgsOKrPW true` is the clause
   `StepF6G` needs at full F6; `not_argsOKrP_noprov`/`argsOKrPW_true_noprov` are its rule 6.
   Restating `StepF6G` changes `StepF6`'s shape for every level and is not done here.
2. **The callee's entry relation.** `CalleeEntryF6.CalleeEntry6` takes `ArgsLiveF6` and concludes
   `R_F6 … ` at F6a. Its full-F6 form takes `ArgsLiveW true` and concludes `R_F6 … true` (`R_F6`'s
   `wild` parameter belongs to the walk layer; that statement is `CallStepWildF6.callDef6W`).
3. **`AtTermF6 … wild`** is what `RetProd6W` reads; at the walk layer it is reached from
   `Mid6 … wild` (`R_F6 … wild`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Sim.Instr
open LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap TyRel ValRel)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt FTab RunsTo)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 LocalsInLogG GlobalConstAid HeapAid)
open Equiv.Whole.RelF6 (LeafProv6 NoprovOk6 LiveF6 InvF6 StackVisKept6 CalleeKeep6 CalleeKeep6Os)
open Equiv.Whole.RelF3 (dvPtrs dvAids)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack)
open Equiv.Whole.F6 (Reach6 VStep6 Rq6 OracleFrom6)
open Equiv.Whole.GlueF6Step (AtTermF6 RetValOk6 RetLive6 LiveValF6)
open Equiv.Sim.CallF3 (PlainVS PtrShape)
open Equiv.Sim.InstrF4Mem (EvalsTo GlobalOpd)
open Equiv.Sim.LocalsLive4 (GlobalsLive4 GlobalPtr)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.CallF5 (ArgSrc5)
open Equiv.Sim.CallF6 (BlocksMapped)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.CallRetWildF6

/-! ## 1. Value-level clauses -/

/-- **`StepF6G`'s `wOk` at `wild`**: an abbreviation of `GlueF6Step.RetValOk6 w wild`; its
in-place text is canonical. With `wild` first, at `false` it is F6a's
`valNoprov w = false` (the caller's (L4)); at `true` it is `True`, since the caller's (L4) is
`NoprovOk6 true = True` and an `inttoptr` result may be returned. -/
abbrev RetValOk6W (wild : Bool) (w : Val) : Prop := RetValOk6 w wild

theorem retValOk6W_false {w : Val} : RetValOk6W false w ↔ RetValOk6 w := Iff.rfl

theorem RetValOk6W.weaken {w : Val} (_ : RetValOk6W false w) : RetValOk6W true w := trivial

/-- **An argument's shape at `wild`** (`arg_sim6`'s `PtrShape`): at `false` `CallF3.PtrShape` (a
pointer argument is poison or `.val q` with a block record); at `true` it may also be a pointer
without provenance (an `inttoptr` result held in a local, any `res`/`sole`/stamp). -/
@[reducible] def PtrShapeW : Bool → St → dtyp → Val → Prop
  | false, s, dt, w => PtrShape s dt w
  | true, s, dt, w => dt = .DTYPE_Base .DTYPE_Pointer →
    w = .ptr .poison ∨ (∃ (q : Ptr) (k : BlockMeta), w = .ptr (.val q) ∧ s.mem.meta? q.blk = some k) ∨
      ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
        w = .ptr (.noprov a r sl st)

theorem PtrShapeW.weaken {s : St} {dt : dtyp} {w : Val} (h : PtrShapeW false s dt w) :
    PtrShapeW true s dt w := fun hd => (h hd).imp_right .inl

/-- **The callee's entry check at `wild`** (`StepF6G` alternative 4's `ArgsOKrP`; design point 1):
at `false` `GlueF3.ArgsOKrP`; at `true` an argument may also be a pointer without provenance under
empty entry attributes, which `checkAttrs "parameter" {}` returns unchanged and which needs no
root (`needsRoot` is `false` off `.ptr (.val _)`). -/
@[reducible] def ArgsOKrPW : Bool → Mem → List (Val × ParamAttrs) → Prop
  | false, m, ps => GlueF3.ArgsOKrP m ps
  | true, m, ps => ∀ x ∈ ps, ArgOK m x.1 x.2.forEntry ∨ (x.2.forEntry = {} ∧ x.1 = .ptr .poison) ∨
    (x.2.forEntry = {} ∧ Equiv.Sim.L.Val.ptrFreeTop x.1 = true) ∨
    (x.2.forEntry = {} ∧ ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
      x.1 = .ptr (.noprov a r sl st))

theorem ArgsOKrPW.weaken {m : Mem} {ps : List (Val × ParamAttrs)} (h : ArgsOKrPW false m ps) :
    ArgsOKrPW true m ps := fun x hx => (h x hx).imp_right (Or.imp_right .inl)

/-- **One argument's liveness at `wild`** (`CallArgsF6.ArgLiveF6`): at `true` a pointer leaf may
have the wildcard provenance (`LeafProv6 true`) and the LLVM2Lean value may be `noprov`; the
allocation-id clause is `ArgLiveF6`'s (a wildcard leaf has no allocation id). -/
@[reducible] def ArgLiveW : Bool → MemMap → VPos → Mem → dvalue → Val → Prop
  | false, μ, x, mem, dv, w => CallArgsF6.ArgLiveF6 μ x mem dv w
  | true, μ, x, mem, dv, _ =>
    (∀ p ∈ dvPtrs dv, LeafProv6 true p) ∧
    ∀ aid ∈ dvAids dv,
      (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
      (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
      ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
        k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false)

theorem ArgLiveW.weaken {μ : MemMap} {x : VPos} {mem : Mem} {dv : dvalue} {w : Val}
    (h : ArgLiveW false μ x mem dv w) : ArgLiveW true μ x mem dv w :=
  ⟨fun p hp => LeafProv6.weaken (h.1 p hp), h.2.2⟩

/-- **A call's pointer arguments at `wild`** (`CallArgsF6.ArgsLiveF6`, the callee entry's premise;
design point 2): at `true` (L0) is `LeafProv6 true` and (L4) is dropped (`NoprovOk6 true`). -/
@[reducible] def ArgsLiveW : Bool → MemMap → VPos → Mem → List (dtyp × dvalue) → List Val → Prop
  | false, μ, x, mem, args, vs => CallArgsF6.ArgsLiveF6 μ x mem args vs
  | true, μ, x, mem, args, vs =>
    (∀ a ∈ args, ∀ p ∈ dvPtrs a.2, LeafProv6 true p) ∧ NoprovOk6 true ⟨vs⟩ ∧
    (∀ a ∈ args, ∀ aid ∈ dvAids a.2,
      (GlobalConstAid μ mem aid → ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧
        k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false) ∧
      (GlobalConstAid μ mem aid ∨ HeapAid μ x mem aid ∨
      ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
        k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧ ∀ o, μ.pad b o = false))

theorem ArgsLiveW.weaken {μ : MemMap} {x : VPos} {mem : Mem} {args : List (dtyp × dvalue)}
    {vs : List Val} (h : ArgsLiveW false μ x mem args vs) : ArgsLiveW true μ x mem args vs :=
  ⟨fun a ha p hp => LeafProv6.weaken (h.1 a ha p hp), trivial, h.2.2⟩

/-- **A returned value's liveness at `wild`**: an abbreviation of `GlueF6Step.LiveValF6 … wild`
(in place). At `true` its first conjunct is `LeafProv6 true` (an `inttoptr` result may
be returned); the allocation-id conjuncts do not depend on `wild`. -/
abbrev LiveValW (wild : Bool) (q : mcfg dtyp) (μ : MemMap) (y : VPos) (mem : Mem) (v : dvalue) :
    Prop :=
  LiveValF6 q μ y mem v wild

theorem LiveValW.weaken {q : mcfg dtyp} {μ : MemMap} {y : VPos} {mem : Mem} {v : dvalue}
    (h : LiveValW false q μ y mem v) : LiveValW true q μ y mem v :=
  ⟨fun p hp => LeafProv6.weaken (h.1 p hp), h.2⟩

/-- **`RetLive6` at `wild`**: an abbreviation of `GlueF6Step.RetLive6 … wild` (in place):
every value `y`'s `ret` can return is `LiveValW wild`. -/
abbrev RetLiveW (wild : Bool) (q : mcfg dtyp) (F : FTab) (μ : MemMap) (y : VPos) (mem : Mem) :
    Prop :=
  RetLive6 q F μ y mem wild

theorem retLiveW_false {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem} :
    RetLiveW false q F μ y mem ↔ RetLive6 q F μ y mem := Iff.rfl

theorem RetLiveW.weaken {q : mcfg dtyp} {F : FTab} {μ : MemMap} {y : VPos} {mem : Mem}
    (h : RetLiveW false q F μ y mem) : RetLiveW true q F μ y mem :=
  fun v st' hr => LiveValW.weaken (h v st' hr)

/-! ## 2. The call: arguments (`arg_sim6`/`args_sim6` at `wild`) -/

section Args
variable [Who]

/-- **One argument of an F6 call at `wild`** (`CallF6.arg_sim6`'s statement with
`hN : NoprovOk6 wild ρ` and `PtrShapeW wild`). At `true` a local may hold a `noprov` pointer and be
passed (`arg_sim6`'s `noprovNil`/`noprovWild` cases become reachable). -/
def ArgSim6W (o : Orc) (wild : Bool) : Prop :=
  ∀ {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id},
    EnvRel μ.ι sc Γ l ρ → NoprovOk6 wild ρ → BlocksMapped μ s.mem → GlobalsLive4 μ m genv s →
    0 < s.mem.blocks.size →
    ∀ {dt : dtyp} {e : exp dtyp} {a : LLVM2Lean.IR.Arg},
    TyRel dt a.ty → Equiv.Corr.OpdRel m sc dt e a.val → Equiv.Corr.tatomD5 gl (dt, e) = true →
    Equiv.Corr.opdPtrOkD (dt, e) = true → GlobalOpd m e → Opd.check m Γ a.val a.ty = .ok () →
    ∃ (dv : dvalue) (w : Val), atomVal5 l genv (some dt) e = some dv ∧
      EvalsTo ρ a.val o s w ∧ ValRel μ.ι dt dv w ∧ PlainVS (o := o) s w ∧
      PtrShapeW wild s dt w ∧ ArgSrc5 μ s.mem l ρ dt e dv w

/-- `ArgSim6W false` is `arg_sim6`. -/
theorem argSim6W_false (o : Orc) : ArgSim6W o false :=
  fun hE hN hmap hG hwf _ _ _ hty hO hF hpo hgo hc =>
    Equiv.Sim.CallF6.arg_sim6 (o := o) hE hN hmap hG hwf hty hO hF hpo hgo hc

/-- **Call arguments, F6, at `wild`** (`CallF6.args_sim6`'s statement with `NoprovOk6 wild ρ` and
`PtrShapeW wild`). `call_sim6` reads only this from its arguments; its `wild` form is `CallSim6W`. -/
def ArgsSim6W (o : Orc) (wild : Bool) : Prop :=
  ∀ {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id},
    EnvRel μ.ι sc Γ l ρ → NoprovOk6 wild ρ → BlocksMapped μ s.mem → GlobalsLive4 μ m genv s →
    0 < s.mem.blocks.size →
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
        (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        EvalsTo ρ a.val o s w ∧ TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧
        PlainVS (o := o) s w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ PtrShapeW wild s p.1.1 w ∧
        ArgSrc5 μ s.mem l ρ p.1.1 p.1.2 dv w

/-- `ArgsSim6W false` is `args_sim6`. -/
theorem argsSim6W_false (o : Orc) : ArgsSim6W o false :=
  fun hE hN hmap hG hwf _ _ _ hA hF hgo hc =>
    Equiv.Sim.CallF6.args_sim6 (o := o) hE hN hmap hG hwf hA hF hgo hc

end Args

/-! ## 2b. The call itself (`call_sim6` at `wild`) -/

section CallL
open Vellvm.Semantics.EOU Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Memory
open Equiv.Sim.InstrF3 Equiv.Sim.L Equiv.Sim.Call LLVM2Lean
open Equiv.Sim.CallF4 (CallF4)
variable [Who]

/-- **A direct call of a defined function, F6, at `wild`** (`CallF6.call_sim6`, CallF6:316, with
`hN : NoprovOk6 wild ρ` for `NoNoprov ρ` and `PtrShapeW wild` in the per-argument conclusion; every
other binder and conjunct is `call_sim6`'s, word for word). At `true` an argument held in a local
may be `noprov` (`arg_sim6`'s `noprovNil`/`noprovWild` cases); its `PlainVS`, which `CallF4.plain`
asks, holds (`CallRetWildF6Examples.plainVS_noprov`). The callee's entry check is not here: it is
`StepF6G` alternative 4's (`ArgsOKrPW`, design point 1). -/
def CallSim6W (o : Orc) (wild : Bool) : Prop :=
  ∀ {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {names libs : List function_id} {gl : List global_id} {ha : Bool} {s₀ : St}
    {genv : Vellvm.Semantics.Handlers.Global.global_env},
    EnvRel μ.ι sc Γ l ρ →
    NoprovOk6 wild ρ →
    BlocksMapped μ s₀.mem →
    GlobalsLive4 μ m genv s₀ →
    0 < s₀.mem.blocks.size →
    Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c) →
    Equiv.Corr.callOkD5 names libs gl ha id (.INSTR_Call (dt, fe) args anns obs) = true →
    (∀ p ∈ args, Equiv.Corr.opdPtrOkD p.1 = true) →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok () →
    (∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {}) →
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      fe ≠ .EXP_Ident (.ID_Global (.Name (string.ofString dc.name)))) →
    Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp fe = none →
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧ (c.tail = .tail → ha = false) ∧
      args.mapM (fun p => atomVal5 l genv (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel μ.ι p.1.1 dv w ∧ Equiv.Corr.OpdRel m sc p.1.1 p.1.2 a.val ∧
        atomVal5 l genv (some p.1.1) p.1.2 = some dv ∧ EvalsTo ρ a.val o s₀ w ∧
        PtrShapeW wild s₀ p.1.1 w ∧ ArgSrc5 μ s₀.mem l ρ p.1.1 p.1.2 dv w) ∧
      CallF4 (o := o) m ρ c g fn ws s₀ ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → globals st = genv → Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (Equiv.Sim.Call.callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (Equiv.Sim.Call.callWrite id v st))) ∧
      -- LLVM2Lean: around the callee's run, not `tail`
      (c.tail ≠ .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s₀) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) s₂ w →
            kL (.ret w) s₂ = (blockStep (k w)).run o s₂) ∧
      -- LLVM2Lean: `tail`
      (c.tail = .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret),
        caller.paramAttrs.all (·.byval.isNone) = true →
        ∃ kL : Ret → St → FVM.T LLVM2Lean.IR.Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            Equiv.Sim.Call.thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
              (s₀.setMem (s₀.hideMem true))) kL ∧
          ∀ (w : Val) (s₂ : St), PlainVS (o := o) (s₂.setMem (s₂.hideMem false)) w →
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) ∧
      -- the continuation is `denote_instr`'s own (`RunHypF3.CallPin`)
      post = Equiv.Sim.Call.callPost id dt anns md

/-- `CallSim6W false` is `call_sim6`. -/
theorem callSim6W_false (o : Orc) : CallSim6W o false :=
  fun hE hN hmap hG hwf hI hF hpo hgo hw hM hnd hni =>
    Equiv.Sim.CallF6.call_sim6 (o := o) hE hN hmap hG hwf hI hF hpo hgo hw hM hnd hni

end CallL

/-! ## 3. The return: the producer (`RetProd6`) and the resume (`CallDef6Resume`) at `wild` -/

section Ret
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The returned value's producer obligation at `wild`**: an abbreviation of
`TermStepF6.RetProd6 … wild` (in place): at a `Reach6` terminator of a block whose
invariant is `InvF6 … wild` (`AtTermF6 … wild`), the returned value meets `RetValOk6W wild` and
`RetLiveW wild`. -/
abbrev RetProd6W (wild : Bool) : Prop := Equiv.Whole.TermStepF6.RetProd6 p ws m F genv o wild

/-- `RetProd6W false` is `RetProd6`, the named premise of `TermStepF6.termStep6`. -/
theorem retProd6W_false :
    RetProd6W p ws m F genv o false ↔ Equiv.Whole.TermStepF6.RetProd6 p ws m F genv o := Iff.rfl

end Ret

/-- **CallDef6 part (c), the resume, at `wild`** (`CallDefF6Ret.CallDef6Resume`): the caller's
block invariant is `InvF6 … wild` at the `call` and after the resume, and the callee's returned
value meets `RetLiveW wild` and `RetValOk6W wild`, and the callee's returning memory
`RetMemPtrs6 … wild` (`RetK6`'s fifth conjunct at `wild`, which `CallDef6Resume` takes).
At `true` a returned `noprov` is admitted: the caller's (L4) is
`NoprovOk6 true`, and its (L0) leaf `(a, none)` is `LeafProv6 true`. Proved at every `wild` by
`CallDef6ResumeWProof.callDef6ResumeW`. -/
def CallDef6ResumeW (wild : Bool) : Prop :=
  ∀ (q : mcfg dtyp) (F : FTab) (o : Orc) (μ μ' : MemMap) (d : VDef) (x y x2 : VPos) (cl : SegL)
    (ρ : Env) (s s2 : St) (sc0 : Equiv.Corr.Scope) (pre rest' : code dtyp) (id : instr_id) (dt' : dtyp)
    (v : dvalue) (w : Val) (st2 : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame),
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild →
    (∃ fr, s.mem.frames = fr :: cl.s0.mem.frames) →
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals x.st) ρ s →
    (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size →
    (∀ x', id = .IId x' → x' ∉ Equiv.Corr.mallocRootsD d) →
    LocalsInLogG q x (Equiv.Corr.argvOf d) →
    0 < s.mem.blocks.size →
    μ.Le μ' → ValRel μ'.ι dt' v w →
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
    globals st2 = globals x.st →
    FrameBack s s2 → Equiv.Whole.GlueF3.StackKept s.mem s2.mem →
    Equiv.Whole.GlueF3.FixedKept s.mem s2.mem → CalleeKeep6Os s s2 →
    Equiv.Whole.RunHypF3.LogExt x.log y.log →
    RelF3.LogMatch μ' y s2.mem → RelF3.StackLogged μ' y s2.mem → RelF3.AlignInv μ' y s2.mem →
    GlueF4.HeapRetLog4 q F μ' y s2.mem → Equiv.Whole.GlueF3.PadG μ' s2.mem →
    RetLiveW wild q F μ' y s2.mem → RetValOk6W wild w →
    StackVisKept6 s.mem s2.mem →
    Equiv.Whole.GlueF6Step.RetMemPtrs6 q F μ' y s2.mem wild →
    x2 = ⟨{ x.top with code := rest' }, x.callers,
      Equiv.Sim.Call.callWrite id v (Equiv.Sim.VInstr.retSt x.st st2 fm), y.log⟩ →
    InvF6 μ' (Equiv.Corr.argvOf d) x2 cl (ρ.push w) s2.mem wild ∧
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) (locals x2.st)
      (ρ.push w) s2 ∧
    LocalsInLogG q x2 (Equiv.Corr.argvOf d) ∧
    (haveI : Who := Who.main; PlainVS (o := o) s2 w)

/-- `CallDef6ResumeW false` is `CallDef6Resume`, the named premise `hRes` of `CallDefF6.callDef6`. -/
theorem callDef6ResumeW_false : CallDef6ResumeW false ↔ CallDefF6Ret.CallDef6Resume := Iff.rfl

/-! ## 4. φ: `LiveF6` across a jump at `wild` -/

section Jump
open Equiv.Corr (mentionsD atomD5)
open Equiv.Sim.TermF5 (phiVals5)

/-- **`LiveF6` across an F5 jump at `wild`** (`TermStepF6.liveF6_jump5`'s statement with
`LiveF6 … wild` in and out and `hN : NoprovOk6 wild ρ'`). At `true` a φ over an `inttoptr` local
copies its `(a, none)` leaf, which `LeafProv6 true` admits, and LLVM2Lean's φ copies its `noprov`
value into `ρ'`, which `NoprovOk6 true` admits. -/
def LiveJump6W (wild : Bool) : Prop :=
  ∀ {μ : MemMap} {ex : Option local_id} {x x' : VPos} {ρ' : Env} {ρ : Env}
    {mem : Mem} {gl : List global_id} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {f : block_id}
    {ps : List ((local_id × phi dtyp) × List (metadata dtyp))} {vs : List (local_id × dvalue)},
    LiveF6 μ ex x ρ mem wild → phiVals5 (locals x.st) genv f ps = some vs →
    (∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps → ∀ a ∈ args, atomD5 gl a.2 = true) →
    (∀ g gv, g ∈ gl → Maps.lookup g genv = some gv → ∀ p ∈ dvPtrs gv, GlobalPtr μ mem p) →
    (∀ y, ex = some y → ∀ i fm dt args md, ((i, Phi fm dt args), md) ∈ ps →
      ∀ a ∈ args, mentionsD y a.2 = false) →
    NoprovOk6 wild ρ' →
    x'.log = x.log → locals x'.st = addAll (locals x.st) vs →
    Equiv.Whole.F6.vmem x'.st.1 = Equiv.Whole.F6.vmem x.st.1 →
    LiveF6 μ ex x' ρ' mem wild

/-- `LiveJump6W wild` is `liveF6_jump5`, indexed in place over `{wild}`. -/
theorem liveJump6W (wild : Bool) : LiveJump6W wild :=
  fun hL hφ hat hgl hxa hN hlog hst hvm =>
    Equiv.Whole.TermStepF6.liveF6_jump5 hL hφ hat hgl hxa hN hlog hst hvm

/-- `LiveJump6W false` is `liveF6_jump5`. -/
theorem liveJump6W_false : LiveJump6W false := liveJump6W false

end Jump

end Equiv.Whole.CallRetWildF6

import Equiv.Whole.ArgvStrChainAccInst
import Equiv.Whole.ArgvStrChainAccCall
import Equiv.Whole.ArgvStrAccEnvCall
import Equiv.Whole.ArgvStrAccEnv
import Equiv.Whole.ArgvStrPlaceAlloca
import Equiv.Whole.ArgvStrPlaceMalloc
import Equiv.Whole.EntryF6VEntry

/-!
# The Vellvm half of the link from the chain invariant

`strLinkV_of_chain` proves `StrLinkVStmt` (F3 and F4, `StrLockV`, at every `ReachL` configuration of
the `"todo"` run under `StrCtx`) from two named statements:

* `ChainStmt` (`ArgvStrChain`): the chain invariant `ChainF6` at every
  reached configuration, in the setting `ChainSetting`;
* `MallocCallSiteStmt` (defined here; proved as `mallocCallSite` in
  `ArgvStrLinkVMallocSite`): an unstarted `malloc` environment frame comes
  from a reached call head with the same size value, internal tick count and occupied ranges.

The fields:

* **F3.inst**: `ArgvStrChainAccInst.strAcc_inst_of_chainF6`:
  at `.exec (.fn fr) st`, `ChainAt` gives the frame's `FrameF6At` (`MidF6R`), and
  `strAcc_inst_of_mid` gives `AccOffP` at every access operand of the head.
* **F3.env**: `StrAccEnvStmt` (`StrAccEnvAt`, `StrAcc.env`'s body verbatim), by `strAccEnv_of_chain`:
  `strAccEnv_of_call` (`ArgvStrAccEnvCall`) applied to
  `strAccCall_onReach`, which is `strAccCall_of_chainStmt` (`ArgvStrChainAccCall`) at the
  `ChainSetting` that `chainSetting_of_ctx` gives. `strLinkV_of_chain_env`
  takes `StrAccEnvStmt` as a premise.
* **F4.alloca**: `FrameF6At` again, and `strPlace_alloca_of_mid_rq6` at the head.
* **F4.malloc**: `MallocCallSiteStmt` gives the caller `fr0` at a reached state `s0`. `ChainStmt` at
  that configuration gives its `FrameF6At`. The head is a call of the declaration named `malloc`, so
  Vellvm's head names the `malloc` intrinsic (`libIntr_of_mallocCall`, from `InstRel.call`'s
  `CalleeRel.external`). `strPlace_malloc_of_mid6` then gives `PlaceAt` at `s0`, which
  the tick and occupied equalities move to the environment frame's state
  (`placeAt_congr_occupied`).

`ChainStmt` is stated at a function table `F` and globals `genv` with `FunTable (lower p) F genv`,
tied to an `Entry6` with table `F6EntryF0.F0 p`. `StrCtx` has neither, so `chainSetting_of_ctx` takes
them from the chosen entry (`F0_spec`; the entry exists by `entry6_of_F6p` and `vEntry6`,
premise-free) and `ws` from `CorrP`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 RunHypF6 oracleOf6)
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The `malloc` call site -/

/-- **An unstarted `malloc` environment frame comes from its call site**: at a reached `.exec (.env
e) st` acting for the declaration `malloc` (`e.exit = none`, not yet started) with size argument
`k`, there is a reached function frame `fr0` at state `s0` whose head calls the declaration
`e.decl` with a first operand of value `k`, and the environment frame's state has `s0`'s internal
tick count and occupied ranges. Proved by `mallocCallSite` in
`ArgvStrLinkVMallocSite`; `strLinkV_of_chain` takes it as a premise. -/
def MallocCallSiteStmt : Prop :=
  ∀ p m f fn l s1, StrCtx p m f fn l s1 → ∀ x,
    ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x →
    ∀ e st dc (k : BitVec 64), x.1 = .exec (.env e) st → e.exit = none → e.started = false →
      m.decls[e.decl]? = some dc → dc.name = "malloc" → e.args.head? = some (.int 64 (.val k)) →
      ∃ fr0 st0 s0 c a, ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") (.exec (.fn fr0) st0, s0) ∧
        headInst m fr0 = some (.call c) ∧ c.callee = .external e.decl ∧ c.args.head? = some a ∧
        OpdVal (oracleOf6 p m "todo") s0 fr0.env a.val (.int 64 (.val k)) ∧
        x.2.ticks.int = s0.ticks.int ∧ x.2.mem.occupied = s0.mem.occupied

/-! ## Small facts -/

/-- `headInst` names the frame's block and the instruction at its `pc`. -/
theorem headInst_someLV {m : Module} {fr : FnFrame} {fn : Func} {i : Inst}
    (hf : m.funcs[fr.fn]? = some fn) (h : headInst m fr = some i) :
    ∃ b, fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some i := by
  unfold headInst at h
  rw [hf] at h
  cases hb : fn.blocks[fr.blk]? with
  | none => simp [hb] at h
  | some b => exact ⟨b, rfl, by simpa [hb] using h⟩

/-- A callee related to a declaration is that declaration, by name. -/
theorem calleeRel_external {m : Module} {s : string} {d : DeclId}
    (h : Equiv.Corr.CalleeRel m s (.external d)) :
    ∃ dc, m.decls[d]? = some dc ∧ string.ofString dc.name = s := by
  cases h with
  | external hdc hn => exact ⟨_, hdc, hn⟩

/-- A Vellvm call of `@malloc` names the `malloc` intrinsic. -/
theorem libIntr_of_mallocCall (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (obs : List (operand_bundle dtyp)) (md : List (metadata dtyp)) :
    Equiv.Whole.GlueF4.libIntr?
        ((id, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string.ofString "malloc")))) args anns obs), md) =
      some (string.ofString "malloc") := by
  have h : string.ofString "malloc" = string% "malloc" := by decide +kernel
  rw [h]; rfl

/-! ## The setting of `ChainStmt` from `StrCtx` -/

/-- **`ChainSetting` from `StrCtx`**: `ws` from `CorrP`; `F` and `genv` are the table and globals of
the chosen entry `Classical.choose` of `∃ e, Entry6 p e` (`F6EntryF0.F0_spec`, table `F0 p`). The
entry exists by `EntryF6Ptr.entry6_of_F6p` (`EntryF6VEntry.vEntry6` at `@main`,
`EntryF6.entry_shape_F6`), and `FunTable` is `Entry6`'s `PinF4` projection. -/
theorem chainSetting_of_ctx {p : Equiv.Fragment.Prog} {m : Module} {f : FnId} {fn : Func}
    {l : List Event} {s1 : St} (hS : StrCtx p m f fn l s1) :
    ∃ (ws : List FnWit) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
      (genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue),
      ChainSetting p ws m F genv f fn l s1 := by
  have hp := hS.1
  have hc := hS.corr
  obtain ⟨⟨ws, hw⟩, -⟩ := id hc
  obtain ⟨df, _, _, _, hmain, _, hn, _, _, _, _, _, _, _, ⟨b0, hb0⟩, hcase⟩ :=
    Equiv.Whole.EntryF6.entry_shape_F6 p m hp hc
  have hargs : df_args df = [] ∨ (df_args df).length = 2 := by
    rcases hcase with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hex := Equiv.Whole.EntryF6Ptr.entry6_of_F6p Equiv.Whole.EntryF6VEntry.vEntry6 hp hc df b0
    hmain hn hb0 hargs
  obtain ⟨he, hF0⟩ := Equiv.Whole.F6EntryF0.F0_spec hex
  exact ⟨ws, _, _, hS, hw, he.2.2.2.2.2.2.1, _, he, hF0, rfl, rfl⟩

/-! ## The fields -/

section Fields
variable {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
  {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
  {genv : Vellvm.Syntax.RawIdMaps.rmap Vellvm.Semantics.DynamicValues.dvalue} {o : Orc}
  {sb : BlockId}

/-- **F4.alloca from the chain**: at a function frame, `FrameF6At` gives
`strPlace_alloca_of_mid_rq6`'s premises. -/
theorem strPlace_alloca_of_chainF6 {x : MCfg} (hC : ChainF6 p ws m F genv o sb x) :
    ∀ fr st t cw count al sd, x.1 = .exec (.fn fr) st →
      headInst m fr = some (.alloca t cw count al sd) →
      ∀ n, OpdVal o x.2 fr.env count (.int cw (.val n)) → n.toNat * t.allocSize < Mem.maxAlloc →
        PlaceAt x.2.mem (n.toNat * t.allocSize) (max (alignOr t al) 1) (o.int x.2.ticks.int) := by
  intro fr st t cw count al sd hx hi
  obtain ⟨x1, s⟩ := x
  simp only at hx
  subst hx
  obtain ⟨μ, xv, lk, ⟨hw, hp, hH, -, -, -⟩, hA⟩ := hC
  obtain ⟨⟨cv, cl, isp, -, hf, hpc, -, d, w, hH1, -, -, -, hM, -, hR⟩, -⟩ := hA
  obtain ⟨b, hb, hbi⟩ := headInst_someLV (hf ▸ hH1.1) hi
  exact strPlace_alloca_of_mid_rq6 hp hw hH hR hH1 hM hb (hpc ▸ hbi)

/-- **F4.malloc at the call site**: at a function frame related by `ChainF6` whose head calls the
declaration `malloc`, every size value `k` of the first operand places at `PlaceAt s.mem k.toNat 16`
at the tick after the next. -/
theorem strPlace_malloc_site_of_chainF6 {fr : FnFrame} {st : List CallFrame} {s : St}
    (hC : ChainF6 p ws m F genv o sb (.exec (.fn fr) st, s)) {c : Call} {d : DeclId} {dc : Decl}
    (hi : headInst m fr = some (.call c)) (hcal : c.callee = .external d)
    (hdc : m.decls[d]? = some dc) (hname : dc.name = "malloc") :
    ∀ (a : Arg) (k : BitVec 64), c.args.head? = some a → OpdVal o s fr.env a.val (.int 64 (.val k)) →
      PlaceAt s.mem k.toNat 16 (o.int (FVM.HasTicks.tick s .int + 1)) := by
  obtain ⟨μ, xv, lk, ⟨hw, hp, hH, -, -, -⟩, hA⟩ := hC
  obtain ⟨⟨cv, cl, isp, -, hf, hpc, -, dd, w, hH1, -, -, -, hM, -, hR⟩, -⟩ := hA
  obtain ⟨b, hb, hbi⟩ := headInst_someLV (hf ▸ hH1.1) hi
  -- Vellvm's head at the position is the related call
  obtain ⟨b', vb, sc0, pre, rest, isr, vst, hb', -, -, -, -, hins, hCR, -, -, -, -, -, -, -, -, -, -, -,
    hpos, -⟩ := id hM
  rw [hb] at hb'
  cases hb'
  obtain ⟨-, hcode, -, -⟩ := hpos xv rfl
  have hisr : isr[0]? = some (.call c) := by
    rw [hins, ← hpc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hbi
    exact hbi
  obtain ⟨isr', rfl⟩ : ∃ isr', isr = .call c :: isr' := by
    cases isr with
    | nil => simp at hisr
    | cons j isr' => simp at hisr; exact ⟨isr', by rw [hisr]⟩
  cases hCR with
  | @cons _ id ins md rest' _ _ hI _ _ =>
  cases hI with
  | op h => nomatch h
  | @call _ dt fe args anns obs _ _ hCall =>
  obtain ⟨sn, hfe, -, hCal, -⟩ := hCall
  rw [hcal] at hCal
  obtain ⟨dc', hdc', hsn⟩ := calleeRel_external hCal
  rw [hdc] at hdc'
  cases hdc'
  rw [hname] at hsn
  subst hsn hfe
  obtain ⟨b'', cc, isr'', hb'', -, hi'', -, -, hPl⟩ :=
    strPlace_malloc_of_mid6 hw hp hH hH1 hR hM hcode (libIntr_of_mallocCall _ _ _ _ _ _)
  rw [hb] at hb''
  cases hb''
  rw [hins, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi''
  simp only [List.getElem?_cons_zero, Option.some.injEq, Inst.call.injEq] at hi''
  subst hi''
  exact hPl

end Fields

/-! ## The link -/

/-- **The Vellvm half of the link** (`StrLinkVStmt`, F3 and F4 at every reached configuration),
from the chain invariant, F3 at acting environment frames, and the `malloc` call site.

Only `ChainAt`'s `.exec (.fn fr) st` arm (`FrameF6At`) and `ChainCtx` are read. At every other
configuration, including the run's end `.ret r []` (where `ChainF6` gives only `μ`, `x` and
`ChainCtx`, with no frame), `StrAcc.inst` and `StrPlace.alloca` are vacuous (their binders ask for
`x.1 = .exec (.fn fr) st`); `StrAcc.env` and `StrPlace.malloc` are read only at `.exec (.env e) st`,
from `hEnv` and from `hMal` with `ChainStmt` at the caller's function frame. `strLinkV_of_chain`
discharges `hEnv` from `ChainStmt` (`strAccEnv_of_chain`). -/
theorem strLinkV_of_chain_env (hCh : ChainStmt) (hEnv : StrAccEnvStmt) (hMal : MallocCallSiteStmt) :
    StrLinkVStmt := by
  intro p m f fn l s1 hS x hx
  obtain ⟨ws, F, genv, hSet⟩ := chainSetting_of_ctx hS
  have hC := hCh p ws m F genv f fn l s1 hSet x hx
  refine ⟨⟨strAcc_inst_of_chainF6 hC, ?_⟩, ⟨strPlace_alloca_of_chainF6 hC, ?_⟩⟩
  · exact hEnv p m f fn l s1 hS x hx
  · intro e st dc k hx1 hex hst hdc hname hk _ _
    obtain ⟨fr0, st0, s0, c, a, hr0, hi, hcal, ha, hv, htk, hocc⟩ :=
      hMal p m f fn l s1 hS x hx e st dc k hx1 hex hst hdc hname hk
    have hC0 := hCh p ws m F genv f fn l s1 hSet _ hr0
    have hPl := strPlace_malloc_site_of_chainF6 hC0 hi hcal hdc hname a k ha hv
    rw [htk]
    exact placeAt_congr_occupied hocc hPl

/-- **`StrAccCall` on the run, from `ChainStmt`**: `strAccCall_of_chainStmt`
at the `ChainSetting` that `chainSetting_of_ctx` gives from `StrCtx`. This is `StrAccEnvOfCallStmt`'s
premise. -/
theorem strAccCall_onReach (hCh : ChainStmt) : OnReach fun _ m o sb x => StrAccCall m o sb x := by
  intro p m f fn l s1 hS x hx
  obtain ⟨ws, F, genv, hSet⟩ := chainSetting_of_ctx hS
  exact strAccCall_of_chainStmt hCh hSet hx

/-- **F3.env from the chain invariant**: `strAccEnv_of_call` (`ArgvStrAccEnvCall`) at
`strAccCall_onReach`. -/
theorem strAccEnv_of_chain (hCh : ChainStmt) : StrAccEnvStmt :=
  strAccEnv_of_call (strAccCall_onReach hCh)

/-- **The Vellvm half of the link** (`StrLinkVStmt`) from the chain invariant and the `malloc` call
site: `strLinkV_of_chain_env` with F3.env from `strAccEnv_of_chain`. -/
theorem strLinkV_of_chain (hCh : ChainStmt) (hMal : MallocCallSiteStmt) : StrLinkVStmt :=
  strLinkV_of_chain_env hCh (strAccEnv_of_chain hCh) hMal

end Equiv.Whole.ArgvStrEq

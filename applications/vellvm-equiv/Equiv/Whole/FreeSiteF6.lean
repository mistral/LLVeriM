import Equiv.Whole.WalkLibF6
import Equiv.Whole.HeapF6Sites
import Equiv.Whole.InF5Facts
import Equiv.Whole.FreeNoopF6
import Equiv.Whole.FreeUbF6
import Equiv.Whole.FreeGlobF6
import Equiv.Whole.FreeZeroProvF6
import Equiv.Whole.PtrOpStepF6
import Equiv.Whole.LogClosedAt

/-!
# F6's `free` site, one lemma per operand arm

At F6, `free`'s argument is any `ptr` operand. `FragmentF4.heapShapeD`/`freeShapeD` allow it, and
F6 keeps `FragX.freeOk` (a `malloc` root local) only when some definition is `nofree`. So
`OtherIntrF6.libStep6_heap`'s `free` case cannot assume `FreeSim4.freeCallOk` (one local argument).
The premise `FreeSite6` is false at `free(null)`. This file dispatches on the operand. Each arm is a
site lemma that concludes `WalkLibF6.CodeSim6L 0 (LibSide6 … "free" μ s)`. Here `e` is the operand
(`freeOpd6?`):

- **null**: `FreeNullArg l e` means `null`, `zeroinitializer`, or a local holding a pointer at
  address `0` that no allocation owns. Both sides are a no-op. Lemma: `freeNull_sim6`, using
  `FreeNoopF6.freeNullCallE_sim6`.
- **undef**: `atomVal l ptr e = poison`: the literal `undef`/`poison`, or a local holding `poison`.
  Both sides are UB. Lemma: `freeUndef_sim6` (`FreeUbF6.freeCall_ub6`).
- **glob**: not a local, not null, not poison: `@g` (`ConstRel.global`/`.func`/`.decl`).
  `InstRel`'s `OpdRel` at `ptr` rules out every other operand. `@g` is not a live heap start, so
  `GlueF4.BadFree` (excluded by `¬ Bad6`), or UB on both sides. Lemma: `freeGlob_sim6`.
- **zero-address**: a local holding `(0, some [aid])` (an allocation's provenance at address `0`).
  No-op: Vellvm frees nothing at address `0`; LLVM2Lean's `.val` pointer is at address `0` when
  `aid` is not argv's, so `freeChecked` frees nothing (D-0043's agreement); needs `hAS`. Lemma:
  `freeZeroProv_sim6` (`FreeZeroProvF6.freeZeroCall_sim6`, with `FreeZeroAddrF6`).
- **root**: a local, none of the above. `free` of a live `malloc` root; proved in
  `OtherIntrF6.libStep6_heap` (`FreeLocalF6.freeLocal_root6`, then `HeapF6Sites.freeCall_sim6`).

The five predicates cover every operand. `freeArm6_cases` is the classical split, and
`OtherIntrF6.libStep6_heap` applies it.

The null and undef arms are local site lemmas, with `HeapF6Sites.freeCall_sim6`'s binders. Their
shapes are the ones the corresponding lemmas already state, so each discharge is one line:
`freeNull_sim6` takes `FreeNoopF6.freeNullCallE_sim6`'s binders, and `freeUndef_sim6` takes
`FreeUbF6.freeCall_ub6`'s, with `freeCallOk6`/`freeOpd6?` for `freeCallOkE`/`freeOpd?` (same
bodies). The glob and zero-address arms need the run context (`Reach6`, `¬ Bad6` for `¬ BadFree`,
`RootsF4`, `ActsF6`, the program `p` for `FragX.freeOk`/`noNofreeDef`). So they are stated as
`FreeArm6 A`: `LibStep6`'s binders and premises at a `free` head whose operand satisfies `A`.

**Status:** proved (no `sorry`). The root arm is proved in `libStep6_heap`, `freeNull_sim6` is proved
(`FreeNoopF6.freeNullCallE_sim6`), `freeUndef_sim6` is proved (`FreeUbF6.freeCall_ub6`),
`freeGlob_sim6` is proved (from `FreeGlobF6.bad6_freeGlob`) and `freeZeroProv_sim6` is proved
(`FreeZeroProvF6.freeZeroCall_sim6`; it takes `hAS : PtrOpStepF6.ArgvSealedOpd p F`).
`freeCallOk6_parts`, `freeCallOk6_of_callOkD5` and `freeArm6_cases` are proved.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (RootsF4 maskSc)
open Equiv.Whole.RelF6 (MemF6 InvF6)
open Equiv.Whole.F6 (Reach6 Rq6 OracleFrom6 VStep6)
open Equiv.Whole.GlueF6Step (Bad6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.WalkOkF6 (LocalsLive6)
open Equiv.Whole.WalkLibF6 (CodeSim6L LibSide6)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeSiteF6

/-! ## The call's shape -/

/-- **The shape of an F6 `free` call**: `FreeSim4.freeCallOk` with any operand `e` in place of the
local, i.e. `call void @f(ptr e)`, `immarg` attributes only, no operand bundle, `notail` markers
only. The same body as `FreeUbF6.freeCallOkE`. -/
def freeCallOk6 : instr_id × instr dtyp → Bool
  | (IVoid _, INSTR_Call (.DTYPE_Base .DTYPE_Void, EXP_Ident (ID_Global (Name _)))
      [((.DTYPE_Base .DTYPE_Pointer, _), pa)] anns obs) =>
      pa.all Equiv.Corr.memIntrAttrOk && obs.isEmpty && anns.all Equiv.Corr.memIntrAnnOk
  | _ => false

theorem freeCallOk6_parts {id : instr_id} {ins : instr dtyp} (h : freeCallOk6 (id, ins) = true) :
    ∃ n fname e anns pa, id = .IVoid n ∧
      ins = INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns [] ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true := by
  unfold freeCallOk6 at h
  split at h
  · rename_i n fname e pa anns obs heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hpa, rfl⟩, han⟩ := h
    exact ⟨n, fname, e, anns, pa, rfl, rfl, han, hpa⟩
  · cases h

/-- The operand of a one-argument call. The same body as `FreeUbF6.freeOpd?`. -/
def freeOpd6? : instr dtyp → Option (exp dtyp)
  | INSTR_Call _ [((_, e), _)] _ _ => some e
  | _ => none

/-- **An F5/F6 `free` call is `freeCallOk6`**: `callOkD5`'s bundles and annotations with
`freeShapeD`'s shape (`InF5Facts.freeCallOk_of_callOkD5` without the local-argument premise). -/
theorem freeCallOk6_of_callOkD5 {names libs : List function_id} {gl ha id} {ins : instr dtyp}
    (hc : Equiv.Corr.callOkD5 names libs gl ha id ins = true)
    (hi : Equiv.Sim.HeapCallDec.callIntr? ins = some (string.ofString "free"))
    (hs : Equiv.Sim.HeapCallDecF4.freeShapeD (id, ins) = true) :
    freeCallOk6 (id, ins) = true := by
  obtain ⟨t, args, anns, obs, rfl, -⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hi
  have hp := Equiv.Whole.InF5Facts.callOkD5_parts hc
  have hobs := hp.obsEmpty
  have hanns := hp.annsOk
  unfold Equiv.Sim.HeapCallDecF4.freeShapeD at hs
  split at hs
  · rename_i n pa e anns' obs' f' heq
    simp only [Prod.mk.injEq, instr.INSTR_Call.injEq] at heq
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := heq
    simp only [Equiv.Sim.HeapCallDecF4.plainCallD, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hs
    simp only [freeCallOk6, Bool.and_eq_true]
    exact ⟨⟨hs.1, hobs⟩, Equiv.Sim.HeapCallDecF4.anns_notail hanns hs.2⟩
  · cases hs

/-! ## The operand arms -/

/-- **The null arm's operand** (`free` is a no-op on both sides): the constant `null`, the constant
`zeroinitializer`, or a local whose value is a pointer at address `0` that is not an allocation's
(provenance `some []` or wildcard). The same body as `FreeNoopF6.FreeNullArg`. -/
def FreeNullArg (l : local_env) (e : exp dtyp) : Prop :=
  e = .EXP_Null ∨ e = .EXP_Zero_initializer ∨
    ∃ x addr pr, e = .EXP_Ident (.ID_Local x) ∧
      Maps.lookup x l = some (.DVALUE_Base (.DVALUE_Pointer (addr, pr))) ∧ addr.toInt = 0 ∧
      ∀ aid, pr ≠ some [aid]

/-- **The undef arm's operand** (UB on both sides): Vellvm's value of `e` at `ptr` is `poison`, i.e.
the literal `undef`/`poison` (`poison_of_dtyp ptr`) or a local holding `poison`. -/
def FreePoisonArg (l : local_env) (e : exp dtyp) : Prop :=
  atomVal l (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)

/-- **The zero-address arm's operand**: a local holding a pointer at address `0` whose provenance is
one allocation's (`some [aid]`), e.g. an out-of-bounds `getelementptr` result. `FreeNullArg`
excludes it (its clause `∀ aid, pr ≠ some [aid]`), `GlueF4.BadFree` asks `addr ≠ 0`, and
`FreeLocalF6.freeLocal_root6` needs `addr ≠ 0`. Both sides do nothing (`freeZeroProv_sim6`):
Vellvm's `free` at address `0` is a no-op, and LLVM2Lean's `Libc.freeChecked` first applies
`deallocArg`, which maps a `.val` pointer whose `addrF` is `0` to `Ptr.null`, so `Mem.free` frees
nothing. This is D-0043's agreement (resolved since v0.2.0, `Equiv/Differences/Vellvm/D0043.lean`). -/
def FreeZeroProvArg (l : local_env) (e : exp dtyp) : Prop :=
  ∃ y addr aid, e = .EXP_Ident (.ID_Local y) ∧
    Maps.lookup y l = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) ∧ addr.toInt = 0

/-- **The root arm's operand**: a local that is not a null argument, not poison and not a
zero-address pointer with an allocation's provenance. -/
def FreeRootArg (l : local_env) (e : exp dtyp) : Prop :=
  (∃ y, e = .EXP_Ident (.ID_Local y)) ∧ ¬ FreeNullArg l e ∧ ¬ FreePoisonArg l e ∧
    ¬ FreeZeroProvArg l e

/-- **The glob arm's operand**: not a local, not a null argument, not poison. At a related call
(`InstRel`'s `OpdRel` at `ptr`) this is a global name, `ConstRel.global`/`.func`/`.decl`. -/
def FreeGlobArg (l : local_env) (e : exp dtyp) : Prop :=
  (∀ y, e ≠ .EXP_Ident (.ID_Local y)) ∧ ¬ FreeNullArg l e ∧ ¬ FreePoisonArg l e

/-- **The five arms cover every operand** (classical). -/
theorem freeArm6_cases (l : local_env) (e : exp dtyp) :
    FreeNullArg l e ∨ FreePoisonArg l e ∨ FreeGlobArg l e ∨ FreeZeroProvArg l e ∨
      FreeRootArg l e := by
  by_cases hn : FreeNullArg l e
  · exact .inl hn
  by_cases hp : FreePoisonArg l e
  · exact .inr (.inl hp)
  by_cases hz : FreeZeroProvArg l e
  · exact .inr (.inr (.inr (.inl hz)))
  by_cases hy : ∃ y, e = .EXP_Ident (.ID_Local y)
  · exact .inr (.inr (.inr (.inr ⟨hy, hn, hp, hz⟩)))
  · exact .inr (.inr (.inl ⟨fun y h => hy ⟨y, h⟩, hn, hp⟩))

section Local
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **Arm null: `free(null)`, `free(zeroinitializer)`, `free` of a null-valued local** (no-op on
both sides). `HeapF6Sites.freeCall_sim6`'s binders, with the call's shape (`freeCallOk6_parts`'s
conclusion) and a `FreeNullArg` operand in place of `freeCallOk` and `FreeRoot`.
`FreeNoopF6.freeNullCallE_sim6` has this statement. -/
theorem freeNull_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {id : instr_id} {ins : instr dtyp}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hshape : ∃ n fname e anns pa, id = .IVoid n ∧
      ins = INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns [] ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true ∧
      FreeNullArg l e) :
    CodeSim6L 0 (LibSide6 ((id, ins), md) (string.ofString "free") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild Ad :=
  FreeNoopF6.freeNullCallE_sim6 cfg f fn lb o genv hE hI hlib hw hL hM hfr hplain hdc hrep ht hdecl hshape

/-- **Arm undef: `free` of a poison-valued operand** (UB on both sides): the literal `undef`/`poison`
or a local holding `poison`. Any count `k` and side condition `Side`, through `CodeSim6L`'s UB
disjunct. `FreeUbF6.freeCall_ub6` has this statement. -/
theorem freeUndef_sim6 {k : Nat} {Side : MemMap → local_env → Env → VState → St → Prop}
    {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {ex : Option local_id} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hok : freeCallOk6 (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hpois : ∃ e, freeOpd6? ins = some e ∧
      atomVal l (some (.DTYPE_Base .DTYPE_Pointer)) e = some (DVALUE_Base DVALUE_Poison)) :
    CodeSim6L k Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((id, ins), md)] [.call c] wild Ad := by
  have hokE : FreeUbF6.freeCallOkE (id, ins) = true := by
    obtain ⟨n, fname, e, anns, pa, rfl, rfl, han, hpa⟩ := freeCallOk6_parts hok
    simp [FreeUbF6.freeCallOkE, han, hpa]
  obtain ⟨e, he, hpv⟩ := hpois
  have he' : FreeUbF6.freeOpd? ins = some e := by
    rw [← he]; unfold FreeUbF6.freeOpd? freeOpd6?; rfl
  exact FreeUbF6.freeCall_ub6 cfg f fn lb o genv hE hI hlib hw hdc hokE hdecl ⟨e, he', hpv⟩

end Local

/-! ## The arms that need the run context -/

/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`**: `GepFactsF6.localsLive6_of_liveF6W`, at any `wild`
(one proof, kept under this name for its callers). -/
theorem localsLive6_of_liveF6W {wild : Bool} {μ : MemMap} {ex : Option local_id} {x : VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) :
    LocalsLive6 μ mem ex (locals x.st) ρ wild :=
  Equiv.Whole.GepFactsF6.localsLive6_of_liveF6W h

section Arm
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **A `free` arm over the run context**: `WalkLibF6.LibStep6`'s binders and premises at a
`free` head (`n = "free"`) of shape `freeCallOk6` whose operand `e` satisfies `A (locals st) e`,
concluding `LibStep6`'s `CodeSim6L` at count `0`. The oracle premise is at the request map `Rq`
(default `Rq6`); the arms never read it. `0` is `(Rq x).length` when `Rq x = []`, which the class
lemma gets from `Rq6` (`[]` at a non-`malloc` head) or `F6.RqStd Rq` (`OtherIntrF6.freeHeadArm6Rq`). The
glob and zero-address arms are stated this way, because they read `Reach6`/`¬ Bad6`
(`¬ GlueF4.BadFree`), `RootsF4`, `ActsF6` (`NofreeDefs`) and `p` (`FragX.freeOk`, `noNofreeDef`). -/
def FreeArm6 (A : local_env → exp dtyp → Prop) (wild : Bool := false)
    (Rq : VPos → List Equiv.Whole.F6.Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → ¬ Bx x →
    ∀ {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
      {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
      {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst},
    cl.fn.blocks[lb]? = some b → Equiv.Whole.Scope.vblockOf w d lb = some vb →
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) →
    vb.blk_code = pre ++ ((id, ins), md) :: c → b.insts = isp ++ iL :: isr →
    InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL →
    WildPairsF6.EnvRel6 wild μ.ι
      (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ →
    Equiv.Whole.RelF1.FramesV genv cv.s0 st → Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s →
    MemF6 μ st.1 s.mem wild Ad → GlobalsLive4 μ m genv s →
    s.addrs.globals = cl.s0.addrs.globals → μ.pad = Equiv.Ops.MemInvInitF4.padF4 m →
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild →
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s → Equiv.Whole.RelF6.ActsF6 m s →
    Equiv.Whole.RelF4.LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) →
    GlueF4.MemInLogG (Equiv.Corr.lower p) x →
    GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem →
    OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int) →
    x.st = st → x.top.code = ((id, ins), md) :: c →
    GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") →
    freeCallOk6 (id, ins) = true → (∃ e, freeOpd6? ins = some e ∧ A (locals st) e) →
    (haveI : Who := Who.main;
      CodeSim6L 0 (LibSide6 ((id, ins), md) (string.ofString "free") μ s)
        {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] wild Ad)

/-- **A `free` head is not a `malloc` head** (`GlueF4.headMalloc x = none`): `libIntr? = "free"`
makes the callee's `intrinsic_exp` `"free"`, so `isMallocExp` is `false`. This is where an excuse
`Bx` that agrees with `Bad6` off `malloc` heads (`hBx`) gives `¬ Bad6`. -/
theorem headMalloc_of_free {x : VPos} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd}
    {c : code dtyp} (hcode : x.top.code = ((id, ins), md) :: c)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free")) :
    GlueF4.headMalloc x = none := by
  unfold GlueF4.headMalloc
  rw [hcode]
  split
  · rename_i heq
    simp only [List.cons.injEq, Prod.mk.injEq] at heq
    obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := heq
    simp only [GlueF4.libIntr?] at hli
    simp only [GlueF4.isMallocExp, hli]
    have : string.eqb (string.ofString "free") (string.ofString "malloc") = false := by decide +kernel
    simp [this]
  · rfl

/-- **Arm glob: `free(@g)`**. The operand is not a
local, not null and not poison. Under `InstRel`'s `OpdRel` at `ptr` it is a global name
(`ConstRel.global`/`.func`/`.decl`, whose address is not a live heap start, so `GlueF4.BadFree`,
which `¬ Bad6` excludes, or UB on both sides). Every other operand form is refuted by `OpdRel`. -/
theorem freeGlob_sim6Bx (hc : Equiv.Corr.CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p) {wild : Bool}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {Bx : VPos → Prop}
    (hBx : ∀ x, GlueF4.headMalloc x = none → ¬ Bx x → ¬ Bad6 (Equiv.Corr.lower p) F x) :
    FreeArm6 p ws m F genv o FreeGlobArg wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH _ _ hGLog _ _ hBx0 lb b vb sc0 pre c isp isr st ρ s id ins md iL _ hvb _ hcode0
    _ hI _ hFV _ hMF hGL _ _ _ _ _ _ _ _ _ hst hcode hli hok hA
  have hB := hBx x (headMalloc_of_free hcode hli) hBx0
  obtain ⟨e, he, hnl, hnn, hnp⟩ := hA
  obtain ⟨n, fname, e', anns, pa, rfl, rfl, -, -⟩ := freeCallOk6_parts hok
  simp only [freeOpd6?, Option.some.injEq] at he
  subst e'
  cases hI with
  | @call _ _ _ _ _ _ _ c hCR =>
  obtain ⟨a0, as, ha⟩ : ∃ a0 as, c.args = a0 :: as := by
    cases h : c.args with
    | nil => have := hCR.args; rw [h] at this; cases this
    | cons a0 as => exact ⟨a0, as, rfl⟩
  have hAR := hCR.args
  rw [ha] at hAR
  obtain ⟨hO⟩ : Nonempty (Equiv.Corr.OpdRel m (sc0 ++ Equiv.Corr.codeSlots pre)
      (.DTYPE_Base .DTYPE_Pointer) e a0.val) := by
    cases hAR with
    | cons _ _ _ ho _ => exact ⟨ho⟩
  generalize a0.val = av at hO
  -- the operand names only globals of the program (`callOkD5`'s `atomD5`), so not `.func`/`.decl`
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hH.2.1
  have hmem := (Equiv.Whole.Scope.vblockOf_mem hvb).1
  have hci : ((IVoid n, INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
      [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md) ∈ vb.blk_code := by
    rw [hcode0]; simp
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hmem hci ⟨_, _, _, _, rfl⟩
  have hat : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true := by
    have h := List.all_eq_true.1 (Equiv.Whole.InF5Facts.callOkD5_parts hcall).argsOk _
      (List.mem_singleton_self _)
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
    exact h.1.2
  cases hO with
  | loc => exact absurd rfl (hnl _)
  | const hK =>
    cases hK with
    | undef ht =>
      cases ht
      exact absurd (by simp [FreePoisonArg, atomVal, poison_of_dtyp, dtyp_is_empty]) hnp
    | poison ht =>
      cases ht
      exact absurd (by simp [FreePoisonArg, atomVal, poison_of_dtyp, dtyp_is_empty]) hnp
    | zero => exact absurd (.inr (.inl rfl)) hnn
    | null => exact absurd (.inl rfl) hnn
    | func hf hn =>
      obtain ⟨g, hg⟩ := Equiv.Sim.TermF4Edge.globalOpd_of_mem hC
        (by simpa [Equiv.Corr.atomD5] using hat) rfl _ (.func hf hn)
      cases hg
    | decl hd hn hi =>
      obtain ⟨g, hg⟩ := Equiv.Sim.TermF4Edge.globalOpd_of_mem hC
        (by simpa [Equiv.Corr.atomD5] using hat) rfl _ (.decl hd hn hi)
      cases hg
    | global hg hn =>
      subst hst
      exact (hB (Equiv.Whole.FreeGlobF6.bad6_freeGlob hC hGLog.1 hFV.2.1 hGL hMF hcode hli rfl hg
        hn)).elim

/-- **The zero-address arm's exemption obligation** (`freeZeroProv_sim6E`'s `hZ`): at a reachable
`free` head `x` that `Bx` does not excuse, whose operand is a local `y` holding a pointer at address
`0` with one allocation's provenance `aid`, `aid` is outside the exemption `E` of the address
relation (`RelF6.AdCarry`'s `E`). At the default `E = ArgvAid` it is `freeZeroOk_of_sealed` (`hAS`);
on the relocation route `E = ArgvAid ∨ R`, and the `R` half is the relocation side's
(`freeZeroOk_AA`). `¬ Bx x` is a premise only. The guard `AALogClosed.LogClosedAt (lower p) x` is a
premise too: `freeZeroProv_sim6E` supplies it from the arm's `LocalsInLogG`/`MemInLogG` at the same
`x` (`AALogClosed.logClosedAt_of`), and `freeZeroOk_of_sealed` ignores it. -/
def FreeZeroOk (E : N → Prop) (Bx : VPos → Prop) : Prop :=
  ∀ (x : VPos) (t : dtyp) (y : local_id) (addr : Z) (aid : N), Reach6 p F x →
    Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x → ¬ Bx x →
    GlueF4.headFree x = some (t, .EXP_Ident (.ID_Local y)) →
    Maps.lookup y (locals x.st) = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) →
    addr.toInt = 0 → ¬ E aid

/-- **`FreeZeroOk` at the default exemption** (`ArgvAid`), for every `Bx`: `hAS`
(`PtrOpStepF6.ArgvSealedOpd`) at the `free` call's one operand, as in F6a's `freeZeroProv_sim6`. -/
theorem freeZeroOk_of_sealed (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) (Bx : VPos → Prop) :
    FreeZeroOk p F Equiv.Whole.RelF6.ArgvAid Bx := by
  intro x t y addr aid hR _ _ hhf hly _
  unfold GlueF4.headFree at hhf
  split at hhf
  · rename_i id0 dt0 f0 t0 e0 pa0 anns0 obs0 md0 c0 hcode
    split at hhf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hhf
      obtain ⟨rfl, rfl⟩ := hhf
      have hv : Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st)
          (some t0) (.EXP_Ident (.ID_Local y)) =
          some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) := by
        simp [Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
          atomVal, hly]
      exact Equiv.Whole.PtrOpStepF6.notArgvVal_of_sealed hAS hR hcode
        (op := (t0, .EXP_Ident (.ID_Local y)))
        (by simp [Equiv.Corr.instrOpdsD]) hv _ aid rfl rfl
    · cases hhf
  · cases hhf

/-- **Arm glob at `Bad6`** (`freeGlob_sim6Bx` at the default excuse). -/
theorem freeGlob_sim6 (hc : Equiv.Corr.CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p) {wild : Bool}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} :
    FreeArm6 p ws m F genv o FreeGlobArg wild (Rq := Rq) (Ad := Ad) :=
  freeGlob_sim6Bx p ws m F genv o hc hC hp hrun fun _ _ h => h

/-- **Arm zero-address: `free` of a local holding `(0, some [aid])`**. A no-op on both sides
(D-0043's agreement): Vellvm's `handle_free` at address `0` ignores the provenance, and LLVM2Lean's
`.val` pointer has address `0` by `MemF6.addr` (`AddrAgreeNoArgv`), so `Libc.freeChecked` frees
nothing (`FreeZeroProvF6.freeZeroCall_sim6`). `AddrAgreeNoArgv` needs the freed allocation not to be
`argv`'s; `hAS` (`PtrOpStepF6.ArgvSealedOpd`) gives it at the operand, as for
`storeStep6`/`ptrOpStep6`. Its discharge is the caller's (`stepParts6_of_F6a`, by
`GlueF6Argv.argvSealedOpd_of_F6`, a wrapper of `ArgvSealedF6.argvSealed_opd`), not the headline's. -/
theorem freeZeroProv_sim6E (hc : Equiv.Corr.CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p) {wild : Bool}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {E : N → Prop} {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {Bx : VPos → Prop} (hZ : FreeZeroOk p F E Bx) :
    FreeArm6 p ws m F genv o FreeZeroProvArg wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH _ _ _ _ hR hBx0 lb b vb sc0 pre c isp isr st ρ s id ins md iL hb hvb _ hcode0
    hins hI hE _ hFL hMF _ _ _ hinv _ hAc hLG hMIL _ _ hst hcode hli hok hA
  letI : Who := Who.main
  obtain ⟨e, he, y, addr, aid, rfl, hly, h0⟩ := hA
  obtain ⟨n, fname, e', anns, pa, rfl, rfl, han, hpaI⟩ := freeCallOk6_parts hok
  simp only [freeOpd6?, Option.some.injEq] at he
  subst e'
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcode0
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hnm : ∀ z ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
      Equiv.Corr.instrMentionsD z (INSTR_Call (.DTYPE_Base .DTYPE_Void,
        .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local y)), pa)] anns []) = false := by
    intro z hz
    have h0' := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hz hbm
    simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0'
    have := h0'.1.2 _ him
    simpa using this
  have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h) hI
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases hI with
    | call => exact ⟨_, rfl⟩
  -- the declarations
  have hdo : ∀ vd ∈ (Equiv.Corr.lower p).m_declarations, Equiv.Corr.declOkD vd = true :=
    fun vd hvd => List.all_eq_true.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp) vd hvd
  obtain ⟨hdc, -⟩ := FreeZeroProvF6.heapDecl_of_declOk6 hC hdo
  have hdeclF := FreeZeroProvF6.heapDeclFree_of_declOk6 hC hdo
  have hthr := (FreeZeroProvF6.heapEnv_of_declOk6 hC hdo).2
  -- the freed allocation is outside the exemption `E` (`hZ` at the head)
  have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
    Equiv.Whole.AALogClosed.logClosedAt_of hcode
      (fun _ hy => Equiv.Corr.instr_not_mentions_argv
        (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him) hLG hMIL
  have hna : ¬ E aid := hZ x _ y addr aid hR hLC hBx0
    (Equiv.Whole.FreeGlobF6.headFree_of_free hcode hli rfl) (by rw [hst]; exact hly) h0
  have hL0 := localsLive6_of_liveF6W hinv.1
  rw [hst] at hL0
  have hfr : s.mem.frames ≠ [] := by
    obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
  exact FreeZeroProvF6.freeZeroCall_sim6 {} cl.f cl.fn lb o genv hE n fname _ pa anns hIm han hpaI
    hli hw hL0 hMF hfr hAc.1.1 hdc (Equiv.Sim.HeapEnvF4.replaces_free m) hthr hdeclF
    ⟨y, addr, aid, rfl, hly, h0, hna⟩

/-- **Arm zero-address at the default address relation** (`freeZeroProv_sim6E` at
`AddrAgreeNoArgv`, `E = ArgvAid`, `Bx = Bad6`, with `hZ` from `hAS` by `freeZeroOk_of_sealed`). The
F6a statement. -/
theorem freeZeroProv_sim6 (hc : Equiv.Corr.CorrP p m) (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hAS : Equiv.Whole.PtrOpStepF6.ArgvSealedOpd p F) {wild : Bool}
    {Rq : VPos → List Equiv.Whole.F6.Req6} :
    FreeArm6 p ws m F genv o FreeZeroProvArg wild (Rq := Rq) :=
  freeZeroProv_sim6E p ws m F genv o hc hC hp hrun (freeZeroOk_of_sealed p F hAS _)

end Arm

end Equiv.Whole.FreeSiteF6

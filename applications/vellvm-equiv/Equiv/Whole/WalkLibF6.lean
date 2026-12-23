import Equiv.Whole.WalkOkF6
import Equiv.Sim.NoFrag4Sites
import Equiv.Whole.WalkLibF4
import Equiv.Corr.FactsF6
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Whole.RelF6Examples

/-!
# Library-intrinsic heads of F6's code step (statements)

`WalkOkF6.walkStep6On_of_sim` lifts a per-instruction simulation `CodeStep6 P` to `WalkStep6On P`
for classes without an intrinsic-call head (its `hPc : libIntr? i = none`). This file is the same
lift for the **intrinsic-call heads** (`GlueF4.libIntr? i = some n`: at F6 `malloc`, `free`,
`llvm.memcpy`/`memmove`/`memset`). Their step in F6's machine is `VStep6`'s `LibCallStep.intr`
alternative (not `VStep` with `NoLibHead`), and the log grows by `GlueF4.logAfterLib` (a `malloc`
block), so `walk_ok6` does not apply. The lift is stated once; `MemIntrStep6` and
`OtherIntrStep6` (malloc/free) both follow from it (`memIntrStep6_of_lib`,
`otherIntrStep6_of_lib`).

| here                  | F5 original                                     | change at F6                                  |
|-----------------------|-------------------------------------------------|-----------------------------------------------|
| `LibSide6`            | `walk_lib_ok5`'s `hsite`/`hmal` (`SiteFrag`, `MallocNewAt`) | `SiteFrag` without its `nofrag` clauses (F6 has no `nofrag`) and without its locals-leaf clause (`CodeOk6A`'s `CodeLeaf6`); plus "a new block is not `unnamed`" (F6's `UnnamedOk6`) |
| `CodeOk6L`/`CodeSim6L` | `walk_lib_ok5`'s `CodeOk4` (`AllocaNew4`)       | `WalkOkF6.CodeOk6A`/`CodeSim6A` with `CodeSim4.AllocaNew4` (a new `malloc` heap block) for `InstrF3.AllocaNew` (`alloca`s only) |
| `LibStep6 P`          | `walk_step5_lib'`'s site twins (`mallocCall_sim5X`, `freeCall_sim5X`, `memIntr_sim5X`) | `CodeSim6L` at count `(Rq6 x).length` and `LibSide6`, at a non-`Bad6` head of class `P` |
| `walk_lib_ok6`        | `WalkLibOkF5.walk_lib_ok5`                       | `CodeOk6L`/`LibSide6` to `Mid6` at the next position, one `VStep6` (`LibCallStep.intr`) |
| `walkStep6On_of_lib`  | `WalkLibF5.walk_step5_lib'`                      | `LibStep6 P` to `WalkStep6On P`               |

**What a class owner supplies.** `LibStep6 P` has `CodeStep6`'s binders and premises word for word,
except that the head is an intrinsic call (`libIntr? = some n`, with `n` bound) instead of
`libIntr? = none`; its conclusion is `CodeSim6L` (`CodeSim6A` whose allocation clause admits
`malloc`'s new heap block) with `LibSide6` in place of `StepSide6`. The per-instruction F6 steps fit
it: `MemIntrSim6.memcpySite_sim6` and its twins conclude `CodeSim6A 0 Side` for any `Side` given at
`(μ, l, ρ.push .unit, σ', s.setMem m')`, where `LibSide6` holds by `libSide6_same`, and
`CodeSim6A.toL` makes it `CodeSim6L`. `RelF6.malloc_step6` gives the map `μ.extend aid q.blk addr
nb`, from which `MallocNewAt` and the fresh-heap clause follow (and the unnamed clause, by
`RelF6Unnamed.unnamed_malloc_new`), and its new block is `AllocaNew4`'s
second disjunct (new in the step, `s.mem.blocks.size ≤ b`, and a `malloc` heap block after it).
`RelF6.free_step6` keeps `μ`.

**What the lift derives** (as `walk_lib_ok5` does, so it is not in `LibSide6`): that the call keeps
`argv`, the malloc argument's shape (from `InF6`), the next log (`logAfterLib`) with `LiveF6`,
`LocalsInLogG`/`MemInLogG` at it, and `RootsF4` after the call. `StepSide6`'s `allocaAnnD` clause has
no counterpart (an intrinsic call is not an `alloca`).

**Excused heads.** As in `walkStep6On_of_sim`: a `Bad6` head is `ExcusedV6`, so `LibStep6` receives
`¬ Bad6`. F5's two excused library cases, `BadFree` and the memory intrinsics' `ExcusedI4`
(`MallocBound`, `IntrAccess`), are `Bad4` clauses, so `¬ Bad6` rules them out at the head.

**Acts.** `LibStep6` hands its owner `MidBlockF6`'s `ActsF6 m s` (`ActsF4 s ∧ NofreeDefs m s`),
where `CodeStep6` passes only `ActsF4 s` (its `.1`): `free_step6`'s
`NofreeYoung` comes from `NofreeDefs` in a module without `nofree` definitions, and only intrinsic
heads free. This, with `n`, `libIntr? = some n` and `LibSide6`/`CodeSim6L`, is the whole difference
from `CodeStep6`'s premises. `CodeStep6`'s `UnnamedOk6` premise is not passed on: the lift keeps
`UnnamedOk6` itself, from `LibSide6`'s unnamed clause. The lift rebuilds `ActsF6` at the next position
(`actsF4_rec6` and `NofreeDefs.of_acts_eq`, since an intrinsic call keeps `acts`).

**Premises.** `WalkStepF6` and `WalkOkF6` are unchanged. `walkStep6On_of_lib` takes
`walkStep6On_of_sim`'s program premises, `hPc` (every head of `P` is an intrinsic call) and
`LibStep6 P`. Of the two `MemPtrsLive6` premises codesim's `walkStep6On_of_sim` takes, only
`hMPS : MemPtrsCode6 p F` is needed here. `StoreNoBVAt F x`
holds vacuously at an intrinsic-call head, because a `call` is not a `store`, so there is no `hSBR`.
`walk_lib_ok6` applies `hMPS` to its one `VStep6` (`LibCallStep.intr`) to keep `LiveF6`'s 7th
conjunct.

**Wild** (against `WalkStep6On … wild`). `CodeOk6L`,
`CodeSim6L` and `LibStep6` take `(wild : Bool := false)`, the form of the locals invariant at both
ends (`InvF6 … wild` in, `LocalsLive6 … wild` out), as `CodeStep6` does; at the default they use
this text. `walk_lib_ok6`, `walkStep6On_of_lib`, `memIntrStep6_of_lib` and
`otherIntrStep6_of_lib` are stated for every `wild`, with `MemPtrsCode6 p F wild`. At `wild := true`
a local may be a wildcard pointer (provenance `none`): `liveF6_lib` keeps it as `LeafProv6 true`'s
third case (`livePtr6_cases`), and `localsInLogG_lib6` takes the head (`hcode`) and `¬ F6.BadWild`
(from `RunHypF6`'s clause 4, `NoWildAccess`, at the reached head) to refute a wildcard
`memcpy`/`memmove` source, which would otherwise have no logged owner. No premise is added to `LibStep6`.

**`Ad`, `Bx`**. `walk_lib_ok6`, `walkStep6On_of_lib`,
`memIntrStep6_of_lib`, `otherIntrStep6_of_lib` and their `MemF6`-taking helpers are stated for every
address agreement `Ad` and excuse predicate `Bx` (by name, after `Rq`). No helper reads `MemF6`'s
`addr` field, so none takes an `AdCarry` class. The excuse is `⟨x, .refl x, hS, hB⟩` at `hB : Bx x`.

Status: proved (no `sorry`); axioms `propext`, `Classical.choice`, `Quot.sound`. The
`LocalsInLogG`/`MemInLogG` step is `WalkLibLocalsF6.localsInLogG_lib6'`. Rule 6 is in section
`Examples`.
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
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG maskSc)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (ExcusedV6 Bad6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6)
open Equiv.Whole.WalkStepF6
open Equiv.Whole.WalkOkF6 (CodeOk6A CodeSim6A)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLibF6

/-! ## What a library call adds to an ok step -/

/-- **The per-call facts of an ok intrinsic step** that the lift cannot derive generically
(`walk_lib_ok5`'s `hsite`/`hmal`, without `SiteFrag`'s `nofrag` and locals-leaf clauses), at the
head `i`, an intrinsic call of `n`, from `μ` and LLVM2Lean's `s`:
* LLVM2Lean's address table is unchanged (`SiteFrag`'s second clause);
* a `malloc` adds exactly its result's heap block (`NoFrag4Sites.MallocNewAt`); any other intrinsic
  keeps the map;
* a newly mapped heap block is visible, aligned and large enough (`SiteFrag`'s fifth clause, for
  `BlockSane4` and `HeapLogged`);
* a newly mapped block is not `unnamed` (for `MidBlockF6`'s `UnnamedOk6`:
  `RelF6Unnamed.unnamed_malloc_new` at `malloc`, whose `p ≠ null` premise holds on the branch
  where `Mem.malloc` returns a non-null pointer, the only one that maps a new aid (a null result keeps
  `μ`). Vacuous when the map is kept). -/
def LibSide6 (i : Equiv.Whole.RunHypF3.VInstrT) (n : string) (μ : MemMap) (s : St)
    (μ' : MemMap) (l' : local_env) (_ρ' : Env) (_σ' : VState) (s' : St) : Prop :=
  s'.addrs = s.addrs ∧
  ((n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt i.1 μ μ' l' s') ∧
    (n ≠ string.ofString "malloc" → μ' = μ)) ∧
  (∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
    s'.mem.meta? b = some k → k.kind = .heap fam →
    k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size) ∧
  (∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
    s'.mem.unnamedAt b = false)

/-- **A call that keeps the map and the address table meets `LibSide6`** (`free`, `llvm.mem*`:
`MemIntrSim6`'s `s.setMem m'`). -/
theorem libSide6_same {i : Equiv.Whole.RunHypF3.VInstrT} {n : string} {μ : MemMap} {s s' : St}
    {l' : local_env} {ρ' : Env} {σ' : VState} (hn : n ≠ string.ofString "malloc")
    (ha : s'.addrs = s.addrs) : LibSide6 i n μ s μ l' ρ' σ' s' :=
  ⟨ha, ⟨fun h => absurd h hn, fun _ => rfl⟩,
    fun _ _ _ _ _ h0 h1 => absurd (h0.symm.trans h1) (by simp),
    fun _ _ _ h0 h1 => absurd (h0.symm.trans h1) (by simp)⟩

/-! ## An ok step that may allocate a heap block

`WalkOkF6.CodeOk6A`'s fifth conjunct is `InstrF3.AllocaNew`: every allocation `μ'` maps and `μ` does
not is an `alloca` of the code. A `malloc` call maps a fresh heap allocation, so it never meets it.
`CodeOk6L` is `CodeOk6A` with that conjunct replaced by F4's `CodeSim4.AllocaNew4` (an `alloca`'s,
or a block new in this step, `s.mem.blocks.size ≤ b`, whose record after the step is a `malloc` heap
block), as `walk_lib_ok5`'s `CodeOk4`. Every other conjunct is `CodeOk6A`'s, in the same order,
except that the block-step clause is restricted to `DeclCallOk` callees, as in `CodeOk4` (a `malloc`
or `free` head is a declaration call that `stepI .call` runs through `call`). A `CodeSim6A` proof
(no new heap block: `free`, `llvm.mem*`) gives `CodeSim6L` (`CodeSim6A.toL`). -/

section Block
variable [Who]

/-- **An ok F6 code step at a library call**: `WalkOkF6.CodeOk6A` with `CodeSim4.AllocaNew4 μ μ'
s.mem s'.mem` (the memory before and after) for `InstrF3.AllocaNew μ μ' s'.mem`. -/
def CodeOk6L (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) (wild : Bool := false)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  μ.Le μ' ∧
  WildPairsF6.EnvRel6 wild μ'.ι (sc ++ Equiv.Corr.codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
  MemF6 μ' σ' s'.mem wild Ad ∧ Equiv.Whole.WalkOkF6.LocalsLive6 μ' s'.mem ex l' ρ' wild ∧
  Equiv.Sim.CodeSim4.AllocaNew4 μ μ' s.mem s'.mem pre l' ∧ Equiv.Sim.InstrF3.AllocaFresh μ pre l' ∧
  GlueF6Step.CodeKeep6 s.mem s'.mem pre l l' ∧ Equiv.Sim.InstrF3.VFrameStep σ σ' ∧
  Equiv.Sim.InstrF3.LFrameStep s s' ∧
  (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
    st.1 = σ → locals st = l → globals st = genv →
    TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals (σ', st.2) l'))) ∧
  (∀ (call : LLVM2Lean.IR.CallTarget → M Ret), Equiv.Sim.CodeSim4.DeclCallOk m o call →
    ∀ (t : LLVM2Lean.IR.Term) (rest : List Inst),
    (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') ∧
  Equiv.Whole.WalkOkF6.CodeLeaf6 m μ μ' s s' ex l l'

/-- **F6's per-instruction simulation at a library call**: `WalkOkF6.CodeSim6A` with `CodeOk6L` for
`CodeOk6A`; the UB alternative is `CodeSim6A`'s, with the block-step clause restricted to
`DeclCallOk` callees, as in `CodeOk4`. -/
def CodeSim6L (k : Nat) (Side : MemMap → local_env → Env → VState → St → Prop) (cfg : SemCfg) (m : Module) (f : FnId)
    (fn : Func) (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) (wild : Bool := false)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' wild Ad ∧
    FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + k ∧ Side μ' l' ρ' σ' s') ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r →
      ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : LLVM2Lean.IR.CallTarget → M Ret), Equiv.Sim.CodeSim4.DeclCallOk m o call →
      ∀ (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
        .ret [] (.error (.ub why), s'))

/-- **`CodeOk6A` is `CodeOk6L`** (`CodeSim4.AllocaNew4.of3`). -/
theorem CodeOk6A.toL {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    {pre : code dtyp} {isp : List Inst} {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState}
    {s' : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (h : CodeOk6A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' wild Ad) :
    CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' wild Ad :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  ⟨h1, h2, h3, h4, Equiv.Sim.CodeSim4.AllocaNew4.of3 h5, h6, h7, h8, h9, h10,
    fun call _ => h11 call, h12⟩

/-- **`CodeSim6A` is `CodeSim6L`**: how a class owner whose step maps no new heap block (`free`,
`llvm.mem*`) supplies `LibStep6`. -/
theorem CodeSim6A.toL {k : Nat} {Side : MemMap → local_env → Env → VState → St → Prop}
    {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {μ : MemMap} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    {pre : code dtyp} {isp : List Inst} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (h : CodeSim6A k Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp wild Ad) :
    CodeSim6L k Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp wild Ad := by
  rcases h with ⟨μ', l', ρ', σ', s', hok, htk, hS⟩ | hub
  · exact .inl ⟨μ', l', ρ', σ', s', CodeOk6A.toL hok, htk, hS⟩
  · obtain ⟨msg, why, s', hV, hL⟩ := hub
    exact .inr ⟨msg, why, s', hV, fun call _ => hL call⟩

end Block

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The per-instruction simulation at the intrinsic-call heads of class `P`**
(`WalkOkF6.CodeStep6` at a library head): at a `Mid6` position `x` that is reachable and not
`Bad6`, whose head `((id, ins), md)` is a call of Vellvm's intrinsic `n`, satisfies `P` and is related
to LLVM2Lean's `iL`, the one-instruction code step is `CodeSim6L` (a `malloc` adds a heap block) with the count
`(Rq6 x).length` (`malloc`: its two reads; `free`, `llvm.mem*`: none) and `LibSide6`. The binders and premises are `CodeStep6`'s, with `libIntr? = some n` for
`libIntr? = none`. `wild` (default `false`) is `CodeStep6`'s: the form of `InvF6` in and of
`CodeSim6L`'s `LocalsLive6` out.

Deliberate differences from `CodeStep6`, and nothing else: the bound `{n}`; `libIntr? = some n`;
`CodeSim6L`/`LibSide6` for `CodeSim6A`/`StepSide6`; `ActsF6 m s` for `ActsF4 s` (`free`'s
`NofreeYoung` reads `NofreeDefs`); and no `UnnamedOk6` premise (the lift keeps `UnnamedOk6` from
`Mid6` with `LibSide6`'s unnamed clause, so omitting it only strengthens the owner's obligation). -/
def LibStep6 (P : Equiv.Whole.RunHypF3.VInstrT → Prop) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → ¬ Bx x →
    ∀ {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
      {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
      {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst} {n : string},
    cl.fn.blocks[lb]? = some b → Equiv.Whole.Scope.vblockOf w d lb = some vb →
    w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) →
    vb.blk_code = pre ++ ((id, ins), md) :: c → b.insts = isp ++ iL :: isr →
    InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL →
    WildPairsF6.EnvRel6 wild μ.ι (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ →
    Equiv.Whole.RelF1.FramesV genv cv.s0 st → Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s →
    MemF6 μ st.1 s.mem wild Ad → GlobalsLive4 μ m genv s →
    s.addrs.globals = cl.s0.addrs.globals → μ.pad = Equiv.Ops.MemInvInitF4.padF4 m →
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild →
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s → Equiv.Whole.RelF6.ActsF6 m s →
    LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) →
    GlueF4.MemInLogG (Equiv.Corr.lower p) x →
    GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem →
    OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int) →
    x.st = st → x.top.code = ((id, ins), md) :: c →
    Equiv.Whole.RelF4.isUCall ((id, ins), md) = false → GlueF4.libIntr? ((id, ins), md) = some n →
    P ((id, ins), md) →
    (haveI : Who := Who.main;
      CodeSim6L (Rq x).length (LibSide6 ((id, ins), md) n μ s)
        {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] wild Ad)

/-- `LibStep6` is monotone in the class. -/
theorem LibStep6.mono {wild : Bool} {Rq : VPos → List Req6} {P P' : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPP : ∀ i, P i → P' i) (h : LibStep6 p ws m F genv o P' wild (Rq := Rq)) :
    LibStep6 p ws m F genv o P wild (Rq := Rq) := by
  intro _ _ _ _ _ _ hH hS hG hGL hLib hR hB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hb hvb hsc hcV hins hI hE hFV hFL hMF hGLv hAd hPd hinv hRt hAc hLG hMLG hCG hT hst hc hnc hli hP
  exact h hH hS hG hGL hLib hR hB hb hvb hsc hcV hins hI hE hFV hFL hMF hGLv hAd hPd hinv hRt hAc hLG
    hMLG hCG hT hst hc hnc hli (hPP _ hP)

end Steps

/-! ## The walk lemmas of an intrinsic step at F6

`WalkLibF4`/`WalkLibOkF5`'s helpers for `walk_lib_ok6`, with `MemF6`, `LiveF6` and `RecKeep6` for
`MemF3`, `LiveF4` and `RecKeep4`. -/

section LibWalk
open Equiv.Whole.GlueF6Step (RecKeep6)
open Equiv.Whole.WalkOkF6 (rec6_get rec6_back kind_eq align_eq size_eq)

/-- **A `malloc` call of `lower p` passes `mallocCallOk`, for `p` in F6**
(`InF5Facts.heapCallOk_walk5`'s `malloc` half from `InF6`): the call is `callOkD5`
(`CallStepF6.callOkD5_of_inF6`), `malloc` is a declaration (an intrinsic is no definition's name,
`fxfr?`'s `is_intrinsic` clause), so `heapShapeD`/`libArgsOkD` give the shape and the literal. -/
theorem mallocCallOk6 {p : Equiv.Fragment.Prog} (hF6 : Equiv.Fragment.InF6 p) {d : VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions) {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks)
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} (him : ((id, ins), md) ∈ vb.blk_code)
    (hli : GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc")) :
    Equiv.Sim.MallocSim4.mallocCallOk (id, ins) = true := by
  open Equiv.Sim.HeapCallDecF4 Equiv.Sim.HeapCallDec in
  rw [libIntr?_eq] at hli
  obtain ⟨t, args, anns, obs, rfl, -⟩ := callIntr?_some hli
  have hc := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hF6 hd hvb him ⟨_, _, _, _, rfl⟩
  have hmem : Name (string.ofString "malloc") ∈
      Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hc).name
  have hdecl : (Equiv.Corr.declNamesD (Equiv.Corr.lower p)).contains
      (Equiv.FragX.nm "malloc") = true := by
    rcases List.mem_append.1 hmem with hs | hs
    · exfalso
      have h := hF6
      unfold Equiv.Fragment.InF6 Equiv.FragX.f6? Equiv.FragX.f6fr? Equiv.FragX.fxfr? at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hni⟩, -⟩ := h
      rw [Equiv.Corr.Lower.defNamesD_lower] at hs
      have := hni _ hs
      simp [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic,
        Equiv.Sim.MallocSim4.lookup_malloc] at this
    · exact List.contains_iff_mem.2 hs
  have hs := Equiv.Whole.InF5Facts.heapShapeOk_of_callOkD5 hc
    (fun s' hs' => by rw [hli] at hs'; cases hs'; exact hdecl)
  have hms : mallocShapeD (id, INSTR_Call (t, EXP_Ident (ID_Global (Name (string.ofString "malloc"))))
      args anns obs) = true := by
    unfold heapShapeOk at hs
    rw [hli] at hs
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hs
    exact hs.1
  exact Equiv.Whole.InF5Facts.mallocCallOk_of_callOkD5 hc hdecl hli hms

/-- **The shape of a `malloc` site at F6** (`WalkLibF4.mallocArg_i64` from F6's fragment facts:
`mallocCallOk6`, `heapDeclOk` from `CorrWith`'s `DeclRel`, and the block's well-formedness). -/
theorem mallocShape6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hF6 : Equiv.Fragment.InF6 p)
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst} {n : string}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m sc id ins md iL)
    (hli : GlueF4.libIntr? ((id, ins), md) = some n) :
    n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64 := by
  intro hn; subst hn
  letI : Who := Who.main
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
  have hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      Equiv.Corr.heapDeclOk dc = true := by
    intro d dc hd
    have hm : dc ∈ m.decls.toList := by
      rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
    obtain ⟨vd, -, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
    exact hr.2.2.2.2.2.2
  have hokM := mallocCallOk6 hF6 hdm hbm him hli
  obtain ⟨cc, rfl⟩ : ∃ cc, iL = .call cc := by
    cases ins with
    | INSTR_Call fv args anns obs => cases hI with | call => exact ⟨_, rfl⟩
    | _ => simp [GlueF4.libIntr?] at hli
  exact Equiv.Whole.RelF4.mallocArg_i64 hI hli hw hdc hokM

/-- `LivePtr6 … wild` as one disjunction for both values of `wild` (its definition matches on
`wild`, so `rcases` cannot take it apart while `wild` is a variable). -/
theorem livePtr6_cases {wild : Bool} {μ : MemMap} {m : Mem} {p : Equiv.Bridge.VPtr}
    (h : Equiv.Whole.WalkOkF6.LivePtr6 μ m p wild) :
    Equiv.Whole.WalkOkF6.StackPtr6 μ m p ∨ Equiv.Sim.LocalsLive4.HeapPtr μ m p ∨
      Equiv.Sim.LocalsLive4.GlobalPtr μ m p ∨ Equiv.Whole.WalkOkF6.NullOrWild6 wild p := by
  cases wild <;> exact h

open Equiv.Whole.RelF3 (nextPos) in
/-- **`LiveF6` after a call that allocates no stack block** (`WalkLibF4.liveF4_lib` at F6). -/
theorem liveF6_lib {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (μ μ' : MemMap) (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
    (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE) (s s' : St) (ρ ρ' : Env)
    (ex : Option local_id)
    (hMF : MemF6 μ x.st.1 s.mem wild Ad) (hLive : Equiv.Whole.RelF6.LiveF6 μ ex x ρ s.mem wild) (hle : μ.Le μ')
    (hpadG : Equiv.Whole.GlueF3.PadG μ' s'.mem)
    (hLL' : Equiv.Whole.WalkOkF6.LocalsLive6 μ' s'.mem ex (locals st') ρ' wild)
    (hnew : Equiv.Sim.CodeSim4.AllocaNew4 μ μ' s.mem s'.mem [i] (locals st'))
    (hia : ∀ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∉ [i])
    (hK : RecKeep6 s.mem s'.mem)
    (hheap : ∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s'.mem.meta? b = some k → k.kind = .heap fam →
      k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log')
    (hnewL : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e → (log' aid).isSome = true)
    (hlog' : ∀ a le, x.log a = none → log' a = some le → ∃ b k, μ'.ι.blockOf a = some (b, le.base) ∧
      s'.mem.meta? b = some k ∧ le.size.toNat = μ'.size a ∧ le.align = GlueF4.mallocAlign ∧
      8 ∣ k.align ∧ (8 : Int) ∣ le.base.toInt)
    (hMP' : Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ' (nextPos x c st' log') s'.mem wild) :
    Equiv.Whole.RelF6.LiveF6 μ' ex (nextPos x c st' log') ρ' s'.mem wild := by
  obtain ⟨⟨hL0, hL4, hL1, hLM⟩, hSL, hHL, -, -, ⟨hSA, hLP, hLA⟩, -⟩ := hLive
  -- an allocation mapped by `μ'` was mapped by `μ`, to a record with the same kept fields, or is new
  have hold : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → s'.mem.meta? b = some k →
      (μ.ι.blockOf aid = some (b, base) ∧ ∃ k0, s.mem.meta? b = some k0 ∧ k.fixed = k0.fixed ∧
        k.hidden = k0.hidden) ∨ μ.ι.blockOf aid = none := by
    intro aid b base k hb hk
    cases h0 : μ.ι.blockOf aid with
    | none => exact .inr rfl
    | some e =>
      have he := hle.ι _ _ h0; rw [hb] at he; cases he
      obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
      obtain ⟨hf, hh, -⟩ := rec6_back hK hk0 hk
      exact .inl ⟨rfl, k0, hk0, hf, hh⟩
  -- a newly mapped allocation is a heap block
  have hnewHeap : ∀ aid b base k, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s'.mem.meta? b = some k → ∃ fam, k.kind = .heap fam := by
    intro aid b base k h0 h1 hk
    rcases hnew aid b base h0 h1 with ⟨y, dt, anns, md, -, hm, -⟩ | ⟨-, k', hk', hkind⟩
    · exact absurd hm (hia y dt anns md)
    · rw [hk] at hk'; cases hk'; exact ⟨_, hkind⟩
  -- the log entries
  have hLM' : Equiv.Whole.RelF3.LogMatch μ' (nextPos x c st' log') s'.mem := by
    intro a le h
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM a le h0
      obtain ⟨k', hk', hf, -⟩ := rec6_get hK hk
      exact ⟨b, k', hle.ι _ _ hb, hk', hsz.trans (hle.size _ _ hb).symm,
        fun al ha hd => by rw [align_eq hf]; exact hal al ha hd⟩
    | none =>
      obtain ⟨b, k, hb, hk, hsz, hal, h8, -⟩ := hlog' a le h0 h
      refine ⟨b, k, hb, hk, hsz, fun al hal' hd => Nat.dvd_trans ?_ h8⟩
      rw [hal] at hd
      exact hd
  have hSL' : Equiv.Whole.RelF3.StackLogged μ' (nextPos x c st' log') s'.mem := by
    intro aid b base k hb hk hkind
    simp only [nextPos]
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, hf, -⟩ | h0
    · obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp
        (hSL aid b base k0 h0 hk0 (by rw [← kind_eq hf]; exact hkind))
      rw [hext aid le hl]; rfl
    · obtain ⟨fam, hf⟩ := hnewHeap aid b base k h0 hb hk
      rw [hf] at hkind; cases hkind
  have hHL' : Equiv.Whole.RelF4.HeapLogged μ' (nextPos x c st' log') s'.mem := by
    intro aid b base k fam hb hk hkind
    simp only [nextPos]
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, hf, hh⟩ | h0
    · obtain ⟨hl, hh0, ha0, hs0⟩ := hHL aid b base k0 fam h0 hk0 (by rw [← kind_eq hf]; exact hkind)
      obtain ⟨le, hl'⟩ := Option.isSome_iff_exists.mp hl
      rw [hle.size _ _ h0]
      exact ⟨by rw [hext aid le hl']; rfl, by rw [hh]; exact hh0, by rw [align_eq hf]; exact ha0,
        by rw [size_eq hf]; exact hs0⟩
    · exact ⟨hnewL aid _ h0 hb, hheap aid b base k fam h0 hb hk hkind⟩
  refine ⟨⟨?_, hLL'.2, ?_, hLM'⟩, hSL', hHL', ?_, hpadG, ⟨?_, ?_, ?_⟩, hMP'⟩
  · intro z v hz p hpv
    simp only [nextPos] at hz
    by_cases hz' : ex = some z
    · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
    · rcases livePtr6_cases (hLL'.1 z v hz hz' p (Equiv.Whole.RelF3.ptrIn_of_mem_dvPtrs hpv)) with
        ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
      · cases wild <;> exact .inl ⟨aid, by rw [he]⟩
      · cases wild <;> exact .inl ⟨aid, by rw [he]⟩
      · cases wild <;> exact .inl ⟨aid, by rw [he]⟩
      · cases wild <;> exact .inr h
  · intro z v hz aid ha
    simp only [nextPos] at hz ⊢
    by_cases hz' : ex = some z
    · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg | hh |
        ⟨le, b, k, hl, hb, hk, h2, h3, h4, h5⟩
      · exact .inl (Equiv.Whole.WalkOkF6.globalConstAid_rec6 hle hK hg)
      · exact .inr (.inl (Equiv.Whole.WalkOkF6.heapAid_rec6 (x' := nextPos x c st' log') hle hK hext hh))
      · obtain ⟨k', hk', hf, hhd, -⟩ := rec6_get hK hk
        exact .inr (.inr ⟨le, b, k', hext aid le hl, hle.ι _ _ hb, hk', by rw [hhd]; exact h2,
          by simp [BlockMeta.readOnly, kind_eq hf, h4], by rw [kind_eq hf]; exact h4,
          by rw [hle.pad]; exact h5⟩)
    · obtain ⟨a0, hpa⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
      rcases livePtr6_cases (hLL'.1 z v hz hz' _ hpa) with
        ⟨addr, aid', b, base, k, he, hb, hk, hkind, hhid, hpad⟩ |
        ⟨addr, aid', b, base, k, fam, he, hb, hk, hkind, hpad⟩ |
        ⟨addr, aid', b, base, k, he, hb, hk, hkind, -, -, -⟩ | h
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp (hSL' _ b base k hb hk hkind)
        obtain ⟨b2, k2, hb2, -⟩ := hLM' _ le hl
        rw [hb] at hb2; cases hb2
        exact .inr (.inr ⟨le, b, k, hl, hb, hk, hhid, by simp [BlockMeta.readOnly, hkind], hkind,
          hpad⟩)
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        exact .inr (.inl ⟨b, base, k, fam, hb, hk, hkind, hpad, (hHL' _ b base k fam hb hk hkind).1⟩)
      · obtain ⟨-, he2⟩ := Prod.mk.inj he
        have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
        subst he3
        exact .inl ⟨b, base, k, hb, hk, hkind⟩
      · cases wild <;> simp [Equiv.Whole.WalkOkF6.NullOrWild6] at h
  · intro j v hv hej aid ha hgc
    have hv' : Maps.lookup j (locals st') = some v := by simpa [nextPos] using hv
    obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
    obtain ⟨b', r, k', hb', hk', hg⟩ := hgc
    rcases livePtr6_cases (hLL'.1 j v hv' hej p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)) with
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, fam, rfl, hb0, hk, hs, -⟩ |
      ⟨addr, aid', b0, base, k, rfl, hb0, hk, -, hlive, hhid, hpad⟩ | h0
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
    · simp at hpa; subst hpa
      exact ⟨b0, base, k, hb0, hk, hlive, hhid, hpad⟩
    · cases wild <;> (simp only [Equiv.Whole.WalkOkF6.NullOrWild6] at h0; simp [hpa] at h0)
  · intro aid b base k hb hk hkind
    rcases hold aid b base k hb hk with ⟨h0, k0, hk0, hf, -⟩ | h0
    · rw [align_eq hf]; exact hSA aid b base k0 h0 hk0 (by rw [← kind_eq hf]; exact hkind)
    · obtain ⟨fam, hf⟩ := hnewHeap aid b base k h0 hb hk
      rw [hf] at hkind; cases hkind
  · intro a le h
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      exact hLP a le h0
    | none =>
      obtain ⟨-, -, -, -, -, hal, -⟩ := hlog' a le h0 h
      rw [hal]; decide
  · intro a le h hpos
    simp only [nextPos] at h
    cases h0 : x.log a with
    | some le0 =>
      have := hext a le0 h0; rw [h] at this; cases this
      exact hLA a le h0 hpos
    | none =>
      obtain ⟨-, -, -, -, -, hal, -, h8⟩ := hlog' a le h0 h
      rw [hal]; exact h8

open Equiv.Whole.RunHypF3 (RunsTo) in
open Equiv.Whole.RelF3 (nextPos) in
/-- **The log and `LiveF6` after a library call** (`WalkLibF4.libLive4` at F6). -/
theorem libLive6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (id : instr_id) (ins : instr dtyp) (md : Equiv.Corr.VMd) (st' : FusedS) (s s' : St)
    (ρ ρ' : Env) (ex : Option local_id) (n : string)
    (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    (hrun : RunsTo F (denote_instr ((id, ins), md) x.top.va) x.st () st')
    (hMF : MemF6 μ x.st.1 s.mem wild Ad) (hLive : Equiv.Whole.RelF6.LiveF6 μ ex x ρ s.mem wild) (hle : μ.Le μ')
    (hMF' : MemF6 μ' st'.1 s'.mem wild Ad)
    (hLL' : Equiv.Whole.WalkOkF6.LocalsLive6 μ' s'.mem ex (locals st') ρ' wild)
    (hnew : Equiv.Sim.CodeSim4.AllocaNew4 μ μ' s.mem s'.mem [((id, ins), md)] (locals st'))
    (hK : RecKeep6 s.mem s'.mem)
    (hmal : (n = string.ofString "malloc" →
        Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' (locals st') s') ∧
      (n ≠ string.ofString "malloc" → μ' = μ))
    (hheap : ∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s'.mem.meta? b = some k → k.kind = .heap fam →
      k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size)
    (hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (c : code dtyp) (hMPn : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st st' x.log log' →
      Equiv.Whole.RunHypF3.LogExt x.log log' →
      Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ' (nextPos x c st' log') s'.mem wild) :
    ∃ log', GlueF4.logAfterLib F ((id, ins), md) x.st st' x.log log' ∧
      Equiv.Whole.RunHypF3.LogExt x.log log' ∧
      Equiv.Whole.RelF6.LiveF6 μ' ex (nextPos x c st' log') ρ' s'.mem wild := by
  have hia : ∀ y t anns md', ((IId y, INSTR_Alloca t anns), md') ∉ [((id, ins), md)] := by
    intro y t anns md' hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨⟨-, rfl⟩, -⟩ := hm
    simp [GlueF4.libIntr?] at hli
  have hLM : ∀ aid le, x.log aid = some le → ∃ e, μ.ι.blockOf aid = some e := by
    intro aid le h
    obtain ⟨b', k', hb', -⟩ := hLive.1.2.2.2 aid le h
    exact ⟨_, hb'⟩
  by_cases hm : n = string.ofString "malloc"
  · obtain ⟨y, dt, sz, nn, anns, pa, rfl, rfl, hs, -⟩ := hshape hm
    obtain ⟨base, aid, b, k, hx, h0, h1, hk, -, hsz, h8, h8b, huniq⟩ :=
      hmal.1 hm y dt _ _ nn anns pa rfl rfl
    obtain ⟨L, hL, hlog⟩ :=
      Equiv.Whole.RelF4.logAfterLib_malloc' F y dt sz nn anns pa md x.st st' x.log base aid hs hx
    have hlogN : x.log aid = none := by
      cases h : x.log aid with
      | none => rfl
      | some le => obtain ⟨e, he⟩ := hLM aid le h; rw [h0] at he; cases he
    have hext : Equiv.Whole.RunHypF3.LogExt x.log
        (fun a => if a = aid then some ⟨base, L, GlueF4.mallocAlign⟩ else x.log a) := by
      intro a le ha
      by_cases haid : a = aid
      · subst haid; rw [hlogN] at ha; cases ha
      · simp [haid, ha]
    refine ⟨_, hlog, hext, liveF6_lib μ μ' x _ c st' _ s s' ρ ρ' ex hMF hLive hle hMF'.padG
      hLL' hnew hia hK hheap hex hext ?_ ?_ (hMPn _ hlog hext)⟩
    · intro a e ha he
      rw [huniq a e ha he]; simp
    · intro a le ha hle'
      by_cases haid : a = aid
      · subst haid
        simp only [ite_true, Option.some.injEq] at hle'
        subst hle'
        refine ⟨b, k, h1, hk, ?_, rfl, h8, h8b⟩
        simp only; rw [hL, hsz]
      · simp only [haid, ite_false] at hle'; rw [ha] at hle'; cases hle'
  · have hμ := hmal.2 hm
    subst hμ
    have hlog := Equiv.Whole.RelF4.logAfterLib_not_malloc' F _ x.st st' x.log n hli hm
    refine ⟨x.log, hlog,
      Equiv.Whole.RunHypF3.LogExt.refl _, liveF6_lib _ _ x _ c st' _ s s' ρ ρ' ex hMF hLive
      hle hMF'.padG hLL' hnew hia hK hheap hex (Equiv.Whole.RunHypF3.LogExt.refl _) ?_ ?_
      (hMPn _ hlog (Equiv.Whole.RunHypF3.LogExt.refl _))⟩
    · intro a e ha he; rw [ha] at he; cases he
    · intro a le ha hle'; rw [ha] at hle'; cases hle'

/-- **A root value survives a `RecKeep6` step** (`RootsF4Walk.rootVal_keep` at `RecKeep6`: a root
block keeps its kind, its fixed fields being kept). -/
theorem rootVal_keep6 {μ μ' : MemMap} {s s' : St} (hle : μ.Le μ')
    (hk : RecKeep6 s.mem s'.mem) (ha : s'.acts = s.acts)
    {v : Equiv.Bridge.VPtr} {q : Ptr} (h : Equiv.Ops.HeapSite.RootVal μ s v q) :
    Equiv.Ops.HeapSite.RootVal μ' s' v q := by
  obtain ⟨aid, hv, hι, hq, hpos, ⟨⟨k, hk0, hkind⟩, hy⟩⟩ := h
  refine ⟨aid, hv, hle.ι _ _ hι, hq, hpos, ⟨?_, ha ▸ hy⟩⟩
  obtain ⟨k', hk', hf, -⟩ := rec6_get hk hk0
  exact ⟨k', hk', by rw [kind_eq hf]; exact hkind⟩

/-- **The new block of a `malloc` is a root value**, F6 (`WalkLibF4.rootVal_mallocNew` with
`MemF6`'s `vab`). -/
theorem rootVal_mallocNew6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ μ' : MemMap} {σ' : VState} {s s' : St}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l' : local_env} {ρ' : Env} {x : local_id} {L : Nat}
    (hE : Equiv.Sim.Instr.EnvRel μ'.ι (sc ++ [some x]) Γ l' ρ') (hMF : MemF6 μ' σ' s'.mem wild Ad)
    (hN : Equiv.Sim.NoFrag4Sites.MallocNew x L μ μ' l' s')
    (hbig : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      s.mem.blocks.size ≤ b)
    (hLM : Equiv.Ops.HeapSite.LiveMarks s) (ha : s'.acts = s.acts) :
    ∀ v q, Equiv.Whole.RelF4.lvF4 l' x = some v → ρ'[sc.length]? = some (.ptr (.val q)) →
      Equiv.Ops.HeapSite.RootVal μ' s' v q := by
  intro v q hv hq
  obtain ⟨base, aid, b, k, hlk, hι0, hι, hk, hkind, -, -, -, -⟩ := hN
  simp only [Equiv.Whole.RelF4.lvF4, hlk, Option.some.injEq] at hv
  subst hv
  obtain ⟨dv, w, t, hdv, hw, -, dt, -, hvr⟩ := hE.2.2 sc.length x (by simp)
  rw [hlk, Option.some.injEq] at hdv
  subst hdv
  rw [hq, Option.some.injEq] at hw
  subst hw
  cases hvr with
  | ptr _ _ hp =>
    cases hp with
    | alloc _ _ b' base' hι' =>
      rw [hι, Option.some.injEq, Prod.mk.injEq] at hι'
      obtain ⟨rfl, rfl⟩ := hι'
      refine ⟨aid, rfl, hι, rfl, (hMF.vab.base aid b base k hι hk).1, ⟨⟨k, hk, hkind⟩, ?_⟩⟩
      intro a hm _
      rw [ha] at hm
      exact Nat.le_trans (hLM a hm) (hbig aid b base hι0 hι)

/-- **A library call keeps `RootsF4`, F6** (`WalkLibOkF5.rootsF5_lib5` with `CodeOk6L`,
`rootVal_keep6` and `rootVal_mallocNew6`). -/
theorem rootsF6_lib6 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m)
    {μ : MemMap} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c)
    (n : string) (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : ActsF4 s)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk6L {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s' wild Ad)
    (hmal : (n = string.ofString "malloc" → Equiv.Sim.NoFrag4Sites.MallocNewAt (id, ins) μ μ' l' s') ∧
      (n ≠ string.ofString "malloc" → μ' = μ))
    (hshape : n = string.ofString "malloc" → ∃ y dt sz nn anns pa, id = .IId y ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), .EXP_Integer nn), pa)] anns [] ∧
      sz.toNat = 64 ∧ 0 < Equiv.Corr.litInt nn % 2 ^ 64) :
    RootsF4 μ' d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) l' ρ' s' := by
  haveI : Who := Who.main
  obtain ⟨hle, hE', hMF', -, hnew, -, hK, -, hLF, -, hrunL, -⟩ := hok
  rw [Equiv.Whole.RootsF4Walk.codeSlots_snoc]
  have hlen := hE'.toEnvRel.1
  simp only [List.length_append, Equiv.Whole.RelF4.maskSc_length, Equiv.Corr.codeSlots,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
  refine Equiv.Whole.RootsF4Walk.rootsF4_push hRt (by simpa [Equiv.Corr.codeSlots] using hlen)
    (@Equiv.Whole.RootsF4Walk.env_prefix_of_instsB_eq Who.main {} m cl.f cl.fn lb b ρ ρ' iL o s s' _ hb
      (fun t rest => hrunL _ (Equiv.Sim.CodeSim4.declCallOk_declFix m o (fun _ => pure default)) t rest))
    (Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV)
    (fun y hy => hK.1 y (by simpa [Equiv.Corr.codeSlots] using fun h => hy h.symm))
    (fun v q h => rootVal_keep6 hle hK.2.1 hLF.2.2.1 h) ?_
  intro x hx hroot
  have hid : id = .IId x := by cases id <;> simp_all [Equiv.Corr.slotOf]
  subst hid
  have hm : ((IId x, ins), md) ∈ vb.blk_code := by rw [hcodeV]; simp
  by_cases hn : n = string.ofString "malloc"
  · obtain ⟨y, dt, sz, nn, anns, pa, hy, rfl, -⟩ := hshape hn
    cases hy
    have hN := hmal.1 hn x dt (string.ofString "malloc") (DTYPE_Base (DTYPE_I sz)) nn anns pa rfl rfl
    have hE2 : Equiv.Sim.Instr.EnvRel μ'.ι
        (maskSc (Equiv.Corr.deadF4 q d) (sc0 ++ Equiv.Corr.codeSlots pre) ++ [some x])
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray ++
          ([iL].map Inst.resultTy).toArray) l' ρ' := by
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using hE'.toEnvRel
    intro v q hv hq
    refine rootVal_mallocNew6 hE2 hMF' hN ?_ hAc.2 hLF.2.2.1 v q hv (by simpa using hq)
    intro aid b' base h0 h1
    rcases hnew aid b' base h0 h1 with ⟨x', dt', anns', md', k, hmem, -⟩ | ⟨hb', -⟩
    · simp at hmem
    · exact hb'
  · rcases Equiv.Whole.RootsF4Walk.root_shape hH.2.2.2.1 (Equiv.Whole.Scope.vblockOf_mem hvb).1 hm hroot with
      ⟨dt, f, args, anns, obs, rfl, rfl⟩ | ⟨fm, c, t1, a, t2, b, rfl⟩
    · apply absurd _ hn
      simp only [GlueF4.libIntr?, Equiv.FragX.nm, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
        Equiv.Sim.MallocSim4.lookup_malloc, Option.some.injEq] at hli
      exact hli.symm
    · simp [GlueF4.libIntr?] at hli

open Equiv.Whole.RelF3 (nextPos) in
/-- **`LocalsInLogG` after an intrinsic call, F6** (`WalkLibLocalsF5.localsInLogG_lib5` at `InF6`
and `MemF6`). -/
theorem localsInLogG_lib6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {p : Equiv.Fragment.Prog} {ex : Option local_id} {μ : MemMap} {mem : Mem}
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
    (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hLv : ∀ j v, Maps.lookup j (locals x.st) = some v → ∀ p ∈ Equiv.Whole.RelF3.dvPtrs v,
      Equiv.Whole.RelF6.LeafProv6 wild p)
    (hcode : x.top.code = i :: c) (hNW : ¬ Equiv.Whole.F6.BadWild F x)
    (hgp : ∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∃ p aid,
      Maps.lookup g (globals x.st) = some (DVALUE_Base (DVALUE_Pointer p)) ∧ p.2 = some [aid])
    (hext : Equiv.Whole.RunHypF3.LogExt x.log log') :
    LocalsInLogG (Equiv.Corr.lower p) (nextPos x c st' log') ex ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) (nextPos x c st' log') :=
  Equiv.Whole.WalkLibLocalsF6.localsInLogG_lib6' F x i c st' log' n hli hrun hlog hLG hMLG hxa hF6
    hi hMF hLv hcode hNW hgp hext

end LibWalk

/-! ## From the per-instruction simulation to `WalkStep6On` -/

section Walk
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The ok branch of an intrinsic call at F6** (`WalkLibOkF5.walk_lib_ok5` at F6): an ok
one-instruction step (`CodeOk6L`) at a call of Vellvm's intrinsic `n`, whose counter advances by the
head's requests and that meets `LibSide6`, gives `Mid6` at the next position `x'`, reached by one
`VStep6` (its `LibCallStep.intr` alternative; the log grows by `logAfterLib`). The premises are
`WalkOkF6.walk_ok6`'s with `libIntr? = some n` for `= none` and `LibSide6` for `StepSide6`, without
`StoreNoBVAt` (vacuous at a `call` head).
The run hypothesis is `RunHypF6X Adm p` at any `Adm`: the
proof never reads it, and the aa route has `Adm := AddrAdmissibleAA p`. -/
theorem walk_lib_ok6 {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    (hB : ¬ Bx x)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {isp isr : List Inst} {st : FusedS} {ρ : Env} {s : St}
    {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hcur : vb.blk_id = cv.cur)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) (hins : b.insts = isp ++ iL :: isr)
    (hI : InstRel m (sc0 ++ Equiv.Corr.codeSlots pre) id ins md iL)
    (hCR' : Equiv.Corr.CodeRel m (sc0 ++ Equiv.Corr.codeSlots pre ++ [Equiv.Corr.slotOf id]) c isr)
    (hrunV : ∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code (((id, ins), md) :: c) cv.va)
          (fun _ => denote_terminator vb.blk_term)) k) st))
    (hFV : Equiv.Whole.RelF1.FramesV genv cv.s0 st) (hFL : Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s)
    (hMF : MemF6 μ st.1 s.mem wild Ad) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : Equiv.Whole.RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : Equiv.Whole.RelF6.ActsF6 m s)
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hCG : GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int))
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false)
    {n : string} (hli : GlueF4.libIntr? ((id, ins), md) = some n)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk6L {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s' wild Ad)
    (htk : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (Rq x).length)
    (hside : LibSide6 ((id, ins), md) n μ s μ' l' ρ' σ' s') (hos : s.os.started = false) :
    ∃ x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad) := by
  letI : Who := Who.main
  -- `¬ BadWild` from `RunHypF6`'s clause 4 (`NoWildAccess`) at `hR`; the excuse `Bx` is generic here
  have hNW : ¬ Equiv.Whole.F6.BadWild F x := hrun.2.2.2.1 F x hR
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hok0 := hok
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', -⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  obtain ⟨hLive, hSK, hFK, hCK0, hBK0⟩ := hinv
  have hmeta : Equiv.Whole.GlueF6Step.RecKeep6 s.mem s'.mem := hK.2.1
  have hia : ∀ y t anns md', ((IId y, INSTR_Alloca t anns), md') ∉ [i] := by
    intro y t anns md' hm
    simp only [List.mem_singleton, i, Prod.mk.injEq] at hm
    obtain ⟨⟨-, rfl⟩, -⟩ := hm
    simp [GlueF4.libIntr?] at hli
  -- (W7a) the call keeps `argv` (a parameter, so not `id`: SSA), as in `walk_lib_ok5`
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    obtain ⟨hf0, hd0, hw0, hR0, -⟩ := hH
    obtain ⟨d', w', hd', hw', -, hW0⟩ := Equiv.Whole.Scope.of_corrWith hC hf0
    rw [hd0] at hd'; cases hd'; rw [hw0] at hw'; cases hw'
    have hargs : ∃ a0, d.df_args = [a0, y] := by
      unfold Equiv.Corr.argvOf at hy
      split at hy
      · split at hy
        · rename_i a0 a heq; cases hy; exact ⟨a0, heq⟩
        · cases hy
      · cases hy
    obtain ⟨a0, hargs⟩ := hargs
    obtain ⟨vb', hvb', hB⟩ := Equiv.Whole.Scope.blockRel_at hR0 hb
    rw [hvb] at hvb'; cases hvb'
    obtain ⟨sc0', h1, -, hsc', -⟩ := Equiv.Corr.sc0_argv hR0 hW0 hargs
      (fun p _ => Equiv.Corr.scope_argv hR0 hW0 hargs p) hb hB
    rw [hsc] at hsc'
    have hsc0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
    subst hsc0
    have hNd := Equiv.Whole.Scope.scope_nodup hR0 hW0 hsc
    have hy' : some y ∉ Equiv.Corr.codeSlots [i] := by
      intro hm
      rw [hcodeV] at hNd
      simp only [Equiv.Corr.codeSlots, List.map_append, List.map_cons, List.filterMap_append] at hNd hm
      have hm' : y ∈ (List.map (fun x => Equiv.Corr.slotOf x.1.1) (i :: c)).filterMap _root_.id := by
        simp only [List.map_cons, List.filterMap_cons]
        simp only [List.map_nil, List.mem_singleton] at hm
        rw [← hm]; simp
      have hy0 : y ∈ sc0'.filterMap _root_.id :=
        List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? h1, rfl⟩
      exact (List.nodup_append.1 hNd).2.2 y hy0 y (by simp only [List.mem_append]; exact Or.inr hm') rfl
    rw [hst]; exact hK.1 y hy'
  have hMFx : MemF6 μ x.st.1 s.mem wild Ad := by rw [hst]; exact hMF
  have hshape := mallocShape6 hC hF6 hH hb hvb hcodeV hins hI hli
  have hg : st'.2.2 = x.st.2.2 := by simp only [st', hst]; rfl
  -- `MemPtrsLive6` at the next position: the named premise `hMPS` over the one `VStep6`; a library
  -- head is a `call`, so `StoreNoBVAt` holds vacuously
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x := by
    intro id' t ev pa anns' md' c' v h
    rw [hcode] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := Prod.mk.inj (List.cons.inj h).1
    simp [GlueF4.libIntr?] at hli
  have hMPn : ∀ log', GlueF4.logAfterLib F ((id, ins), md) x.st st' x.log log' →
      Equiv.Whole.RunHypF3.LogExt x.log log' →
      Equiv.Whole.MemPtrsF6Defs.MemPtrsLive6 μ' (Equiv.Whole.RelF3.nextPos x c st' log') s'.mem wild := by
    intro log' hlog hext
    have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') := by
      obtain ⟨xtop, xcs, xst, xlog⟩ := x
      exact ⟨.inr ⟨GlueF4.LibCallStep.intr xtop i c xcs xst st' xlog log' n hcode hli hrun hlog,
        GlueF4.LibHeadOK.of_intr hcode hli⟩, hg⟩
    refine hMPS hR hVS1 hSB hLive.1 hLive.2.2.2.1 ?_ ?_ hle
      (fun b k hk => (Equiv.Whole.WalkOkF6.rec6_get hmeta hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      (Equiv.Whole.WalkOkF6.globsKept_rec6 hmeta) hext hLive.2.2.2.2.2.2
    · intro i hi
      exact ⟨d, List.mem_of_getElem? hH.2.1, hS.1.symm.trans hH.2.2.2.2.1, hi⟩
    · intro g hg gv hgv
      obtain ⟨pv, hpv, hGP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hg
      rw [hst, hFV.2.1, hpv] at hgv
      exact ⟨pv, (Option.some.inj hgv).symm, hGP⟩
  obtain ⟨log', hlog, hext, hLive'⟩ := libLive6 F μ μ' x id ins md st' s s' ρ ρ'
    (Equiv.Corr.argvOf d) n hli hrun hMFx hLive hle hMF' hLL' hnew hmeta
    hside.2.1 hside.2.2.1 hshape hex c hMPn
  obtain ⟨-, hSeg, hPos⟩ := Equiv.Whole.RelF4.lib_pos4 (Equiv.Corr.lower p) F x i c st' log' n
    hcode hli hrun hlog hg
  have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') := by
    obtain ⟨xtop, xcs, xst, xlog⟩ := x
    exact ⟨.inr ⟨GlueF4.LibCallStep.intr xtop i c xcs xst st' xlog log' n hcode hli hrun hlog,
      GlueF4.LibHeadOK.of_intr hcode hli⟩, hg⟩
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := hside.1
  have hGL' : GlobalsLive4 μ' m genv s' :=
    Equiv.Whole.WalkOkF6.globalsLive4_rec6 hGL hle hmeta (congrArg (·.globals) hAs')
  refine ⟨Equiv.Whole.RelF3.nextPos x c st' log', hle, .step hVS1 (.refl _), rfl, hext, rfl,
    hSeg cv hS, ?_⟩
  have hos' : s'.os.started = false :=
    Equiv.Whole.WalkOkF6.os_of_runNoOsM
      (Equiv.Whole.WalkOkF6.noOsCalls_of_corrWith hC
        (Equiv.Corr.declsBuiltin_of_corr5 hP.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hF6)))
      (isp := [iL])
      (fun c' hc' => Equiv.Whole.WalkOkF6.callsOs_of_instRel hI c' (List.mem_singleton.1 hc').symm)
      (hrunL' _ (Equiv.Sim.CodeSim4.declCallOk_self m o)) hos
  refine ⟨lb, isp ++ [iL], ρ', s', ⟨b, vb, sc0, pre ++ [i], c, isr, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_, hMF', hGL',
    by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_, ?_,
    ⟨Equiv.Whole.WalkOkF6.actsF4_rec6 hAc.1 hLF.2.2.1 hmeta,
      Equiv.Whole.RelF6.NofreeDefs.of_acts_eq hAc.2 hLF.2.2.1⟩, ?_, ?_, ?_⟩, hos'⟩
  · simpa [Equiv.Corr.codeSlots, List.append_assoc] using hCR'
  · have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.mask (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) hE'
    rw [Equiv.Whole.RelF4.maskSc_append, Equiv.Whole.RelF4.maskSc_maskSc] at hE2
    simpa [Equiv.Corr.codeSlots, List.append_assoc, Array.append_assoc, List.map_append, i, st']
      using hE2
  · intro T O r hr k
    have h := (hSeg cv hS).2.2 r hr k
    simpa [Equiv.Whole.RelF3.nextPos, hLx, hpt] using h
  · obtain ⟨⟨⟨f0, hf0⟩, h1⟩, h2, h3⟩ := hFV
    obtain ⟨f', hf'⟩ := hVF _ _ hf0
    exact ⟨⟨⟨f', by simpa [st', withLocals] using hf'⟩, by simpa [st', withLocals] using h1⟩,
      by simpa [st', withLocals, globals] using h2, h3⟩
  · obtain ⟨⟨fr, fr', frs, e, e'⟩, ha, hacts, hat, htg, her⟩ := hLF
    obtain ⟨⟨fr0, h0⟩, h1, ⟨a0, h2⟩, h3, h4, h5, h6⟩ := hFL
    rw [h0] at e; cases e
    refine ⟨⟨fr', e'⟩, by rw [ha, h1], ⟨a0, by rw [hacts, h2]⟩, by rw [hat, h3], ?_, ?_, ?_⟩
    · intro g hg; rw [ha] at hg; exact h4 g hg
    · simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and] at h5 ⊢
      rw [hacts, htg, her]; exact h5
    · intro fn hfn hna
      obtain ⟨fr1, frs1, e1, hbl⟩ := h6 fn hfn hna
      rw [h0] at e1
      obtain ⟨rfl, rfl⟩ := List.cons.inj e1
      refine ⟨fr', cl.s0.mem.frames, e', List.eq_nil_iff_forall_not_mem.2 fun bk hbk => ?_⟩
      obtain ⟨fr2, hfr2, hb2⟩ := hK.2.2.2 hia fr' (by rw [e']; rfl) bk hbk
      rw [h0] at hfr2
      cases hfr2
      rw [hbl] at hb2; cases hb2
  · refine ⟨hLive', Equiv.Whole.WalkOkF6.stackKept_rec6 hSK hmeta, hFK.trans hmeta.fixedKept,
      ⟨?_, hCK0.2.1.trans (Equiv.Whole.WalkOkF6.globsKept_rec6 hmeta),
        hCK0.2.2.trans hFK (Equiv.Whole.WalkOkF6.stackVisKept_rec6 hmeta)⟩, ?_⟩
    · first | rfl | exact hCK0.1 | simp [StG.setMem]
    · -- `BlockSane4`: kept records by `RecKeep6`; a new block is `malloc`'s (`HeapLogged` after)
      intro aid b' base k hb' hk
      cases h0 : μ.ι.blockOf aid with
      | none =>
        rcases hnew aid b' base h0 hb' with ⟨y, dt, anns, md', k', hm, -⟩ | ⟨-, k', hk', hkind⟩
        · exact absurd hm (hia y dt anns md')
        · rw [hk] at hk'; cases hk'
          obtain ⟨-, hh, ha, -⟩ := hLive'.2.2.1 aid b' base k _ hb' hk hkind
          exact ⟨ha, fun _ _ => hh, fun _ hf => by rw [hkind] at hf; injection hf with hf; exact hf.symm⟩
      | some e =>
        have he := hle.ι _ _ h0; rw [hb'] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b' base h0
        obtain ⟨hf, hh, -⟩ := Equiv.Whole.WalkOkF6.rec6_back hmeta hk0 hk
        obtain ⟨ha, hhp, hml⟩ := hBK0 aid b' base k0 h0 hk0
        exact ⟨by rw [Equiv.Whole.WalkOkF6.align_eq hf]; exact ha,
          fun fam hfam => by
            rw [hh]; exact hhp fam (by rw [← Equiv.Whole.WalkOkF6.kind_eq hf]; exact hfam),
          fun fam hfam => hml fam (by rw [← Equiv.Whole.WalkOkF6.kind_eq hf]; exact hfam)⟩
  · intro X; rw [hrunL X]
    exact hrunL' (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · simpa [st'] using
      rootsF6_lib6 (Equiv.Corr.lower p) ws m F genv o hC hH hb hvb hsc hcodeV n hli hRt hAc.1 hok0
        hside.2.1 hshape
  · intro y hy; cases hy
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    exact localsInLogG_lib6 F x i c st' log' n hli hrun hlog hLG.1 hLG.2
      (fun y hy => Equiv.Corr.instr_not_mentions_argv
        (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him)
      hF6 ⟨d, vb, hdm, hbm, him⟩ hMFx hLive.1.1 hcode
      hNW
      (Equiv.Whole.RelF4.globalsProv_of_log hG hGLog (by rw [hst]; exact hFV.2.1)) hext
  · refine Equiv.Whole.WalkOkF6.constGlobals_rec6 hCG hle hMF.inv.rel.mapped hmeta ?_
    intro aid b' r h0 h1
    rcases hnew aid b' r h0 h1 with ⟨y, dt, anns, md', k, hm, -⟩ | ⟨-, k', hk', hkind⟩
    · exact absurd hm (hia y dt anns md')
    · exact ⟨k', hk', by rw [hkind]; decide⟩
  · refine ⟨fun x' hx' => ?_, by rw [htk]; exact Equiv.Whole.F6.oracleFrom6_step hT hVS1⟩
    cases hx'
    exact Equiv.Whole.RelF6Unnamed.UnnamedOk6.of_genv
      (Equiv.Whole.RelF6Unnamed.UnnamedOk6.step hUO hMF.inv.rel.mapped hle hmeta.fixedKept hside.2.2.2) hg

/-- **A class hypothesis at intrinsic-call heads from the per-instruction simulation**
(`WalkLibF5.walk_step5_lib'` at F6): a `Bad6` head is `ExcusedV6`; otherwise `LibStep6 P` gives the
ok step (then `walk_lib_ok6`, and `F6Oracle.oracleFrom6_step` for the counter) or UB. Every head of
`P` is an intrinsic call (`hPc`). The conclusion is `WalkStepF6`'s approved `WalkStep6On P`. -/
theorem walkStep6On_of_lib {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → ∃ n, GlueF4.libIntr? i = some n) (h : LibStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM i c hcode hnc hPi
  by_cases hB : Bx x
  · exact .inr (.inr ⟨x, .refl x, hS, hB⟩)
  obtain ⟨n, hli⟩ := hPc i hPi
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  rcases h hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc
      (hLG x rfl).1 (hLG x rfl).2 hCG hT hst hcode hnc hli hPi with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', hV, hLub⟩
  · obtain ⟨x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩ := walk_lib_ok6 p ws m F genv o hC hP hF6 hrun hMPS hH hS
      hG hGLog hLib hR hB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL
      hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside hos
    exact .inl ⟨μ', x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) (Equiv.Sim.CodeSim4.declCallOk_declFix m o X) b.term isr'

/-- **`MemIntrStep6` from its per-instruction simulation**. -/
theorem memIntrStep6_of_lib {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (h : LibStep6 p ws m F genv o (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    MemIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  walkStep6On_of_lib p ws m F genv o hC hP hF6 hrun hMPS (fun _ ⟨n, hn, _⟩ => ⟨n, hn⟩) h

/-- **`OtherIntrStep6` from its per-instruction simulation** (`malloc`/`free`'s route). -/
theorem otherIntrStep6_of_lib {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (h : LibStep6 p ws m F genv o (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    OtherIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  walkStep6On_of_lib p ws m F genv o hC hP hF6 hrun hMPS (fun _ ⟨n, hn, _⟩ => ⟨n, hn⟩) h

end Walk

/-! ## Rule 6

`LibSide6` is the new definition here. **Instance**: a `memcpy` call that keeps the map and the
address table meets it (`libSide6_memcpy`, by `libSide6_same`). **Mutation**: the same call with a
map that gained an allocation does not (`not_libSide6_memcpy_grow`: only a `malloc` may extend the
map). The classes of `memIntrStep6_of_lib`/`otherIntrStep6_of_lib` meet `hPc` at real heads
(`WalkStepF6.intr_memcpy`), and a call of a defined `@f` is in neither (`WalkStepF6.call_f_not_intr`). -/

section Examples
open Equiv.Ops.MemF3Examples (μAt)

/-- The `memcpy` intrinsic is not `malloc`. -/
theorem memcpy_ne_malloc : (string% "llvm.memcpy.p0.p0.i64") ≠ string.ofString "malloc" := by
  decide +kernel

/-- **Instance**: `WalkStepF6.memcpyI`'s call at an unchanged map and address table. -/
theorem libSide6_memcpy (μ : MemMap) (s : St) (l' : local_env) (ρ' : Env) (σ' : VState) :
    LibSide6 memcpyI (string% "llvm.memcpy.p0.p0.i64") μ s μ l' ρ' σ' s :=
  libSide6_same memcpy_ne_malloc rfl

/-- **Mutation (a non-`malloc` call grows the map)**: from the empty map to `μAt 4096` (allocation
`1` mapped) is not `LibSide6` at `memcpy`. -/
theorem not_libSide6_memcpy_grow (s : St) (l' : local_env) (ρ' : Env) (σ' : VState) :
    ¬ LibSide6 memcpyI (string% "llvm.memcpy.p0.p0.i64") (Equiv.Ops.MemMap.empty) s (μAt 4096) l' ρ' σ' s := by
  intro h
  have he := h.2.1.2 memcpy_ne_malloc
  have h1 : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel
  rw [he] at h1
  revert h1; decide +kernel

/-! `CodeOk6L`'s allocation clause (`AllocaNew4`) differs from `CodeOk6A`'s (`AllocaNew`). **Instance**:
`%p = malloc(16)` (`mallocLI`) mapping allocation `1` to block `1`, new in the step
(the memory before is `Mem.empty`, one block) and a `malloc` heap block after it, meets `AllocaNew4`
(`allocaNew4_malloc`). **Mutations**: the same step does not meet `CodeOk6A`'s `AllocaNew`
(`not_allocaNew_malloc`: no `alloca` and not a stack block), and with the block already present
before the step it does not meet `AllocaNew4` either (`not_allocaNew4_old`: the heap disjunct's
freshness). -/

/-- `%p = call ptr @malloc(i64 16)`. -/
def mallocLI : Equiv.Whole.RunHypF3.VInstrT :=
  ((.IId (.Name (string.ofString "p")),
    .INSTR_Call (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
      [((.DTYPE_Base (.DTYPE_I 64), .EXP_Integer (.IntDecimal (.Pos (.D1 (.D6 .Nil))))), [])] [] []), [])

/-- The memory after a `malloc` of block `1`. -/
def memMalloc : Mem := Equiv.Ops.MemF3Examples.mem1 (Equiv.Ops.MemF3Examples.blk (.heap .malloc))

theorem μAt_blockOf : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel

/-- **Instance (`malloc`'s new block)**: `AllocaNew4`'s heap disjunct. -/
theorem allocaNew4_malloc (l' : local_env) :
    Equiv.Sim.CodeSim4.AllocaNew4 (Equiv.Ops.MemMap.empty) (μAt 4096) Mem.empty memMalloc [mallocLI] l' := by
  intro aid b base _ h1
  have hb : b = 1 := by
    by_cases ha : aid = 1
    · subst ha; rw [μAt_blockOf] at h1; cases h1; rfl
    · exfalso; revert h1
      have hne : (1 == aid) = false := by simpa [beq_iff_eq] using Ne.symm ha
      simp [μAt, MemMap.ofList, Equiv.Bridge.PtrMap.ofList, List.find?, hne]
  subst hb
  exact .inr ⟨by decide, Equiv.Ops.MemF3Examples.blk (.heap .malloc), rfl, rfl⟩

/-- **Mutation (`CodeOk6A`)**: the same step does not meet `InstrF3.AllocaNew`. -/
theorem not_allocaNew_malloc (l' : local_env) :
    ¬ haveI : Who := Who.main;
      Equiv.Sim.InstrF3.AllocaNew (Equiv.Ops.MemMap.empty) (μAt 4096) memMalloc [mallocLI] l' := by
  intro h
  obtain ⟨_, _, _, _, k, -, -, hk, hs, -⟩ := h 1 1 (Z.ofInt 4096) rfl μAt_blockOf
  cases hk; cases hs

/-- **Mutation (freshness)**: with block `1` present before the step, `AllocaNew4` fails. -/
theorem not_allocaNew4_old (l' : local_env) :
    ¬ Equiv.Sim.CodeSim4.AllocaNew4 (Equiv.Ops.MemMap.empty) (μAt 4096) memMalloc memMalloc
      [mallocLI] l' := by
  intro h
  rcases h 1 1 (Z.ofInt 4096) rfl μAt_blockOf with ⟨_, _, _, _, _, hm, -⟩ | ⟨hb, -⟩
  · simp [mallocLI] at hm
  · revert hb; decide

/-! `LibSide6`'s `malloc` arm. **Instance**: `%p = malloc(16)` from the
empty map to `μ16 16` (allocation `1` at block `1`, base `4096`, Vellvm size 16), with `%p` holding
the new pointer and block `1` a visible 16-byte heap block (`libSide6_malloc`: `MallocNewAt`, the
fresh-heap clause and the unnamed clause). **Mutations**: the new block hidden
(`not_libSide6_malloc_hidden`: the fresh-heap clause), the new block `unnamed`
(`not_libSide6_malloc_unnamed`: the unnamed clause) and a Vellvm size of 8 for the request of 16
(`not_libSide6_malloc_size`: `MallocNew`'s size). -/

/-- `malloc(16)`'s heap block at address `4096`, alignment `16`; `hid` its `hidden` flag. -/
def blk16 (hid : Bool) : BlockMeta :=
  { size := 16, align := 16, addr := 4096, kind := .heap .malloc, live := .alive, hidden := hid }

/-- The memory after the `malloc`: block `1` is `blk16 hid`. -/
def mem16 (hid : Bool) : Mem := Equiv.Ops.MemF3Examples.mem1 (blk16 hid)

/-- Allocation `1` mapped to block `1` at base `4096`, with Vellvm size `sz`. -/
def μ16 (sz : Nat) : MemMap := MemMap.ofList [(1, 1, Z.ofInt 4096)] [(1, sz)] []

/-- `%p` holds allocation `1`'s pointer. -/
def l16 : local_env :=
  Maps.add (Vellvm.Syntax.LLVMAst.raw_id.Name (string.ofString "p")) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [1]))) Maps.empty

theorem μ16_blockOf (sz : Nat) {a : N} {e : BlockId × Z} (h : (μ16 sz).ι.blockOf a = some e) :
    a = 1 ∧ e = (1, Z.ofInt 4096) := by
  by_cases ha : a = 1
  · subst ha
    have : (μ16 sz).ι.blockOf 1 = some (1, Z.ofInt 4096) := by
      simp [μ16, MemMap.ofList, Equiv.Bridge.PtrMap.ofList, List.find?]
    rw [this] at h; cases h; exact ⟨rfl, rfl⟩
  · exfalso; revert h
    have hne : (1 == a) = false := by simpa [beq_iff_eq] using Ne.symm ha
    simp [μ16, MemMap.ofList, Equiv.Bridge.PtrMap.ofList, List.find?, hne]

/-- **Instance (`malloc` arm)**: `%p = malloc(16)` from the empty map, mapping allocation `1` to a
fresh visible heap block of 16 bytes, meets `LibSide6` (`MallocNewAt` and the fresh-heap clause). -/
theorem libSide6_malloc (s : St) (ρ' : Env) (σ' : VState) :
    LibSide6 mallocLI (string.ofString "malloc") (Equiv.Ops.MemMap.empty) s (μ16 16) l16 ρ' σ'
      { s with mem := mem16 false } := by
  refine ⟨rfl, ⟨fun _ => ?_, fun h => absurd rfl h⟩, ?_, ?_⟩
  · intro x dt fname t n anns pa h1 h2
    cases h1; cases h2
    refine ⟨Z.ofInt 4096, 1, 1, blk16 false, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, rfl,
      by simp [μ16, MemMap.ofList, Equiv.Bridge.PtrMap.ofList, List.find?], rfl, rfl,
      by decide +kernel, by decide, by decide +kernel, ?_⟩
    intro a e _ h; exact (μ16_blockOf 16 h).1
  · intro aid b base k fam _ h hk _
    obtain ⟨rfl, he⟩ := μ16_blockOf 16 h
    cases he
    change (mem16 false).meta? 1 = some k at hk
    rw [show (mem16 false).meta? 1 = some (blk16 false) from rfl] at hk
    cases hk
    exact ⟨rfl, by decide, by simp [μ16, MemMap.ofList, blk16]⟩
  · intro aid b base _ h
    obtain ⟨rfl, he⟩ := μ16_blockOf 16 h
    cases he
    rfl

/-- **Mutation (fresh-heap clause)**: the same step with the new block hidden is not `LibSide6`. -/
theorem not_libSide6_malloc_hidden (s : St) (ρ' : Env) (σ' : VState) :
    ¬ LibSide6 mallocLI (string.ofString "malloc") (Equiv.Ops.MemMap.empty) s (μ16 16) l16 ρ' σ'
      { s with mem := mem16 true } := by
  intro h
  have := (h.2.2.1 1 1 (Z.ofInt 4096) (blk16 true) .malloc rfl (by decide +kernel) rfl rfl).1
  cases this

/-- **Mutation (unnamed clause)**: the same step whose new block is marked `unnamed` (an
`unnamed_addr` constant's flag, which `Mem.malloc` never sets) is not `LibSide6`. -/
theorem not_libSide6_malloc_unnamed (s : St) (ρ' : Env) (σ' : VState) :
    ¬ LibSide6 mallocLI (string.ofString "malloc") (Equiv.Ops.MemMap.empty) s (μ16 16) l16 ρ' σ'
      { s with mem := Equiv.Ops.MemF3Examples.mem1 { blk16 false with unnamed := true } } := by
  intro h
  have := h.2.2.2 1 1 (Z.ofInt 4096) rfl (by decide +kernel)
  change (Equiv.Ops.MemF3Examples.mem1 { blk16 false with unnamed := true }).unnamedAt 1 = false
    at this
  revert this; decide +kernel

/-- **Mutation (`MallocNewAt`)**: the map records Vellvm size `8` for the request of `16`. -/
theorem not_libSide6_malloc_size (s : St) (ρ' : Env) (σ' : VState) :
    ¬ LibSide6 mallocLI (string.ofString "malloc") (Equiv.Ops.MemMap.empty) s (μ16 8) l16 ρ' σ'
      { s with mem := mem16 false } := by
  intro h
  obtain ⟨base, aid, b, k, -, -, hb, -, -, hsz, -⟩ :=
    h.2.1.1 rfl _ _ _ _ _ _ _ rfl rfl
  obtain ⟨rfl, -⟩ := μ16_blockOf 8 hb
  revert hsz; decide +kernel

/-- `memcpyI` is in `memIntrStep6_of_lib`'s class, and so meets its `hPc`. -/
theorem memcpy_memIntrClass :
    ∃ n, GlueF4.libIntr? memcpyI = some n ∧ memIntrName6 n = true :=
  ⟨_, intr_memcpy.1, memIntr_memcpy⟩

/-- **Instance** of `LibStep6`'s acts premise `ActsF6 m s`: `RelF6.Examples.actsF6_s1Act` (one
default activation, no definitions). -/
theorem libStep6_acts_s1Act :
    Equiv.Whole.RelF6.ActsF6 ({} : LLVM2Lean.IR.Module) Equiv.Whole.RelF4Examples.s1Act :=
  Equiv.Whole.RelF6.Examples.actsF6_s1Act

/-- **Mutation** of `LibStep6`'s acts premise: at a `nofree` activation (`s1nf`, where `free` is UB)
in a module without `nofree` definitions, `ActsF6` fails through its `NofreeDefs` half
(`RelF6.Examples.not_nofreeDefs_s1nf`), which `ActsF4` alone does not see. -/
theorem not_libStep6_acts_s1nf :
    ¬ Equiv.Whole.RelF6.ActsF6 ({} : LLVM2Lean.IR.Module) Equiv.Ops.HeapCallExecExamples.s1nf :=
  fun h => Equiv.Whole.RelF6.Examples.not_nofreeDefs_s1nf h.2

/-! `wild`. At `wild := true` a local may hold `wild_inside.ll`'s wildcard
`%p = inttoptr i64 %b to ptr`, Vellvm pointer `(a, none)`. **Instance**: `livePtr6_cases` reads it as
`NullOrWild6 true` (`nullOrWild6_wild`), which `liveF6_lib` carries to the next position as
`LeafProv6 true`'s third case (`leafProv6_lib_wild`). **Mutation**: at `wild := false` the same leaf
is neither (`not_nullOrWild6_false_wild`, `not_leafProv6_lib_false_wild`). -/

/-- **Instance**: the wildcard leaf is `NullOrWild6 true`. -/
theorem nullOrWild6_wild (a : Z) : Equiv.Whole.WalkOkF6.NullOrWild6 true (a, none) := .inr rfl

/-- **Mutation**: it is not `NullOrWild6 false`. -/
theorem not_nullOrWild6_false_wild (a : Z) : ¬ Equiv.Whole.WalkOkF6.NullOrWild6 false (a, none) := by
  simp [Equiv.Whole.WalkOkF6.NullOrWild6]

/-- **Instance**: the wildcard leaf is `LeafProv6 true` (`liveF6_lib`'s (L0) at `wild := true`). -/
theorem leafProv6_lib_wild (a : Z) : Equiv.Whole.RelF6.LeafProv6 true (a, none) := .inr (.inr rfl)

/-- **Mutation**: it is not `LeafProv6 false`. -/
theorem not_leafProv6_lib_false_wild (a : Z) : ¬ Equiv.Whole.RelF6.LeafProv6 false (a, none) := by
  simp [Equiv.Whole.RelF6.LeafProv6]

end Examples

end Equiv.Whole.WalkLibF6

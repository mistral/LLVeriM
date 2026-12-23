import Equiv.Whole.WalkStepF6
import Equiv.Whole.RelF4Walk
import Equiv.Ops.MemF3Examples
import Equiv.Whole.RelF6Unnamed
import Equiv.Whole.UBFreeF4ConverseAllocaRun
import Equiv.Whole.MemPtrsCodeF6
import Equiv.Whole.OsKeep4

/-!
# The per-instruction layer of F6's code step (statements)

`WalkStepF6` reduces F6's code step `RelF6Lock.WalkStep6` to six class hypotheses (`OpStep6`, …),
each `WalkStep6On` at its class. This file is the layer below them: a class hypothesis follows from
a **per-instruction simulation** `CodeStep6 P` (`walkStep6On_of_sim`), so that one instruction's
simulation at F6's invariants can be proved without rebuilding `Mid6`.

| here              | F5 original                                  | change at F6                                  |
|-------------------|----------------------------------------------|-----------------------------------------------|
| `LocalsLive6`     | `LocalsLive4.LocalsLive4`                    | a stack pointer need not be alive or framed (`StackPtr6`); `wild := true` admits a wildcard leaf and `noprov` locals (`NullOrWild6`, `RelF6.NoprovOk6`) |
| `CodeOk6A`        | `InstrF4Mem.CodeOk4A`                        | `MemF6`, `LocalsLive6`, `GlueF6Step.CodeKeep6`, only `CodeFrag4`'s leaf clause (`CodeLeaf6`, which also admits a heap block and an alive unhidden global/const block) |
| `CodeSim6A`       | `InstrF5.CodeSim5A`                          | no excused alternative (`¬ Bad6` is a premise); the ok alternative carries `Side` |
| `StepSide6`       | (`walk_ok5`'s `hF`/`hld`/`hsv`/`RootsF5Step`)| the per-instruction facts `walk_ok6` cannot derive generically |
| `CodeStep6 P`     | `walk_step5_instr_gen`'s per-instruction call | the simulation at a head of class `P`         |
| `walk_ok6`        | `WalkOkF5.walk_ok5`                          | `CodeOk6A` to `Mid6` at the next position      |
| `walkStep6On_of_sim` | `walk_step5_instr_gen`                    | `CodeStep6 P` to `WalkStep6On P`               |

**Excused heads.** `walkStep6On_of_sim` splits on `Bad6 (lower p) F x`: if it holds, the step is
`ExcusedV6` (`GlueF6Step.excusedV6_of_bad`). So `CodeStep6` receives `¬ Bad6 …` and its conclusion
has only an ok and a UB alternative. An LLVM2Lean `Outcome.NoClaim` at a head must be shown
impossible under `¬ Bad6` (it has no alternative of `WalkStep6`).

**No new premise.** `WalkStepF6`'s statements are unchanged. `walkStep6On_of_sim` concludes the
`WalkStep6On p ws m F genv o P`; its premises are `CorrWith`, `CorrP p m`, `InF6 p`,
`RunHypF6 p`, that the class has no intrinsic-call head, and the class hypothesis `CodeStep6 P`.
`opStep6`/`allocaStep6` take the same four program premises outside the class `Prop`, as
`TermStepF6.termStep6` does.

**`MemPtrsLive6` premises.** `MemPtrsLive6` is `LiveF6`'s 7th conjunct, so `walk_ok6` must keep it
across the step.
`walk_ok6` takes `MemPtrsCodeF6.MemPtrsCode6 p F`
(the preservation, `MemPtrsStepF6.memPtrsLive6_step'`'s statement) and `StoreNoBVAt F x` at its
position. `walkStep6On_of_sim` and the class lemmas above it take `MemPtrsCode6 p F` and
`MemPtrsCodeF6.StoreNoBVR6` (`StoreNoBVAt` at every `R_F6` position), and supply the per-position
fact from the `Mid6` they receive. Glue discharges both (`memPtrsLive6_step'`,
`InstrF6StoreNoBV.storeNoBVAt_of_rel`).

Status: `walk_ok6` and `walkStep6On_of_sim` are proved, with the `RecKeep6` forms
of F4's walk lemmas (section `Keep`) and `logMatch_step6`. The class lemmas `opSim6`/`allocaSim6` and
`opStep6`/`allocaStep6` are stated and proved in `OpStepF6` (same names, this namespace), after
`OpSimF6`'s per-head helpers, which import this file.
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
open Equiv.Whole.RelF4 (RootsF4 ActsF4 LocalsInLogG maskSc LeafConcl4)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (ExcusedV6 Bad6 CodeKeep6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)
open Equiv.Whole.WalkStepF6
open Equiv.Sim.InstrF3 (PtrIn NoNoprov)
open Equiv.Sim.LocalsLive4 (HeapPtr GlobalPtr GlobalsLive4)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkOkF6

/-! ## F6's locals invariant at the instruction level -/

/-- **A stack pointer at F6**: `InstrF3.LiveStackPtr` without `live = .alive` and without the frame
conjunct (`RelF6.LocalsLiveF6`'s stack disjunct): a dangling stack pointer is a value at F6, and
only its access is excluded (`¬ F6.BadDangling`, `RelF6.livePtr4_access_memF6`). -/
def StackPtr6 (μ : MemMap) (m : Mem) (p : Equiv.Bridge.VPtr) : Prop :=
  ∃ (addr : Z) (aid : N) (b : BlockId) (base : Z) (k : BlockMeta),
    p = (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧
    k.kind = .stack ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false

/-- **`LivePtr6`'s provenance-free disjunct** (`RelF6.LeafProv6`'s trick).
At `wild := false` (F6a) it is F4's:
the empty provenance (`nil_prov`, a null or integer-built pointer). At `wild := true` (F6 with
`inttoptr`) it also admits Vellvm's wildcard provenance `p.2 = none`, which `inttoptr` produces and
`EnvRel` relates to an LLVM2Lean `noprov` pointer (`PtrRel.noprovWild`). The extra disjunct makes
`true` weaker (`NullOrWild6.weaken`); at an access `F6.BadWild` excludes it. It is reducible, so at
`false` it unfolds to `p.2 = some []` and every existing use is unchanged. -/
@[reducible] def NullOrWild6 : Bool → Equiv.Bridge.VPtr → Prop
  | false, p => p.2 = some []
  | true, p => p.2 = some [] ∨ p.2 = none

/-- **A pointer F6's locals may hold** (`LocalsLive4.LivePtr4` with `StackPtr6`, and
`NullOrWild6 wild` for its `nil_prov` disjunct). At the default `wild := false` it is F6a's. It is
defined by cases on `wild` with `NullOrWild6 false p` written out as `p.2 = some []`, so that at
`false` it unfolds to today's text literally: a consumer's `rcases`, `rw [hp] at h4` or `simp at h4`
on the 4th disjunct sees `p.2 = some []`, not `NullOrWild6 false p`. -/
def LivePtr6 (μ : MemMap) (m : Mem) (p : Equiv.Bridge.VPtr) : (wild : Bool := false) → Prop
  | false => StackPtr6 μ m p ∨ HeapPtr μ m p ∨ GlobalPtr μ m p ∨ p.2 = some []
  | true => StackPtr6 μ m p ∨ HeapPtr μ m p ∨ GlobalPtr μ m p ∨ NullOrWild6 true p

/-- **F6's locals invariant** (`LocalsLive4.LocalsLive4` with `LivePtr6 … wild`). Its second
conjunct is `RelF6.NoprovOk6 wild ρ`: at `wild := false` it is `NoNoprov ρ` (by unfolding), and at
`wild := true` it is `True` (an `inttoptr` result is a `noprov` value). -/
def LocalsLive6 (μ : MemMap) (m : Mem) (ex : Option local_id) (l : local_env) (ρ : Env)
    (wild : Bool := false) : Prop :=
  (∀ x v, Maps.lookup x l = some v → ex ≠ some x → ∀ p, PtrIn p v → LivePtr6 μ m p wild) ∧
    Equiv.Whole.RelF6.NoprovOk6 wild ρ

/-- `NullOrWild6` is monotone in `wild`. -/
theorem NullOrWild6.weaken {p : Equiv.Bridge.VPtr} (h : NullOrWild6 false p) : NullOrWild6 true p :=
  .inl h

/-- `LivePtr6` is monotone in `wild` (`NullOrWild6.weaken` in the 4th disjunct). -/
theorem LivePtr6.weaken {μ : MemMap} {m : Mem} {p : Equiv.Bridge.VPtr} (h : LivePtr6 μ m p) :
    LivePtr6 μ m p true := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (NullOrWild6.weaken (p := p) h)))

/-- **The F6a locals invariant gives the F6 one** (`wild := false` to `wild := true`): each leaf by
`LivePtr6.weaken`, and `NoprovOk6 true` is `True`. -/
theorem LocalsLive6.weaken {μ : MemMap} {m : Mem} {ex : Option local_id} {l : local_env} {ρ : Env}
    (h : LocalsLive6 μ m ex l ρ) : LocalsLive6 μ m ex l ρ true :=
  ⟨fun x v hx hex p hp => (h.1 x v hx hex p hp).weaken, trivial⟩

/-- `LivePtr4` is `LivePtr6`. -/
theorem LivePtr6.of4 {μ : MemMap} {m : Mem} {p : Equiv.Bridge.VPtr}
    (h : Equiv.Sim.LocalsLive4.LivePtr4 μ m p) : LivePtr6 μ m p := by
  rcases h with ⟨addr, aid, b, base, k, hp, hb, hk, hs, -, hh, -, hpad⟩ | h | h | h
  · exact .inl ⟨addr, aid, b, base, k, hp, hb, hk, hs, hh, hpad⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **F4's locals invariant gives F6's.** -/
theorem LocalsLive6.of4 {μ : MemMap} {m : Mem} {ex : Option local_id} {l : local_env} {ρ : Env}
    (h : Equiv.Sim.LocalsLive4.LocalsLive4 μ m ex l ρ) : LocalsLive6 μ m ex l ρ :=
  ⟨fun x v hx hex p hp => LivePtr6.of4 (h.1 x v hx hex p hp), h.2⟩

/-! ## The per-instruction simulation -/

/-- **The leaf clause of `CodeFrag4`** (its third conjunct): every pointer leaf of a local of `l'`
other than `ex` is an old local's, a global's, a stack or heap block's of `s'`, or newly mapped. F6
drops `CodeFrag4`'s two fragment clauses (`nofrag` is gone). The heap kind (`loadSim6`)
covers a load of a heap pointer mapped before the step, such as
a callee's `malloc` result stored into a caller's slot: it is none of the other disjuncts. The alive,
unhidden `global`/`const` kind (`loadSim6`) covers
a loaded pointer whose allocation is logged only in `x.log` (a `GlobalConstAid` of `MemPtrsLive6` with
no `globalLogE` entry, such as an `argv` block): no invariant places it among the module's globals. -/
def CodeLeaf6 (m : Module) (μ μ' : MemMap) (s s' : St) (ex : Option local_id)
    (l l' : local_env) : Prop :=
  ∀ x v, Maps.lookup x l' = some v → ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ'.ι.blockOf aid = some (pl.blk, base)) ∨
    (∀ b base, μ'.ι.blockOf aid = some (b, base) →
      ∃ k, s'.mem.meta? b = some k ∧ (k.kind = .stack ∨ (∃ f, k.kind = .heap f) ∨
        ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false))) ∨
    μ.ι.blockOf aid = none

section Block
variable [Who]

/-- **An ok F6 code step** (`InstrF4Mem.CodeOk4A` at F6): `MemF6` for `MemF3`, `LocalsLive6` for
`LocalsLive4`, `GlueF6Step.CodeKeep6` (records up to `escaped`, for `ptrtoint`'s expose) for
`InstrF3.CodeKeep`, and `CodeLeaf6` for `CodeFrag4`. The other conjuncts are `CodeOk4A`'s. `wild` is
the form of both `LocalsLive6` and the memory lock `MemF6 … wild`; at `true` a
store may leave a wildcard pointer byte). -/
def CodeOk6A (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) (wild : Bool := false)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  μ.Le μ' ∧
  WildPairsF6.EnvRel6 wild μ'.ι (sc ++ Equiv.Corr.codeSlots pre) (Γ ++ (isp.map Inst.resultTy).toArray) l' ρ' ∧
  MemF6 μ' σ' s'.mem wild Ad ∧ LocalsLive6 μ' s'.mem ex l' ρ' wild ∧
  Equiv.Sim.InstrF3.AllocaNew μ μ' s'.mem pre l' ∧ Equiv.Sim.InstrF3.AllocaFresh μ pre l' ∧
  CodeKeep6 s.mem s'.mem pre l l' ∧ Equiv.Sim.InstrF3.VFrameStep σ σ' ∧
  Equiv.Sim.InstrF3.LFrameStep s s' ∧
  (∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
    st.1 = σ → locals st = l → globals st = genv →
    TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (r.run (kv ()) (withLocals (σ', st.2) l'))) ∧
  (∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
    (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') ∧
  CodeLeaf6 m μ μ' s s' ex l l'

/-- **F6's per-instruction simulation** (`InstrF5.CodeSim5A` at F6): an ok step (`CodeOk6A`) that
advances the internal counter by exactly `k` and meets `Side μ' l' ρ' σ' s'`, or UB on both sides. There is
no excused alternative: the caller (`walkStep6On_of_sim`) handles `Bad6` heads. So a class owner
must show, at a `¬ Bad6` head, that the step is ok or UB on **both** sides: an LLVM2Lean
`NoClaim`, or a Vellvm step that F5 excused (`ExcusedV4`'s cases), must be refuted from `¬ Bad6`
or routed to UB. -/
def CodeSim6A (k : Nat) (Side : MemMap → local_env → Env → VState → St → Prop) (cfg : SemCfg) (m : Module) (f : FnId)
    (fn : Func) (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) (wild : Bool := false)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv) : Prop :=
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk6A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' wild Ad ∧
    FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + k ∧ Side μ' l' ρ' σ' s') ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r →
      ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
        .ret [] (.error (.ub why), s'))

/-- **A run of call-free (or OS-free-call) code keeps the OS state** (`OsKeep4.os_of_codeRun` without
the module premise): if every call in the executed prefix `isp` makes no system call, a run equation
`hrun` carries `s.os.started = false` to the post-state `s'`. At a non-call head (`walk_ok6W`) the
prefix is the one instruction `[iL]`, which is not a call. -/
theorem os_of_runNoOs {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {isp : List Inst} (hisp : ∀ c, Inst.call c ∈ isp → c.callsOs = false) {o : Orc} {ρ ρ' : Env}
    {s s' : St}
    (hrun : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s')
    (hos : s.os.started = false) : s'.os.started = false := by
  have h := hrun (fun _ => ub "") .unreachable []
  obtain ⟨l, r, hr⟩ := Equiv.Whole.OsKeep4.unreachable_run cfg m f fn lb ρ' o s'
  rw [hr] at h
  have hx := Equiv.Whole.OsKeep4.keepsOs_blockStep (Equiv.Whole.OsKeep4.FixB.instsB cfg m
    (fun _ => ub "") (fun _ => keepsOs_ub _) f fn lb .unreachable (fun _ _ _ h => by cases h)
    (isp ++ []) ρ (fun c hc => hisp c (by simpa using hc)))
  rw [hx.run h]; exact hos

/-- `os_of_runNoOs` at the module's own callee `Module.call {} m` (the `DeclCallOk` form of
`CodeSim4`'s run equations, `declCallOk_self`), in a module without system calls
(`Module.noOsCalls`, so the callee keeps the OS state, `Module.call_keepsOs`). -/
theorem os_of_runNoOsM {cfg : SemCfg} {m : Module} (hm : m.noOsCalls = true) {f : FnId} {fn : Func}
    {lb : Label} {isp : List Inst} (hisp : ∀ c, Inst.call c ∈ isp → c.callsOs = false) {o : Orc}
    {ρ ρ' : Env} {s s' : St}
    (hrun : ∀ (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m (Module.call {} m) f fn lb t ρ (isp ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m (Module.call {} m) f fn lb t ρ' rest)).run o s')
    (hos : s.os.started = false) : s'.os.started = false := by
  have h := hrun .unreachable []
  obtain ⟨l, r, hr⟩ : ∃ l r, (FVM.blockStep (LLVM2Lean.IR.instsB cfg m (Module.call {} m) f fn lb
      .unreachable ρ' [])).run o s' = .ret l (r, s') := ⟨_, _, rfl⟩
  rw [hr] at h
  have hx := Equiv.Whole.OsKeep4.keepsOs_blockStep (Equiv.Whole.OsKeep4.FixB.instsB cfg m
    (Module.call {} m) (fun ct => Module.call_keepsOs {} m hm ct) f fn lb .unreachable
    (fun _ _ _ h => by cases h) (isp ++ []) ρ (fun c hc => hisp c (by simpa using hc)))
  rw [hx.run h]; exact hos

omit [Who] in
/-- **A related call makes no system call**: Corr relates a call only to a defined function, a
declaration, or a memory intrinsic (`CalleeRel`; `memIntr?` gives `memcpy`/`memmove`/`memset`), none
of which is the raw `syscall` entry (`Call.callsOs`). -/
theorem callsOs_of_instRel {m : Module} {sc : Equiv.Corr.Scope} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {iL : Inst} (hI : Equiv.Corr.InstRel m sc id ins md iL) :
    ∀ c, iL = .call c → c.callsOs = false := by
  intro c hc
  subst hc
  cases hI with
  | call hCR =>
    obtain ⟨s, -, -, hCe, -⟩ := hCR
    unfold Call.callsOs
    revert hCe; generalize c.callee = ce; intro hCe
    cases hCe with
    | defined => rfl
    | external => rfl
    | intrinsic hi =>
      unfold Equiv.Corr.memIntr? at hi
      split at hi <;> cases hi <;> rfl
  | op h => cases h

omit [Who] in
/-- Every instruction of related code is related to some Vellvm instruction, so none is a call
that makes a system call (`callsOs_of_instRel`). -/
theorem callsOs_of_codeRel {m : Module} : ∀ {sc : Equiv.Corr.Scope} {code : Equiv.Corr.VCode}
    {insts : List Inst}, Equiv.Corr.CodeRel m sc code insts → ∀ c, Inst.call c ∈ insts → c.callsOs = false := by
  intro sc code insts h
  induction h with
  | nil => intro c hc; cases hc
  | cons hI _ _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with hc | hc
    · exact callsOs_of_instRel hI c hc.symm
    · exact ih c hc

omit [Who] in
/-- **A related module makes no system call** (`Module.noOsCalls`, llvm2lean
`IR/Syntax/Builtin.lean:625-631`), given that its declarations are the pinned built-ins
(`DeclsBuiltin`: `malloc`, `free`, `puts`, `putchar`, none a POSIX entry, `Libc.Fn.callsOs`). Every
call of a block is related (`FuncRel`/`BlockRel`'s `CodeRel`), so it calls no `syscall` intrinsic
(`callsOs_of_codeRel`), and `TermRel` has no `invoke`. The F6 form of `RelF4.noOsCalls_of_setting`,
from `CorrWith` alone instead of the F4 fragment's `bodyL4?`. -/
theorem noOsCalls_of_corrWith {m : Module} {ws : List FnWit} {q : Equiv.Corr.VProg}
    (hC : CorrWith ws q m) (hB : Equiv.Corr.DeclsBuiltin m) : m.noOsCalls = true := by
  unfold Module.noOsCalls
  rw [Bool.and_eq_true]
  constructor
  · rw [Array.all_eq_true_iff_forall_mem]
    intro dc hdc
    obtain ⟨d, hd⟩ := Array.getElem?_of_mem hdc
    obtain ⟨f, hb, hf⟩ := hB d dc hd
    rw [hb]; rcases hf with rfl | rfl | rfl | rfl <;> rfl
  · rw [Array.all_eq_true_iff_forall_mem]
    intro fn hfn
    obtain ⟨k, hk⟩ := Array.getElem?_of_mem hfn
    obtain ⟨d, w, -, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hC hk
    rw [Array.all_eq_true_iff_forall_mem]
    intro b hb
    obtain ⟨l, hl⟩ := Array.getElem?_of_mem hb
    obtain ⟨-, vb, -, -, sc0, -, -, -, hCR, -, hT⟩ := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 l b hl
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [List.all_eq_true]
      intro i hi
      cases i with
      | call c => simp [callsOs_of_codeRel hCR c hi]
      | _ => rfl
    · revert hT; generalize b.term = t; generalize vb.blk_term.1.2 = vt; intro hT
      cases hT <;> rfl

end Block

/-- **The per-instruction facts of an ok step that `walk_ok6` cannot derive generically**
(`walk_ok5`'s `hF`, `hld`/`hsv` through `localsInLogG_leaf5`, and `RootsF5Step.rootsF5_step5`):
* an `alloca` head has `allocaAnnD` annotations (so no count, and `AlignInv`'s alignment);
* the step keeps `argv` (`ex`);
* the new locals and memory bytes name only logged or old allocations (`RelF4.LeafConcl4`, at
  every log `logAfter` gives);
* the malloc roots of `d` hold after the step (`RootsF4`).

`walk_ok5`'s `hld`/`hsv` (a load has `loadMdNone` metadata and a live address; a store's value and
address evaluate, and the stored bytes name no allocation) were only premises of
`WalkLeafF5.localsInLogG_leaf5`, which concludes `LeafConcl4`. At F6 the class owner proves
`LeafConcl4` itself (the third clause), so `hld`/`hsv` are not premises here: a load/store owner
discharges them inside its own `CodeStep6` proof. -/
def StepSide6 (q : mcfg dtyp) (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) (i : Equiv.Whole.RunHypF3.VInstrT)
    (ex : Option local_id) (d : VDef) (sc' : Equiv.Corr.Scope)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) : Prop :=
  (∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) → anns.all Equiv.Corr.allocaAnnD = true) ∧
  (∀ y, ex = some y → Maps.lookup y l' = Maps.lookup y (locals x.st)) ∧
  (∀ log', Equiv.Whole.RunHypF3.logAfter F i x.st (withLocals (σ', x.st.2) l') x.log log' →
    LeafConcl4 q x ex (withLocals (σ', x.st.2) l') log') ∧
  RootsF4 μ' d sc' l' ρ' s'

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The per-instruction simulation at the heads of class `P`**: at a `Mid6` position `x` that is
reachable and not `Bad6`, whose head `((id, ins), md)` satisfies `P` and is related to LLVM2Lean's
`iL` at the block's split `pre ++ _ :: c` / `isp ++ iL :: isr`, the one-instruction code step is
`CodeSim6A` with the count `(Rq6 x).length` and `StepSide6`. The binders are `MidBlockF6`'s
(`walk_ok5`'s names). `wild` (default `false`, F6a) is the locals and memory invariants' form
at both ends: the input `MemF6 … wild`/`InvF6 … wild` and the output `MemF6 … wild`/`LocalsLive6 …
wild` (`MemF6`'s lock and `LiveF6`'s `MemPtrsLive6 … wild` admit a stored `inttoptr` result at
`true`). At `true` both
are weaker, so `CodeStep6 P` does not give `CodeStep6 P true`; an F6 class with `inttoptr` heads
(`I2PSim6`) is stated at `true`. -/
def CodeStep6 (P : Equiv.Whole.RunHypF3.VInstrT → Prop) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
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
    WildPairsF6.EnvRel6 wild μ.ι (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ →
    Equiv.Whole.RelF1.FramesV genv cv.s0 st → Equiv.Whole.RelF3.FramesF3 m cl.f cl.s0 s →
    MemF6 μ st.1 s.mem wild Ad → GlobalsLive4 μ m genv s →
    s.addrs.globals = cl.s0.addrs.globals → μ.pad = Equiv.Ops.MemInvInitF4.padF4 m →
    InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem wild →
    RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s → ActsF4 s →
    LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) →
    GlueF4.MemInLogG (Equiv.Corr.lower p) x →
    GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem →
    Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem →
    OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int) →
    x.st = st → x.top.code = ((id, ins), md) :: c →
    Equiv.Whole.RelF4.isUCall ((id, ins), md) = false → GlueF4.libIntr? ((id, ins), md) = none →
    P ((id, ins), md) →
    (haveI : Who := Who.main;
      CodeSim6A (Rq x).length
        (StepSide6 (Equiv.Corr.lower p) F x ((id, ins), md) (Equiv.Corr.argvOf d) d
          (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])))
        {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] wild Ad)

end Steps

/-! ## `UnnamedOk6` at a code step

A code step maps a new aid only at an `alloca` (`InstrF3.AllocaNew`), and the aid's block is the one
LLVM2Lean's `Mem.alloca` placed (the new slot's `ValRel`), which is not `unnamed`
(`RelF6Unnamed.unnamed_alloca_new`). Every old block keeps its fixed fields (`RecKeep6.fixedKept`),
so `UnnamedOk6.step` keeps `MidBlockF6`'s conjunct. -/

section Unnamed
variable [Who]

/-- **A block newly mapped by a code step is not `unnamed`**: `AllocaNew` names an `alloca` head, whose
LLVM2Lean step is `Mem.alloca` (`alloca_of_instsB_eq`); the new slot relates the aid's pointer to
that block. -/
theorem unnamed_new_step6 {m : Module} {f : FnId} {fn : Func} {lb : Label} {b : Block}
    {ρ ρ' : Env} {o : Orc} {s s' : St} {μ μ' : MemMap} {sc sc' : Equiv.Corr.Scope} {Γ : Ctx}
    {l' : local_env} {id : instr_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {iL : Inst}
    (hI : InstRel m sc' id ins md iL)
    (hcnt : ∀ y t anns, (id, ins) = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hb : fn.blocks[lb]? = some b)
    (hrunL' : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB {} m call f fn lb t ρ' rest)).run o s')
    (hE' : EnvRel μ'.ι (sc ++ Equiv.Corr.codeSlots [((id, ins), md)]) Γ l' ρ')
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' s'.mem [((id, ins), md)] l') :
    ∀ aid b' base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b', base) →
      s'.mem.unnamedAt b' = false := by
  intro aid b' base hn hb'
  obtain ⟨y, dty, annsy, mdy, -, hmy, hly, -⟩ := hnew aid b' base hn hb'
  simp only [List.mem_singleton, Prod.mk.injEq] at hmy
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmy
  cases hI
  case alloca t cw count a _ _ hcount _ =>
    rw [hcnt y dty annsy rfl] at hcount
    cases hcount
    obtain ⟨_n1, _c1, q, _s1, hm, hstep⟩ := UBFreeF4ConverseAllocaRun.alloca_of_instsB_eq hb hrunL'
    have hρ' : ρ' = ρ.push (.ptr (.val q)) := by
      apply Array.ext_getElem?; intro k
      cases h1 : ρ'[k]? with
      | some w =>
        exact (Equiv.Whole.RelF4.env_read_of_instsB_nil (fun _ => ub "") hb (fun tm => hstep _ tm) h1).symm
      | none =>
        cases h2 : (ρ.push (.ptr (.val q)))[k]? with
        | none => rfl
        | some w =>
          rw [Equiv.Whole.RelF4.env_read_of_instsB_nil (fun _ => ub "") hb
            (fun tm => (hstep _ tm).symm) h2] at h1
          cases h1
    have hslot : (sc ++ Equiv.Corr.codeSlots [((IId y, INSTR_Alloca dty annsy), mdy)])[sc.length]? =
        some (some y) := by
      rw [List.getElem?_append_right (by simp)]; simp [Equiv.Corr.codeSlots, Equiv.Corr.slotOf]
    obtain ⟨dvx, wx, tx, hlx, hρx, -, dtx, -, hvx⟩ := hE'.2.2 _ _ hslot
    have hLs : sc.length = ρ.size := by
      have := hE'.1; rw [hρ'] at this; simp [Equiv.Corr.codeSlots] at this ⊢; omega
    rw [hρ', Array.getElem?_push, if_pos hLs] at hρx
    cases hρx
    rw [hly] at hlx; cases hlx
    generalize hw : (Val.ptr (.val q) : Val) = w at hvx
    cases hvx with
    | ptr pv pq hq =>
      cases hw
      cases hq with
      | alloc a' aid' b0 base0 hι =>
        rw [hb'] at hι; cases hι
        exact RelF6Unnamed.unnamed_alloca_new hm
    | _ => cases hw

end Unnamed

/-! ## `RecKeep6` at a walk step (helpers for `walk_ok6`)

F6's code step keeps every block record up to `escaped`, and a heap block may become `freed`
(`GlueF6Step.RecKeep6`). The F4 walk lemmas take an exact record (`RelF3.MetaKept`); these are their
F6 forms, which read only the fields that `RecKeep6` keeps: `fixed` (size, alignment, address,
kind), `hidden`, and `live` of a block that is not a heap block. -/

section Keep
open Equiv.Whole.GlueF6Step (RecKeep6)

theorem kind_eq {k k' : BlockMeta} (h : k'.fixed = k.fixed) : k'.kind = k.kind :=
  congrArg Fixed.kind h

theorem align_eq {k k' : BlockMeta} (h : k'.fixed = k.fixed) : k'.align = k.align :=
  congrArg Fixed.align h

theorem size_eq {k k' : BlockMeta} (h : k'.fixed = k.fixed) : k'.size = k.size :=
  congrArg Fixed.size h

/-- **The fields `RecKeep6` keeps** at an old block. -/
theorem rec6_get {m m' : Mem} (h : RecKeep6 m m') {b : BlockId} {k : BlockMeta}
    (hk : m.meta? b = some k) :
    ∃ k', m'.meta? b = some k' ∧ k'.fixed = k.fixed ∧ k'.hidden = k.hidden ∧
      ((∀ fam, k.kind ≠ .heap fam) → k'.live = k.live) := by
  obtain ⟨k', hk', e⟩ := h b k hk
  refine ⟨k', hk', ?_, ?_, ?_⟩
  · rcases e with e | ⟨-, -, e⟩
    · exact (congrArg BlockMeta.fixed e : _)
    · exact (congrArg BlockMeta.fixed e : _)
  · rcases e with e | ⟨-, -, e⟩
    · exact (congrArg BlockMeta.hidden e : _)
    · exact (congrArg BlockMeta.hidden e : _)
  · intro hnh
    rcases e with e | ⟨⟨fam, hf⟩, -, -⟩
    · exact (congrArg BlockMeta.live e : _)
    · exact absurd hf (hnh fam)

/-- `rec6_get` read from the new record. -/
theorem rec6_back {m m' : Mem} (h : RecKeep6 m m') {b : BlockId} {k k0 : BlockMeta}
    (hk0 : m.meta? b = some k0) (hk : m'.meta? b = some k) :
    k.fixed = k0.fixed ∧ k.hidden = k0.hidden ∧ ((∀ fam, k0.kind ≠ .heap fam) → k.live = k0.live) := by
  obtain ⟨k1, hk1, h1⟩ := rec6_get h hk0
  rw [hk] at hk1; cases hk1; exact h1

theorem nonheap_of_gc {k : BlockMeta} (h : k.kind = .global ∨ k.kind = .const) :
    ∀ fam, k.kind ≠ .heap fam := fun fam e => by rcases h with h | h <;> rw [h] at e <;> cases e

theorem nonheap_of_stack {k : BlockMeta} (h : k.kind = .stack) : ∀ fam, k.kind ≠ .heap fam :=
  fun fam e => by rw [h] at e; cases e

theorem globalConstAid_rec6 {μ μ' : MemMap} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : RecKeep6 mem mem') (h : Equiv.Whole.RelF4.GlobalConstAid μ mem aid) :
    Equiv.Whole.RelF4.GlobalConstAid μ' mem' aid := by
  obtain ⟨b, r, k, hb, hk, hkind⟩ := h
  obtain ⟨k', hk', hf, -⟩ := rec6_get hm hk
  exact ⟨b, r, k', hle.ι _ _ hb, hk', by rw [kind_eq hf]; exact hkind⟩

theorem heapAid_rec6 {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem} {aid : N} (hle : μ.Le μ')
    (hm : RecKeep6 mem mem') (hl : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (h : Equiv.Whole.RelF4.HeapAid μ x mem aid) : Equiv.Whole.RelF4.HeapAid μ' x' mem' aid := by
  obtain ⟨b, r, k, fam, hb, hk, hkind, hpad, hlog⟩ := h
  obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.mp hlog
  obtain ⟨k', hk', hf, -⟩ := rec6_get hm hk
  exact ⟨b, r, k', fam, hle.ι _ _ hb, hk', by rw [kind_eq hf]; exact hkind,
    by rw [hle.pad]; exact hpad, by rw [hl aid le hle']; rfl⟩

theorem globalsLive4_rec6 {μ μ' : MemMap} {m : Module}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {s s' : St}
    (h : GlobalsLive4 μ m genv s) (hle : μ.Le μ') (hmeta : RecKeep6 s.mem s'.mem)
    (ha : s'.addrs.globals = s.addrs.globals) : GlobalsLive4 μ' m genv s' := by
  intro g gl hg
  obtain ⟨pv, pl, hv, hl, hr, hG⟩ := h g gl hg
  refine ⟨pv, pl, hv, ha ▸ hl, ?_, ?_⟩
  · cases hr with
    | alloc a aid b base hb => exact .alloc a aid b base (hle.ι _ _ hb)
    | nullBlock a => exact .nullBlock a
    | nullBlockWild a => exact .nullBlockWild a
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl', hh, hp⟩ := hG
    obtain ⟨k', hk', hf, hhd, hlv⟩ := rec6_get hmeta hk
    exact ⟨addr, aid, b, base, k', rfl, hle.ι _ _ hb, hk', by rw [kind_eq hf]; exact hs,
      by rw [hlv (nonheap_of_gc hs)]; exact hl', by rw [hhd]; exact hh, fun o => hle.pad ▸ hp o⟩

theorem blocks_le_rec6 {m m' : Mem} (h : RecKeep6 m m') : m.blocks.size ≤ m'.blocks.size := by
  rcases Nat.eq_zero_or_pos m.blocks.size with h0 | hp
  · rw [h0]; exact Nat.zero_le _
  · have hlt : m.blocks.size - 1 < m.blocks.size := Nat.sub_lt hp Nat.one_pos
    have hk : m.meta? (m.blocks.size - 1) = some m.blocks[m.blocks.size - 1] := by
      simp [LLVM2Lean.IR.Mem.meta?, hlt]
    obtain ⟨k', hk', -⟩ := h _ _ hk
    exact Nat.le_of_pred_lt (LLVM2Lean.IR.Mem.meta?_lt hk')

theorem actsF4_rec6 {s s' : St} (h : ActsF4 s) (ha : s'.acts = s.acts) (hk : RecKeep6 s.mem s'.mem) :
    ActsF4 s' :=
  ⟨by rw [ha]; exact h.1,
    (haveI : Who := Who.main; Equiv.Ops.HeapSite.liveMarks_mono h.2 ha (blocks_le_rec6 hk))⟩

theorem constGlobals_rec6 {μ μ' : MemMap} {q : mcfg dtyp} {genv : rmap dvalue} {mem mem' : Mem}
    (h : GlueF4.ConstGlobals μ q genv mem) (hle : μ.Le μ')
    (hmapped : ∀ aid b r, μ.ι.blockOf aid = some (b, r) → ∃ k, mem.meta? b = some k)
    (hmeta : RecKeep6 mem mem')
    (hnew : ∀ aid b r, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, r) →
      ∃ k, mem'.meta? b = some k ∧ k.kind ≠ .const) :
    GlueF4.ConstGlobals μ' q genv mem' := by
  intro aid b r k hb hk hc
  cases ho : μ.ι.blockOf aid with
  | none =>
    obtain ⟨k', hk', hc'⟩ := hnew aid b r ho hb
    rw [hk] at hk'; cases hk'; exact absurd hc hc'
  | some e =>
    have he := hle.ι aid e ho
    rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmapped aid b r ho
    obtain ⟨hf, -⟩ := rec6_back hmeta hk0 hk
    exact h aid b r k0 ho hk0 (by rw [← kind_eq hf]; exact hc)

theorem stackKept_rec6 {m0 m m' : Mem} (h : Equiv.Whole.GlueF3.StackKept m0 m) (hK : RecKeep6 m m') :
    Equiv.Whole.GlueF3.StackKept m0 m' := by
  intro fr hfr b hb k hk hl hh hs
  obtain ⟨k1, hk1, hl1, hh1, hf1⟩ := h fr hfr b hb k hk hl hh hs
  obtain ⟨k2, hk2, hf2, hh2, hlv2⟩ := rec6_get hK hk1
  have hs1 : k1.kind = .stack := by rw [kind_eq hf1]; exact hs
  exact ⟨k2, hk2, by rw [hlv2 (nonheap_of_stack hs1)]; exact hl1, by rw [hh2]; exact hh1, hf2.trans hf1⟩

theorem globsKept_rec6 {m m' : Mem} (h : RecKeep6 m m') : GlueF4.GlobsKept m m' := by
  intro b k hk hg hl hh
  obtain ⟨k', hk', hf, hhd, hlv⟩ := rec6_get h hk
  exact ⟨k', hk', kind_eq hf, by rw [hlv (nonheap_of_gc hg)]; exact hl, by rw [hhd]; exact hh⟩

/-- **A code step keeps `StackVisKept6`**: `RecKeep6` keeps every record's `hidden` flag. -/
theorem stackVisKept_rec6 {m m' : Mem} (h : RecKeep6 m m') : Equiv.Whole.RelF6.StackVisKept6 m m' := by
  intro b k hk _ hh
  obtain ⟨k', hk', -, hhd, -⟩ := rec6_get h hk
  exact ⟨k', hk', by rw [hhd]; exact hh⟩

theorem blockSane4_ok6 {μ μ' : MemMap} {mem mem' : Mem} {pre : code dtyp} {l' : local_env}
    (hmap : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k)
    (hBK : Equiv.Sim.BlockSane4.BlockSane4 μ mem) (hle : μ.Le μ')
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' pre l') (hmeta : RecKeep6 mem mem') :
    Equiv.Sim.BlockSane4.BlockSane4 μ' mem' := by
  intro aid b base k hb hk
  cases h0 : μ.ι.blockOf aid with
  | none =>
    obtain ⟨-, -, -, -, k', -, -, hk', hstk, -, hh, -, -, -, -, hpos⟩ := hnew aid b base h0 hb
    rw [hk] at hk'; cases hk'
    exact ⟨hpos, fun _ _ => hh, fun _ hf => by rw [hstk] at hf; cases hf⟩
  | some e =>
    have he := hle.ι _ _ h0; rw [hb] at he; cases he
    obtain ⟨k0, hk0⟩ := hmap aid b base h0
    obtain ⟨hf, hh, -⟩ := rec6_back hmeta hk0 hk
    obtain ⟨ha, hhp, hml⟩ := hBK aid b base k0 h0 hk0
    exact ⟨by rw [align_eq hf]; exact ha,
      fun fam hfam => by rw [hh]; exact hhp fam (by rw [← kind_eq hf]; exact hfam),
      fun fam hfam => hml fam (by rw [← kind_eq hf]; exact hfam)⟩

/-- **`AlignInv` after one non-call instruction, F6** (`RelF3.alignInv_step3` with `MemF6` and
`RecKeep6`). -/
theorem alignInv_step6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (mem mem' : Mem)
    (hle : μ.Le μ')
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) → anns.all Equiv.Corr.allocaAnnD = true)
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' [i] (locals st'))
    (hmeta : RecKeep6 mem mem')
    (hAI : Equiv.Whole.GlueF3.AlignInv μ x mem) :
    Equiv.Whole.GlueF3.AlignInv μ' (RelF3.nextPos x c st' log') mem' := by
  obtain ⟨hSA, hLP, hLA⟩ := hAI
  refine ⟨?_, ?_, Equiv.Whole.RunHypF3.logAfter_aligned F i x.top.va x.st st' x.log log' hrun hlog hLA⟩
  · intro aid b base k hb hk hkind
    cases h0 : μ.ι.blockOf aid with
    | none =>
      obtain ⟨-, -, -, -, k', -, -, hk', -, -, -, -, -, -, -, hpos⟩ := hnew aid b base h0 hb
      rw [hk] at hk'; cases hk'; exact hpos
    | some e =>
      have he := hle.ι _ _ h0; rw [hb] at he; cases he
      obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
      obtain ⟨hf, -⟩ := rec6_back hmeta hk0 hk
      rw [align_eq hf]
      exact hSA aid b base k0 h0 hk0 (by rw [← kind_eq hf]; exact hkind)
  · rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
      ⟨-, rfl⟩ | ⟨y, t, anns, n, base0, aidN, -, hiy, -, -, rfl⟩
    · exact hLP
    · intro a le h
      simp only [RelF3.nextPos] at h
      by_cases ha : a = aidN
      · simp only [ha, ite_true, Option.some.injEq] at h
        subst h
        exact Equiv.Corr.alignOk_pos t (hann y t anns hiy)
      · simp only [ha, ite_false] at h
        exact hLP a le h

/-- `RelF4Walk.localsInLogG_fresh` at `MemF6`. -/
theorem localsInLogG_fresh6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {mem : Mem} (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS) (log' : N → Option Equiv.Whole.RunHypF3.LogE)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : MemF6 μ x.st.1 mem wild Ad) :
    ∀ aid, (log' aid).isSome = true → (x.log aid).isSome = true ∨
      ∀ a mb, read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a ≠
        some (mb, some aid) := by
  intro aid haid
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨-, rfl⟩ | ⟨y, t, anns, n, base, aidN, hN, -, -, -, rfl⟩
  · exact .inl haid
  · by_cases he : aid = aidN
    · subst he
      refine .inr fun a mb hr => ?_
      rcases hMF.inv.rel.bytesV a mb _ hr with ⟨aid', h1, hvo⟩ | ⟨aid', b, base', k, h1, hb, -⟩
      · cases h1; rw [hN] at hvo; exact hMF.inv.prov.fresh_not_vonly hvo
      · cases h1; rw [hN, hMF.inv.prov.fresh] at hb; cases hb
    · exact .inl (by simpa [he] using haid)

end Keep

section Log
/-- `LivePtr6 … wild` with its 4th disjunct as `NullOrWild6 wild p`, at a symbolic `wild`. -/
theorem LivePtr6.cases {wild : Bool} {μ : MemMap} {m : Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtr6 μ m p wild) :
    StackPtr6 μ m p ∨ HeapPtr μ m p ∨ GlobalPtr μ m p ∨ NullOrWild6 wild p := by
  cases wild <;> exact h

/-- `NullOrWild6 wild` is one of `RelF6.LeafProv6 wild`'s disjuncts. -/
theorem NullOrWild6.leafProv6 {wild : Bool} {p : Equiv.Bridge.VPtr} (h : NullOrWild6 wild p) :
    Equiv.Whole.RelF6.LeafProv6 wild p := by
  cases wild <;> exact .inr h

/-- An allocation pointer meets `RelF6.LeafProv6 wild`. -/
theorem leafProv6_of_aid {wild : Bool} {p : Equiv.Bridge.VPtr} {aid : N} (h : p.2 = some [aid]) :
    Equiv.Whole.RelF6.LeafProv6 wild p := by
  cases wild <;> exact .inl ⟨aid, h⟩

/-- An allocation pointer is not `NullOrWild6`. -/
theorem NullOrWild6.not_aid {wild : Bool} {a : Z} {aid : N} :
    ¬ NullOrWild6 wild ((a, some [aid]) : Equiv.Bridge.VPtr) := by
  cases wild <;> simp

open Equiv.Whole.RunHypF3 (RunsTo logAfter isCall) in
open Equiv.Whole.RelF3 in
/-- **The log lemma, F6** (`RelF4Walk.logMatch_step4` with `MemF6`, `LocalsLiveF6`/`LocalsLive6` and
`RecKeep6`): a stack leaf of `LocalsLive6` is logged, by `StackLogged`, and needs neither `live` nor a
frame. -/
theorem logMatch_step6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} (F : Equiv.Whole.RunHypF3.FTab) (μ μ' : MemMap) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (mem mem' : Mem) (ρ ρ' : Env)
    (ex : Option local_id)
    (hle : μ.Le μ')
    (hrun : RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : logAfter F i x.st st' x.log log')
    (hMF : MemF6 μ x.st.1 mem wild Ad)
    (hSL : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k →
      k.kind = .stack → (x.log aid).isSome = true)
    (hHL : Equiv.Whole.RelF4.HeapLogged μ x mem)
    (hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals st') = Maps.lookup y (locals x.st))
    (hLL : Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem wild)
    (hLL3 : LocalsLive6 μ' mem' ex (locals st') ρ' wild)
    (hnew : Equiv.Sim.InstrF3.AllocaNew μ μ' mem' [i] (locals st'))
    (hmeta : Equiv.Whole.GlueF6Step.RecKeep6 mem mem') :
    LogMatch μ' (nextPos x c st' log') mem' ∧
    Equiv.Whole.RelF6.LocalsLiveF6 μ' (nextPos x c st' log') ρ' mem' wild ∧
    (∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
      k.kind = .stack → (log' aid).isSome = true) ∧
    Equiv.Whole.RelF4.HeapLogged μ' (nextPos x c st' log') mem' := by
  have hp : Equiv.Ops.ProvBound μ x.st.1 := hMF.inv.prov
  obtain ⟨hL0, hL4, hL1, hLM⟩ := hLL
  have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
    logAfter_ext_of_new F i x.top.va x.st st' log' hLM hp hrun hlog
  -- the old entries, at `μ'` and `mem'`
  have hold : ∀ a le, x.log a = some le → ∃ b k, μ'.ι.blockOf a = some (b, le.base) ∧
      mem'.meta? b = some k ∧ le.size.toNat = μ'.size a ∧
      ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align := by
    intro a le h
    obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM a le h
    obtain ⟨k', hk', hf, -⟩ := rec6_get hmeta hk
    exact ⟨b, k', hle.ι _ _ hb, hk', hsz.trans (hle.size _ _ hb).symm,
      fun al ha hd => by rw [align_eq hf]; exact hal al ha hd⟩
  -- an allocation that `μ'` maps and `μ` does not is the `alloca`'s
  have hnewI : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
      ∃ (y : local_id) (dt : dtyp) (anns : List (annotation dtyp)) (k : BlockMeta),
        i.1 = (IId y, INSTR_Alloca dt anns) ∧
        Maps.lookup y (locals st') = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
        mem'.meta? b = some k ∧
        μ'.size aid = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp dt).toNat ∧
        (Equiv.Whole.RunHypF3.declAlign dt anns).toNat ∣ k.align := by
    intro aid b base h0 h1
    obtain ⟨y, dt, anns, md, k, hm, hlk, hk, -, -, -, -, -, hsz, hal, -⟩ := hnew aid b base h0 h1
    simp only [List.mem_singleton] at hm
    exact ⟨y, dt, anns, k, by rw [← hm], hlk, hk, hsz, hal⟩
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨hna, rfl⟩ | ⟨y, t, anns, n, base0, aidN, haid, hiy, hc, hlky, rfl⟩
  · -- not an `alloca`: the log is unchanged, and `μ'` maps nothing new
    have hnone : ∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) → False :=
      fun aid b base h0 h1 => by
        obtain ⟨y, dt, anns, -, hiy, -⟩ := hnewI aid b base h0 h1
        exact hna y dt anns hiy
    have hLM' : LogMatch μ' (nextPos x c st' x.log) mem' := fun a le h => hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → (x.log aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none => exact (hnone aid b base h0 hb).elim
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        obtain ⟨hf, -⟩ := rec6_back hmeta hk0 hk
        exact hSL aid b base k0 h0 hk0 (by rw [← kind_eq hf]; exact hkind)
    have hHL' : Equiv.Whole.RelF4.HeapLogged μ' (nextPos x c st' x.log) mem' := by
      intro aid b base k fam hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none => exact (hnone aid b base h0 hb).elim
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        obtain ⟨hf, hh, -⟩ := rec6_back hmeta hk0 hk
        obtain ⟨hl0, hh0, ha0, hs0⟩ := hHL aid b base k0 fam h0 hk0 (by rw [← kind_eq hf]; exact hkind)
        rw [hle.size _ _ h0]
        exact ⟨hl0, by rw [hh]; exact hh0, by rw [align_eq hf]; exact ha0, by rw [size_eq hf]; exact hs0⟩
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL', hHL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases LivePtr6.cases (hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv)) with
          ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact h.leafProv6
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg | hh |
          ⟨le, b, k, hl, hb, hk, h2, h3, h4, h5⟩
        · exact .inl (globalConstAid_rec6 hle hmeta hg)
        · exact .inr (.inl (heapAid_rec6 hle hmeta (Equiv.Whole.RunHypF3.LogExt.refl _) hh))
        · obtain ⟨k', hk', hf, hhd, -⟩ := rec6_get hmeta hk
          exact .inr (.inr ⟨le, b, k', hl, hle.ι _ _ hb, hk', by rw [hhd]; exact h2,
            by simp [BlockMeta.readOnly, kind_eq hf, h4], by rw [kind_eq hf]; exact h4,
            by rw [hle.pad]; exact h5⟩)
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases LivePtr6.cases (hLL3.1 z v hz hz' _ hpa) with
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
        · exact absurd h NullOrWild6.not_aid
  · -- an `alloca` of `y`: the fresh id `aidN` is logged
    have hn1 : n = 1 := by
      have := hcnt y t anns hiy
      simpa [Equiv.Whole.RunHypF3.AllocaCount, this] using hc
    subst hn1
    have hfresh : μ.ι.blockOf aidN = none := by rw [haid]; exact hp.fresh
    have hlogN : x.log aidN = none := by rw [haid]; exact hLM.fresh hp
    have hyex : ex ≠ some y := by
      intro he
      have hv := hex y he
      rw [hlky] at hv
      rcases hL1 y _ hv.symm aidN (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with
        ⟨b, r, k, hb, -⟩ | ⟨b, r, k, fam, hb, -⟩ | ⟨le, -, -, hl, -⟩
      · rw [hfresh] at hb; cases hb
      · rw [hfresh] at hb; cases hb
      · rw [hlogN] at hl; cases hl
    obtain ⟨bN, kN, hbN, hkN, hszN, halN⟩ :
        ∃ b k, μ'.ι.blockOf aidN = some (b, base0) ∧ mem'.meta? b = some k ∧
          μ'.size aidN = (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t).toNat ∧
          (Equiv.Whole.RunHypF3.declAlign t anns).toNat ∣ k.align := by
      have hleaf : ∃ (aid' : N) (b : BlockId) (base : Z),
          ((base0, some [aidN]) : Equiv.Bridge.VPtr).2 = some [aid'] ∧
          μ'.ι.blockOf aid' = some (b, base) := by
        rcases LivePtr6.cases (hLL3.1 y _ hlky hyex _ .base) with
          ⟨addr, aid', b, base, k, he, hb, -⟩ | ⟨addr, aid', b, base, k, fam, he, hb, -⟩ |
          ⟨addr, aid', b, base, k, he, hb, -⟩ | h
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · exact ⟨aid', b, base, by rw [he], hb⟩
        · exact absurd h NullOrWild6.not_aid
      obtain ⟨aid', b, base, he2, hb⟩ := hleaf
      have he3 := List.head_eq_of_cons_eq (Option.some.inj he2)
      subst he3
      obtain ⟨y', dt, anns', k', hiy', hlk', hk', hsz, hal⟩ := hnewI aidN b base hfresh hb
      rw [hiy] at hiy'
      simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
      obtain ⟨rfl, rfl, rfl⟩ := hiy'
      rw [hlky] at hlk'
      simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hlk'
      obtain ⟨rfl, -⟩ := hlk'
      exact ⟨b, k', hb, hk', hsz, hal⟩

    have hLM' : LogMatch μ' (nextPos x c st' (fun a => if a = aidN then
        some ⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
          Equiv.Whole.RunHypF3.declAlign t anns⟩ else x.log a)) mem' := by
      intro a le h
      change (if a = aidN then _ else x.log a) = some le at h
      by_cases ha : a = aidN
      · subst ha
        simp only [ite_true, Option.some.injEq] at h
        subst h
        refine ⟨bN, kN, hbN, hkN, ?_, fun al _ hd => Nat.dvd_trans hd halN⟩
        rw [hszN]
        show (N.mul 1 _).toNat = _
        rw [Equiv.Bridge.Num.N_mul_toNat]
        exact Nat.one_mul _
      · simp only [ha, ite_false] at h
        exact hold a le h
    have hSL' : ∀ aid b base k, μ'.ι.blockOf aid = some (b, base) → mem'.meta? b = some k →
        k.kind = .stack → ((fun a => if a = aidN then
          some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
            Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)
          aid).isSome = true := by
      intro aid b base k hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none =>
        obtain ⟨y', dt, anns', -, hiy', hlk', -⟩ := hnewI aid b base h0 hb
        rw [hiy] at hiy'
        simp only [Prod.mk.injEq, instr_id.IId.injEq, instr.INSTR_Alloca.injEq] at hiy'
        obtain ⟨rfl, rfl, rfl⟩ := hiy'
        rw [hlky] at hlk'
        simp only [Option.some.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at hlk'
        obtain ⟨-, rfl⟩ := hlk'
        simp
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        obtain ⟨hf, -⟩ := rec6_back hmeta hk0 hk
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp
          (hSL aid b base k0 h0 hk0 (by rw [← kind_eq hf]; exact hkind))
        rw [hext aid le hl]; rfl
    have hHL' : Equiv.Whole.RelF4.HeapLogged μ' (nextPos x c st' (fun a => if a = aidN then
        some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
          Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)) mem' := by
      intro aid b base k fam hb hk hkind
      cases h0 : μ.ι.blockOf aid with
      | none =>
        obtain ⟨-, -, -, -, k', -, -, hk', hks, -⟩ := hnew aid b base h0 hb
        rw [hk] at hk'; cases hk'; rw [hkind] at hks; cases hks
      | some e =>
        have he := hle.ι _ _ h0; rw [hb] at he; cases he
        obtain ⟨k0, hk0⟩ := hMF.inv.rel.mapped aid b base h0
        obtain ⟨hf, hh, -⟩ := rec6_back hmeta hk0 hk
        obtain ⟨hlog0, hh0, ha0, hs0⟩ := hHL aid b base k0 fam h0 hk0 (by rw [← kind_eq hf]; exact hkind)
        obtain ⟨le, hl⟩ := Option.isSome_iff_exists.mp hlog0
        rw [hle.size _ _ h0]
        refine ⟨?_, by rw [hh]; exact hh0, by rw [align_eq hf]; exact ha0, by rw [size_eq hf]; exact hs0⟩
        show ((fun a => if a = aidN then
          some (⟨base0, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t,
            Equiv.Whole.RunHypF3.declAlign t anns⟩ : Equiv.Whole.RunHypF3.LogE) else x.log a)
          aid).isSome = true
        rw [hext aid le hl]; rfl
    refine ⟨hLM', ⟨?_, hLL3.2, ?_, hLM'⟩, hSL', hHL'⟩
    · intro z v hz p hpv
      by_cases hz' : ex = some z
      · exact hL0 z v (by rw [← hex z hz']; exact hz) p hpv
      · rcases LivePtr6.cases (hLL3.1 z v hz hz' p (ptrIn_of_mem_dvPtrs hpv)) with
          ⟨addr, aid, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, -, he, -⟩ | ⟨addr, aid, -, -, -, he, -⟩ | h
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact leafProv6_of_aid (aid := aid) (by rw [he])
        · exact h.leafProv6
    · intro z v hz aid ha
      by_cases hz' : ex = some z
      · rcases hL1 z v (by rw [← hex z hz']; exact hz) aid ha with hg | hh |
          ⟨le, b, k, hl, hb, hk, h2, h3, h4, h5⟩
        · exact .inl (globalConstAid_rec6 hle hmeta hg)
        · exact .inr (.inl (heapAid_rec6 hle hmeta hext hh))
        · obtain ⟨k', hk', hf, hhd, -⟩ := rec6_get hmeta hk
          exact .inr (.inr ⟨le, b, k', hext aid le hl, hle.ι _ _ hb, hk', by rw [hhd]; exact h2,
            by simp [BlockMeta.readOnly, kind_eq hf, h4], by rw [kind_eq hf]; exact h4,
            by rw [hle.pad]; exact h5⟩)
      · obtain ⟨a0, hpa⟩ := ptrIn_of_mem_dvAids ha
        rcases LivePtr6.cases (hLL3.1 z v hz hz' _ hpa) with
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
        · exact absurd h NullOrWild6.not_aid

end Log


/-! ## From the per-instruction simulation to `WalkStep6On` -/

section Walk
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The ok branch at any `wild`**: `walk_ok6` with the block invariant
`InvF6 … wild`, the step `CodeOk6A … wild` and the result `Mid6 … wild`. At `wild := true` the locals
may hold `inttoptr` results (`LivePtrW6 true`, `NoprovOkL6 true`), and the memory-pointer premise is
`MemPtrsCode6 p F wild`. `CodeStep6` is not monotone in `wild` (its `InvF6` premise and its `CodeOk6A`
conclusion both change), so the proof is stated here once, over any `wild`, and `walk_ok6` is its
`wild := false` instance. The `LocalsLiveF6 … wild` conjunct of the result comes from `CodeOk6A`'s
`LocalsLive6 … wild` (`LeafProv6 true` admits `p.2 = none`; `NoprovOk6 true` is `True`); every other
conjunct is `walk_ok6`'s, and RootsF4 / the aid-indexed clauses read no wild leaf.
The run hypothesis is `RunHypF6X Adm p` at any `Adm`: the
proof never reads it, and the aa route has `Adm := AddrAdmissibleAA p`. -/
theorem walk_ok6W {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    (hB : ¬ Bx x) (hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x)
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
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : RelF6.ActsF6 m s)
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hCG : GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq o x (FVM.HasTicks.tick s .int))
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false)
    (hli : GlueF4.libIntr? ((id, ins), md) = none)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk6A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s' wild Ad)
    (htk : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (Rq x).length)
    (hside : StepSide6 (Equiv.Corr.lower p) F x ((id, ins), md) (Equiv.Corr.argvOf d) d
      (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) μ' l' ρ' σ' s')
    (hos : s.os.started = false) :
    ∃ x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad) := by
  letI : Who := Who.main
  obtain ⟨hpc, -, hpt, hst⟩ := hpos x rfl
  have hnc' : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs := by
    intro dt fv args anns obs h; subst h
    simp only [Equiv.Whole.RelF4.isUCall] at hnc
    simp only [GlueF4.libIntr?] at hli
    rw [hli] at hnc; cases hnc
  let i : Equiv.Whole.RunHypF3.VInstrT := ((id, ins), md)
  have hi : Equiv.Whole.RunHypF3.isCall i = false := by
    cases ins with
    | INSTR_Call fv args anns obs => obtain ⟨dt, f⟩ := fv; exact absurd rfl (hnc' dt f args anns obs)
    | _ => rfl
  have hcI : ∀ c, iL ≠ .call c := by
    intro c hc'; subst hc'
    cases hI with
    | call => exact absurd rfl (hnc' _ _ _ _ _)
    | op hx => cases hx
  obtain ⟨hle, hE', hMF', hLL', hnew, -, hK, hVF, hLF, hrunI, hrunL', hCF⟩ := hok
  let st' : FusedS := withLocals (σ', st.2) l'
  have hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st' := by
    intro T O r _ k
    have h := hrunI r x.top.va k x.st (by rw [hst]) (by rw [hst]) (by rw [hst]; exact hFV.2.1)
    rw [hst] at h ⊢
    simpa [denote_code_cons, bind_bind, i, st'] using h
  have hann : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      anns.all Equiv.Corr.allocaAnnD = true := hside.1
  have hcnt : ∀ y t anns, i.1 = (IId y, INSTR_Alloca t anns) →
      Vellvm.Utils.ListUtil.find_option ann_num_elements anns = none :=
    fun y t anns h => Equiv.Corr.count_none_of_allocaAnnD (hann y t anns h)
  obtain ⟨log', hlog⟩ := Equiv.Whole.RelF3.logAfter_exists F i x.top.va x.st st' x.log hrun hcnt
  obtain ⟨-, hSeg, hPos⟩ := Equiv.Whole.RelF3.prefix_pos3 (Equiv.Corr.lower p) F x i c st' log' hcode hi
    hrun hlog
  have hMFx : MemF6 μ x.st.1 s.mem wild Ad := by rw [hst]; exact hMF
  have hmeta : Equiv.Whole.GlueF6Step.RecKeep6 s.mem s'.mem := hK.2.1
  obtain ⟨hLive, hSK, hFK, hCK0, hBK0⟩ := hinv
  have hex : ∀ y, Equiv.Corr.argvOf d = some y →
      Maps.lookup y (locals st') = Maps.lookup y (locals x.st) := by
    intro y hy
    have := hside.2.1 y hy
    simpa [st'] using this
  have hside3 : ∀ log'', Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log'' →
      LeafConcl4 (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) st' log'' := by
    intro log'' h
    have := hside.2.2.1 log''
    rw [hst] at this h
    exact this h
  obtain ⟨hLM', hLL'', hSL', hHL'⟩ := logMatch_step6 F μ μ' x i c st' log' s.mem s'.mem ρ ρ'
    (Equiv.Corr.argvOf d) hle hrun hlog hMFx hLive.2.1 hLive.2.2.1 hcnt hex hLive.1 hLL' hnew hmeta
  have hAI' := alignInv_step6 F μ μ' x i c st' log' s.mem s'.mem hle hrun hlog hMFx hann hnew
    hmeta hLive.2.2.2.2.2.1
  have hLx : x.top.va = cv.va := hS.2.1.symm
  have hAs' : s'.addrs = s.addrs := Equiv.Ops.AddrsKeep.addrs_of_instsB_eq' hcI hb hrunL'
  have hGL' : GlobalsLive4 μ' m genv s' :=
    globalsLive4_rec6 hGL hle hmeta (congrArg (·.globals) hAs')
  have hNI : GlueF4.NoLibHead (Equiv.Corr.lower p) x := by
    intro i' c' h; rw [hcode] at h; cases h
    refine ⟨hli, ?_⟩
    unfold GlueF4.libIO?; split
    · rename_i dt _ args anns obs heq; exact absurd heq (hnc' dt _ args anns obs)
    · rfl
  have hVS1 : VStep6 (Equiv.Corr.lower p) F x (Equiv.Whole.RelF3.nextPos x c st' log') :=
    ⟨.inl ⟨Equiv.Whole.RunHypF3.VStep.instr x.top i c x.callers x.st st' x.log log' hcode hi hrun hlog,
      hNI, Equiv.Whole.RunHypF3.callPin_of_not_call fun i' c' h => by rw [hcode] at h; cases h; exact hi⟩,
      by simp only [Equiv.Whole.RelF3.nextPos, st', hst]; rfl⟩
  have hext : Equiv.Whole.RunHypF3.LogExt x.log log' :=
    Equiv.Whole.RelF3.logAfter_ext_of_new F i x.top.va x.st st' log' hLive.1.2.2.2 hMFx.inv.prov hrun hlog
  refine ⟨Equiv.Whole.RelF3.nextPos x c st' log', hle, .step hVS1 (.refl _), rfl, hext, rfl,
    hSeg cv hS, ?_⟩
  have hos' : s'.os.started = false :=
    os_of_runNoOs (isp := [iL]) (fun c' hc' => absurd (List.mem_singleton.1 hc').symm (hcI c'))
      hrunL' hos
  refine ⟨lb, isp ++ [iL], ρ', s', ⟨b, vb, sc0, pre ++ [i], c, isr, st', hb, hvb, hcur, hsc,
    by rw [hcodeV]; simp [i], by rw [hins]; simp, ?_, ?_, ?_, ?_, ?_, hMF', hGL',
    by rw [hAs']; exact hAd, hle.pad.trans hPd, ?_, ?_, ?_, ?_,
    by simpa [Equiv.Whole.RelF3.nextPos, st', i] using hside.2.2.2,
    ⟨actsF4_rec6 hAc.1 hLF.2.2.1 hmeta, RelF6.NofreeDefs.of_acts_eq hAc.2 hLF.2.2.1⟩, ?_, ?_, ?_⟩, hos'⟩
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
      have hfe : cl.fn = fn := by rw [hH.1] at hfn; exact Option.some.inj hfn
      subst hfe
      have hnaI : Equiv.Corr.isAllocaL iL = false := by
        cases hx : Equiv.Corr.isAllocaL iL
        · rfl
        · exfalso
          have : Equiv.Corr.hasAllocaL cl.fn = true :=
            List.any_eq_true.2 ⟨b, Array.mem_toList_iff.2 (Array.mem_of_getElem? hb),
              List.any_eq_true.2 ⟨iL, by rw [hins]; simp, hx⟩⟩
          rw [this] at hna; cases hna
      have hfr := Equiv.Whole.RelF3.frames_of_instsB_eq hcI hnaI hb hrunL'
      exact ⟨fr1, frs1, hfr.trans e1, hbl⟩
  · refine ⟨⟨hLL'', hSL', hHL', ?_, hMF'.padG, hAI',
      hMPS hR hVS1 hSB hLive.1 hLive.2.2.2.1 ?_ ?_ hle
        (fun b k hk => (rec6_get hmeta hk).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (globsKept_rec6 hmeta) hext hLive.2.2.2.2.2.2⟩, stackKept_rec6 hSK hmeta,
      hFK.trans hmeta.fixedKept, ⟨?_, hCK0.2.1.trans (globsKept_rec6 hmeta),
        hCK0.2.2.trans hFK (stackVisKept_rec6 hmeta)⟩,
      blockSane4_ok6 hMF.inv.rel.mapped hBK0 hle hnew hmeta⟩
    · intro j v hv hej aid ha hgc
      have hv' : Maps.lookup j l' = some v := by simpa [Equiv.Whole.RelF3.nextPos, st'] using hv
      obtain ⟨p, hp, hpa⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids ha
      obtain ⟨b', r, k', hb', hk', hg⟩ := hgc
      rcases LivePtr6.cases (hLL'.1 j v hv' hej p (Equiv.Whole.LiveBridgeF3.ptrIn_of_mem_dvPtrs hp)) with
        ⟨addr, aid', b0, base, k, rfl, hb0, hk, hs, -⟩ |
        ⟨addr, aid', b0, base, k, fam, rfl, hb0, hk, hs, -⟩ |
        ⟨addr, aid', b0, base, k, rfl, hb0, hk, -, hlive, hhid, hpad⟩ | h0
      · simp at hpa; subst hpa
        rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
      · simp at hpa; subst hpa
        rw [hb0] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; simp at hg
      · simp at hpa; subst hpa
        exact ⟨b0, base, k, hb0, hk, hlive, hhid, hpad⟩
      · exact absurd (show NullOrWild6 wild ((p.1, some [aid]) : Equiv.Bridge.VPtr) by
          rw [← hpa]; exact h0) NullOrWild6.not_aid
    · intro i hi
      exact ⟨d, List.mem_of_getElem? hH.2.1, hS.1.symm.trans hH.2.2.2.2.1, hi⟩
    · intro g hg gv hgv
      obtain ⟨pv, hpv, hGP⟩ := Equiv.Sim.TermF4Edge.genv_global hC hGL hg
      rw [hst, hFV.2.1, hpv] at hgv
      exact ⟨pv, (Option.some.inj hgv).symm, hGP⟩
    · first | rfl | exact hCK0.1 | simp [StG.setMem]
  · intro X; rw [hrunL X]; exact hrunL' (GlueF4.declFix m X) b.term isr
  · refine Nat.le_trans ?_ hfuel
    simp only [Equiv.Whole.RelF1.nCalls, List.filter_cons]
    split <;> simp
  · intro y hy; cases hy
    have := hPos _ rfl
    rwa [hpc, hpt] at this
  · intro y hy; cases hy
    obtain ⟨hleaf, hbyte⟩ := hside3 log' hlog
    exact Equiv.Whole.RelF4.localsInLogG_step4 x c st' log' (by rw [hst]; first | rfl | simp [st', withLocals, globals]) hext
      (localsInLogG_fresh6 F x i st' log' hrun hlog hMFx) hleaf hbyte hLG.1 hLG.2
  · refine constGlobals_rec6 hCG hle hMF.inv.rel.mapped hmeta ?_
    intro aid b' r hn hb'
    obtain ⟨-, -, -, -, k, -, -, hk, hks, -⟩ := hnew aid b' r hn hb'
    exact ⟨k, hk, by rw [hks]; decide⟩
  · refine ⟨fun x' hx' => ?_, by rw [htk]; exact Equiv.Whole.F6.oracleFrom6_step hT hVS1⟩
    cases hx'
    have hUO' := RelF6Unnamed.UnnamedOk6.step hUO hMF.inv.rel.mapped hle hmeta.fixedKept
      (unnamed_new_step6 hI (fun y t anns h => hcnt y t anns h) hb
        (fun call t rest => by simpa using hrunL' call t rest) hE'.toEnvRel hnew)
    exact RelF6Unnamed.UnnamedOk6.of_genv hUO'
      (by simp only [Equiv.Whole.RelF3.nextPos, st', withLocals, hst])

/-- **The ok branch at F6** (`WalkOkF5.walk_ok5` at F6): an ok one-instruction step (`CodeOk6A`)
whose counter advances by the head's requests and that meets `StepSide6` gives `Mid6` at the next
position `x'`, reached by `VSteps6`. The premises are `walk_ok5`'s at `MemF6`/`InvF6`/`OracleFrom6`,
with `hF`/`hld`/`hsv` replaced by `StepSide6` and `hD`/`hL` by `CorrP p m`, `InF6 p`, `RunHypF6 p`.
At the default request map `Rq6` only; a producer at another `Rq` uses the `W` bridge at
`wild := false` (`walk_ok6W`/`walkStep6On_of_simW` are at `{Rq}`). -/
theorem walk_ok6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl) (hS : SegAt F cv x)
    (hG : GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0)
    (hGLog : GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem)
    (hLib : LibTable (Equiv.Corr.lower p) F genv) (hR : Reach6 p F x)
    (hB : ¬ Bad6 (Equiv.Corr.lower p) F x) (hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x)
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
    (hMF : MemF6 μ st.1 s.mem) (hGL : GlobalsLive4 μ m genv s)
    (hAd : s.addrs.globals = cl.s0.addrs.globals) (hPd : μ.pad = Equiv.Ops.MemInvInitF4.padF4 m)
    (hinv : InvF6 μ (Equiv.Corr.argvOf d) x cl ρ s.mem)
    (hrunL : ∀ X, cl.run X = (haveI : Who := Who.main;
      blockStep (instsB {} m (GlueF4.declFix m X) cl.f cl.fn lb b.term ρ (iL :: isr))).run o s)
    (hfuel : Equiv.Whole.RelF1.nCalls (((id, ins), md) :: c) ≤ cl.fuel)
    (hpos : Equiv.Whole.RelF3.PosAt (some x) vb.blk_id (((id, ins), md) :: c) vb.blk_term st)
    (hRt : RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (locals st) ρ s) (hAc : RelF6.ActsF6 m s)
    (hLG : LocalsInLogG (Equiv.Corr.lower p) x (Equiv.Corr.argvOf d) ∧
      GlueF4.MemInLogG (Equiv.Corr.lower p) x)
    (hCG : GlueF4.ConstGlobals μ (Equiv.Corr.lower p) genv s.mem)
    (hUO : Equiv.Whole.RelF6.UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem)
    (hT : OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x (FVM.HasTicks.tick s .int))
    (hcode : x.top.code = ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false)
    (hli : GlueF4.libIntr? ((id, ins), md) = none)
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (hok : haveI : Who := Who.main;
      CodeOk6A {} m cl.f cl.fn lb o genv μ
        (maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre))
        (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
        (Equiv.Corr.argvOf d) (locals st) ρ st.1 s [((id, ins), md)] [iL] μ' l' ρ' σ' s')
    (htk : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + (Rq6 x).length)
    (hside : StepSide6 (Equiv.Corr.lower p) F x ((id, ins), md) (Equiv.Corr.argvOf d) d
      (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((id, ins), md)])) μ' l' ρ' σ' s')
    (hos : s.os.started = false) :
    ∃ x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl :=
  walk_ok6W p ws m F genv o (wild := false) hC hP hF6 hrun hMPS hH hS hG hGLog hLib hR hB hSB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL hfuel hpos hRt hAc hLG hCG hUO hT hcode hnc hli hok htk hside hos

/-- **A class hypothesis from the per-instruction simulation** (`walk_step5_instr_gen`): a
`Bad6` head is `ExcusedV6`; otherwise `CodeStep6 P` gives the ok step (then `walk_ok6`) or UB. The
class `P` has no intrinsic-call head (`hPc`): those step through `LibCallStep`, whose glue is
`walk_step6_lib'` (MemIntrStep6) and its malloc/free twin (OtherIntrStep6). The
conclusion is `WalkStepF6`'s `WalkStep6On P`. `hMPS`/`hSBR` are the `MemPtrsLive6`
premises (module docstring); glue discharges them.
At the default request map `Rq6` only; a producer at another `Rq` uses the `W` bridge at
`wild := false` (`walk_ok6W`/`walkStep6On_of_simW` are at `{Rq}`). -/
theorem walkStep6On_of_sim (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) (h : CodeStep6 p ws m F genv o P) :
    WalkStep6On p ws m F genv o P := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM i c hcode hnc hPi
  by_cases hB : Bad6 (Equiv.Corr.lower p) F x
  · exact .inr (.inr (GlueF6Step.excusedV6_of_bad hS hB))
  have hli := hPc i hPi
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x :=
    hSBR ⟨hS, d, w, hH, hG, hGLog, hLib, .inr hM⟩
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  rcases h hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc.1
      (hLG x rfl).1 (hLG x rfl).2 hCG (hUO x rfl) hT hst hcode hnc hli hPi with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', hV, hLub⟩
  · obtain ⟨x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩ := walk_ok6 p ws m F genv o hC hP hF6 hrun hMPS hH hS
      hG hGLog hLib hR hB hSB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL
      hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside hos
    exact .inl ⟨μ', x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'

/-- **A class hypothesis at any `wild`**: `walkStep6On_of_sim` with
`CodeStep6 P wild` → `WalkStep6On P wild`, through `walk_ok6W`. This is the interface for the class
proofs: each class proves `CodeStep6 p ws m F genv o P true` (as `PtrOpI2PF6`'s
`ptrOpSimF6` does for the `inttoptr` heads), and this lemma turns it into its `WalkStep6On … true`
(`OpStep6 … true`, …), which `WalkStepF6.walk_step6` assembles into `WalkStep6 … true`. The proof is
`walkStep6On_of_sim`'s with `walk_ok6W` for `walk_ok6`. Stated for every `Rq`, address agreement `Ad`
and excuse predicate `Bx` (no `AdCarry`: the proof
never reads `MemF6`'s `addr`); a `Bx` head is excused at itself. -/
theorem walkStep6On_of_simW {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    {Bx : VPos → Prop} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F wild)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o wild (Rq := Rq) (Ad := Ad))
    {P : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPc : ∀ i, P i → GlueF4.libIntr? i = none) (h : CodeStep6 p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hM i c hcode hnc hPi
  by_cases hB : Bx x
  · exact .inr (.inr ⟨x, .refl x, hS, hB⟩)
  have hli := hPc i hPi
  have hSB : Equiv.Whole.MemPtrsCodeF6.StoreNoBVAt F x :=
    hSBR ⟨hS, d, w, hH, hG, hGLog, hLib, .inr hM⟩
  obtain ⟨lb, isp, ρ, s, ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩, hos⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI hmd hCR' =>
  rename_i iL isr'
  rcases h hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc.1
      (hLG x rfl).1 (hLG x rfl).2 hCG (hUO x rfl) hT hst hcode hnc hli hPi with
    ⟨μ', l', ρ', σ', s', hok, htk, hside⟩ | ⟨msg, why, s', hV, hLub⟩
  · obtain ⟨x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩ := walk_ok6W p ws m F genv o hC hP hF6 hrun hMPS hH hS
      hG hGLog hLib hR hB hSB hb hvb hcur hsc hcodeV hins hI hCR' hrunV hFV hFL hMF hGL hAd hPd hinv hrunL
      hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside hos
    exact .inl ⟨μ', x', hμ, hVS, hcal, hlog, hc', hS', hM'⟩
  · refine Or.inr (Or.inl ⟨msg, why, s', fun r hr hU hI k => ?_, fun X => ?_⟩)
    · have h1 := hrunV r hr k
      have h2 := hV r hU hI cv.va
        (fun _ => ITree.bind (ITree.bind (denote_code c cv.va) (fun _ => denote_terminator vb.blk_term)) k)
        st rfl rfl hFV.2.1
      refine h1.trans ?_
      simpa [denote_code_cons, bind_bind] using h2
    · rw [hrunL X]; exact hLub (GlueF4.declFix m X) b.term isr'

end Walk

/-! ## The `op` and `alloca` classes -/

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- A head of class other than `call` is not an intrinsic call. -/
theorem libIntr_none_of_cls {i : Equiv.Whole.RunHypF3.VInstrT} {k : Cls6} (h : cls6 i.1.2 = k)
    (hk : k ≠ .call) : GlueF4.libIntr? i = none := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn args anns obs => simp [cls6] at h; exact absurd h.symm hk
  | _ => rfl

end Classes

/-! ## Rule 6

`LocalsLive6` is the one invariant of this file that differs from F5's. **Instance**: a pointer into
a freed stack block is a `StackPtr6` (`dangling_stackPtr6`): F6 lets a local hold it. **Mutation**:
F4's `LiveStackPtr` rejects the same pointer (`dangling_not_liveStackPtr`), and `StackPtr6`
rejects a pointer into a heap block (`heap_not_stackPtr6`) or a hidden one (`hidden_not_stackPtr6`). -/

section Examples
open Equiv.Ops.MemF3Examples (blk mem1 μAt)

/-- A freed 4-byte stack block. -/
def freedStack : BlockMeta := { blk .stack with live := .freed }

/-- **Instance**: a dangling stack pointer is a `StackPtr6`. -/
theorem dangling_stackPtr6 : StackPtr6 (μAt 4096) (mem1 freedStack) (4096, some [1]) :=
  ⟨4096, 1, 1, Z.ofInt 4096, freedStack, rfl, by decide +kernel, rfl, rfl, rfl, fun _ => rfl⟩

/-- **Mutation (F4)**: `InstrF3.LiveStackPtr` rejects it (the block is not alive). -/
theorem dangling_not_liveStackPtr :
    ¬ Equiv.Sim.InstrF3.LiveStackPtr (μAt 4096) (mem1 freedStack) (4096, some [1]) := by
  rintro ⟨a, aid, b, base, k, hp, hb, hk, -, hl, -⟩
  cases hp
  have : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel
  rw [this] at hb; cases hb
  cases hk; cases hl

/-- **Mutation (kind)**: a pointer into a heap block is not a `StackPtr6`. -/
theorem heap_not_stackPtr6 :
    ¬ StackPtr6 (μAt 4096) (mem1 (blk (.heap .malloc))) (4096, some [1]) := by
  rintro ⟨a, aid, b, base, k, hp, hb, hk, hs, -⟩
  cases hp
  have : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel
  rw [this] at hb; cases hb
  cases hk; cases hs

/-- A hidden 4-byte stack block. -/
def hiddenStack : BlockMeta := { blk .stack with hidden := true }

/-- **Mutation (hidden)**: a pointer into a hidden stack block is not a `StackPtr6`. -/
theorem hidden_not_stackPtr6 : ¬ StackPtr6 (μAt 4096) (mem1 hiddenStack) (4096, some [1]) := by
  rintro ⟨a, aid, b, base, k, hp, hb, hk, -, hh, -⟩
  cases hp
  have : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel
  rw [this] at hb; cases hb
  cases hk; cases hh

end Examples

end Equiv.Whole.WalkOkF6

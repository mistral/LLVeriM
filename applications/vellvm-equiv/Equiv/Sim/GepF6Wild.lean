import Equiv.Sim.GepF6
import Equiv.Whole.F6
import Equiv.Whole.RelF4Walk
import Equiv.Whole.RelF3Excused
import Equiv.Whole.WildPairsF6Push

/-!
# F6's `getelementptr` on a wild or stamped `noprov` pointer (G5)

Gap G5 of the F6a→F6 inventory. At F6a, `GepF6.AddrCase6` has three
address cases (poison; `(a, some [])` against the null block; `(a, some [aid])` against an
allocation's block), because `LocalsLive6 … (wild := false)` has no wildcard leaf and no `noprov`
local. At full F6 (`wild := true`), an `inttoptr` result is a local: Vellvm's
`(a, none)` against LLVM2Lean's `.noprov (ofInt a) r sole st` (`PtrRel.noprovWild`,
stamp-general) or, for `inttoptr 0`, the null block (`PtrRel.nullBlockWild`); and an
`(a, some [])` leaf may also be held as a `noprov` (`PtrRel.noprovNil`). `AddrCase6W wild` adds
these as a fourth case at `wild := true`; at `false` it is `AddrCase6` (`addrCase6W_false`).

A `gep` does not access memory, so `F6.BadWild` does not exclude it; only the offset and the
relation have to be shown. `gep` keeps the stamp `st`, so a stamped `noprov` may wrap to address 0.
`PtrRel.noprovWild` relates `(a, none)` at `a = 2^64` with `.noprov 0`.

## Finding: `inbounds` off a wild pointer is a disagreement (`GepWildExcused`, excluded by G10's `BadInboundsWild`)

LLVM2Lean (`Sem/Gep.lean:161-183`), on `.noprov a r sole st` with `inbounds`, indices not all zero
and `a ≠ 0`: `r = some q, sole = true` reads `inboundsNoprov` (keep, poison or unsupported); any other
`r`/`sole` is unsupported; at `a = 0` (address space 0) it is poison. On the null block
(`nullBlockWild`) `inbounds` is poison. Vellvm (`Operations/Gep.lean:204-219`) checks `inbounds`
only at address 0 and keeps the provenance, so off `(a, none)` at `a ≠ 0` it gives a value.
`CodeSim6A` has no excused alternative, so the step cannot be simulated there: `gep_core6W` and
`gep_sim6W` take `¬ GepWildExcused` (the wild analogue of `GepExcused`'s G3 disjunct).

Witness: `%r = inttoptr (ptrtoint %a + 2)`,
`%g = getelementptr inbounds i8, ptr %r, i64 16`, return `ptrtoint %g - ptrtoint %a`: Vellvm
`ret 18`, LLVM2Lean `ret poison`. Control (the same without `inbounds`):
both `ret 18`. With `inttoptr i64 4096` and `inbounds 4` Vellvm gives 4100 and LLVM2Lean is
unsupported. No access follows, so no current RunHypF6 clause (`BadWild` needs an access) excludes
it. A difference: D-0007's cause at a new base kind (case B), excluded from the headline by G10's
clause `F6.BadInboundsWild` (`NoInboundsWild`, clause 7 of `RunHypF6`).
G5's `gep` step consumes it through `gep_hnexW` (§2b): `¬ BadInboundsWild` at a `gep` head refutes
`GepWildExcused` for the head's operand values, as `GepF6Excused.gep_hnex6` refutes `GepExcused`.

## Status

The statements are `def …_stmt : Prop` (no `sorry`): `addr_opd6W_stmt`,
`gep_ptrIn6W_stmt`, `localsLive6_addW_stmt`,
`gep_core6W_stmt`, `gep_sim6W_stmt`. All five are proved as `theorem X : X_stmt` (section `Proofs`,
the 3 standard axioms): `gep_core6W` reduces a `noprov` base to the null block at the same address
(`gep_noprov_eq`) and moves the result to Vellvm's provenance (`gep_reprov`); `gep_sim6W` is
`GepF6.gep_sim6A`'s proof at `wild`. The definitions' rule-6 pairs are proved (section `Rule6`), and
`hnexW` is load-bearing (`wild_inb_excused`: the witness is `GepWildExcused`); `addrCase6W_false` is
proved.

`CodeOk6A … wild` carries `WildPairsF6.EnvRel6 wild` (`EnvRel`
plus, at `true`, the pairing clause `WildPairs6`). So `addr_opd6W`/`gep_sim6W` take `hE : EnvRel6 wild`,
`addr_opd6W` also returns the base's pair (`wild = true → WildPairV a (.ptr w)`, read off the clause
for a local, by computation for a constant or a global), and `gep_sim6W` pushes the result with
`EnvRel6.push` (`WildPairsF6Push`): Vellvm's `gep` keeps the base's provenance, LLVM2Lean's keeps a
`.val` base `.val` (`provOut_gep`) and relabels a `noprov` base `noprov` (`gep_noprov_eq`); the base's
pair refutes the `noprovNil`/`nullBlockWild` bases. At `false` both statements are the text without
the wildcard cases.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.InstrF4Mem
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 StackPtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Sim.GepF6 (AddrCase6 memTyD6)
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_index)

set_option autoImplicit false

namespace Equiv.Sim.GepF6Wild

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## 1. The definitions -/

/-- **The address cases at F6, per `wild`.** At `false`, `AddrCase6`. At `true` also the fourth
case: Vellvm's wildcard `(addr, none)` or empty provenance `(addr, some [])` against an LLVM2Lean
`noprov` at the same address, any `res`/`sole`/stamp (`PtrRel.noprovWild`/`noprovNil`), or
`(addr, none)` against the null block (`PtrRel.nullBlockWild`). -/
def AddrCase6W (wild : Bool) (μ : MemMap) (m : LLVM2Lean.IR.Mem) (a : dvalue)
    (w : LLVM2Lean.IR.PPtr) : Prop :=
  AddrCase6 μ m a w ∨
  (wild = true ∧
    ((∃ (addr : Z) (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp),
        (a = Equiv.Ops.vptr (addr, none) ∨ a = Equiv.Ops.vptr (addr, some [])) ∧
        w = .noprov (BitVec.ofInt 64 addr.toInt) r sole st) ∨
      ∃ addr : Z, a = Equiv.Ops.vptr (addr, none) ∧ w = .val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩))

/-- **`inbounds` off a wild pointer** (module docstring, the finding): an `inbounds` `gep` with
indices not all zero, off Vellvm's `(addr, none)` at `addr ≠ 0`, whose steps Vellvm computes.
Vellvm gives a value; LLVM2Lean gives poison or is unsupported. The wild analogue of
`InstrF3.GepExcused`'s second disjunct (G3); `(addr, some [])` is already that disjunct. -/
def GepWildExcused (fl : gep_flags) (dt : dtyp) (a : dvalue) (vs : List dvalue) : Prop :=
  fl.gep_inbounds = true ∧ (vs.all fun w => gep_index w == some 0) = false ∧
    ∃ (addr : Z) (steps : List (Z × Z)),
      a = Equiv.Ops.vptr (addr, none) ∧ addr.toInt ≠ 0 ∧ gep_steps dt vs = .raise_ret (some steps)

/-- At `wild := false`, `AddrCase6W` is `AddrCase6`. -/
theorem addrCase6W_false {μ : MemMap} {m : LLVM2Lean.IR.Mem} {a : dvalue} {w : LLVM2Lean.IR.PPtr} :
    AddrCase6W false μ m a w ↔ AddrCase6 μ m a w :=
  ⟨fun h => h.elim id (fun h => absurd h.1 (by decide)), .inl⟩

/-- `AddrCase6W` is monotone in `wild`. -/
theorem AddrCase6W.weaken {μ : MemMap} {m : LLVM2Lean.IR.Mem} {a : dvalue} {w : LLVM2Lean.IR.PPtr}
    (h : AddrCase6 μ m a w) : AddrCase6W true μ m a w := .inl h

/-! ## 2. The statements (proofs after F6a P4 is in glue) -/

section Stmts
-- The binder names document the premises (they name the hypotheses of the future proofs).
set_option linter.unusedVariables false

/-- **The address operand at F6, per `wild`** (`GepF6.addr_opd6L` under `LocalsLive6 … wild`): at
`true` it may also be a wildcard or `noprov` leaf (`AddrCase6W`'s fourth case).

Not G4's `AddrOpdF6W.addr_opd6W`, which is a different statement under the same
short name: that one is for an *access*, takes `hW : AidOpd ex l e` (from `¬ F6.BadWild`) to refute
the `noprov`/null-block leaves, and concludes `AddrCase4`. A `gep` does not access memory, so no
`BadWild` clause excludes those leaves here: this one has no `hW` and concludes `AddrCase6W wild`,
whose fourth case is exactly the leaves `AidOpd` refutes.

`hE` is `EnvRel6 wild` (the `CodeOk6A` text; `EnvRel` at `false`). At `true` it also returns
the base's pair `WildPairV a (.ptr w)`, which `gep_sim6W` needs to push its result's pair. -/
def addr_opd6W_stmt : Prop :=
  ∀ [Who] {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {wild : Bool}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    (ha : atomD4 e = true)
    {ex : Option local_id}
    (hL : LocalsLive6 μ s.mem ex l ρ wild) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()),
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      EvalsTo ρ p o s (.ptr w) ∧ AddrCase6W wild μ s.mem a w ∧
      (wild = true → Equiv.Whole.WildPairsF6.WildPairV a (.ptr w))

/-- **The pointer leaves of `gep`'s value, per `wild`** (`GepF6.gep_ptrIn6`): Vellvm's `gep` keeps
the provenance, so a wildcard base gives a wildcard leaf (`LivePtr6 … true`). -/
def gep_ptrIn6W_stmt : Prop :=
  ∀ {μ : MemMap} {m : LLVM2Lean.IR.Mem} {fl : gep_flags} {dt : dtyp} {a : dvalue}
    {w : LLVM2Lean.IR.PPtr} {vs : List dvalue} {v : dvalue} {wild : Bool}
    (hc : AddrCase6W wild μ m a w) (h : eval_gep fl dt a vs = .raise_ret v),
    ∀ p, PtrIn p v → LivePtr6 μ m p wild

/-- **A new local, per `wild`** (`GepF6.LocalsLive6.add`): at `true` the environment clause is
`True`, so a `noprov` result needs no premise; at `false` it is `NoNoprov` as before. -/
def localsLive6_addW_stmt : Prop :=
  ∀ {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val} {wild : Bool}
    (h : LocalsLive6 μ m ex l ρ wild)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LivePtr6 μ m p wild)
    (hw : wild = false → Equiv.Whole.RelF3.valNoprov w = false),
    LocalsLive6 μ m ex (Maps.add x v l) (ρ.push w) wild

open LLVM2Lean.IR (PPtr PVal) in
/-- **The core of F6's `getelementptr`, per `wild`** (`GepF6.gep_core6` at `AddrCase6W`): a `gep`
neither `GepExcused` nor `GepWildExcused` excuses gives related results. At the fourth case the
result is LLVM2Lean's `noprov` (or null-block) pointer at the offset address, related by
`noprovWild`/`noprovNil`/`nullBlockWild`, the stamp kept. At `false` the result is never
`noprov`, as before. -/
def gep_core6W_stmt : Prop :=
  ∀ [Who] {μ : MemMap} {σ : VState} {s : St} {fl : gep_flags} {dt : dtyp}
    {t : LLVM2Lean.IR.Ty} {a : dvalue} {w : PPtr} {vs : List dvalue}
    {js : List ((w : Nat) × PVal w)} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (o : Orc)
    (hM : MemF6 μ σ s.mem wild Ad) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : memTyD6 dt = true)
    (hbnd : ∀ steps, gep_steps dt vs = .raise_ret (some steps) →
      ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hc : AddrCase6W wild μ s.mem a w) (hne : ¬ GepExcused μ s.mem fl dt a vs)
    (hnw : ¬ GepWildExcused fl dt a vs),
    Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (eval_gep fl dt a vs)
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s).map .ptr) ∧
    (wild = false → ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = .ok q →
      Equiv.Whole.RelF3.valNoprov (.ptr q) = false)

/-- **`getelementptr` at F6, per `wild`** (`GepF6.gep_sim6A` at `LocalsLive6 … wild`, concluding
`CodeSim6A … wild`). The caller refutes `GepExcused` (`hnex`, from `¬ Bad6`) and
`GepWildExcused` (`hnexW`, from `¬ F6.BadInboundsWild` by `gep_hnexW`). At `wild := false` it is
`gep_sim6A` (`hnexW` is then dischargeable from `LocalsLive6`, which has no wildcard leaf).
`hE` is `EnvRel6 wild`, the environment `CodeSim6A … wild` carries. -/
def gep_sim6W_stmt : Prop :=
  ∀ [Who] {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (hE : Equiv.Whole.WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : memTyD6 dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
      idxs.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true ∧
      Equiv.Corr.gepSizeD dt = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hnex : ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs → ¬ GepExcused μ s.mem fl dt av vs)
    (hnexW : ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, x) => atomVal3 l (some t) x) = some vs → ¬ GepWildExcused fl dt av vs)
    (hpost : ∀ (v : dvalue) (q : LLVM2Lean.IR.PPtr),
      (∀ aid ∈ Equiv.Whole.RelF3.dvAids v, ∃ av,
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av ∧
          aid ∈ Equiv.Whole.RelF3.dvAids av) →
      Side μ (Maps.add x v l) (ρ.push (.ptr q)) σ s),
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] wild Ad

end Stmts

/-! ## 2b. The bridge from G10's clause (`F6.BadInboundsWild`, clause 7 of `RunHypF6`)

`GepWildExcused` is the value-level shadow of `BadInboundsWild`: at a position whose head is the
`gep`, an excused pair of operand values (the base's `atomVal4`, the indices' `atomVal3`) is a
witness of the clause. So `¬ BadInboundsWild` (from `NoInboundsWild` at a `Reach6` position) gives
`gep_sim6W`'s `hnexW`. -/

section Bridge
set_option linter.unusedVariables false

open Equiv.Whole.RunHypF3 (FTab VPos EvalTo) in
/-- **`gep_sim6W`'s `hnexW` from `¬ BadInboundsWild`** at a `gep` head (statement). -/
def gep_hnexW_stmt : Prop :=
  ∀ {F : FTab} {x : VPos} {genv : Vellvm.Semantics.Handlers.Global.global_env} {x0 : raw_id}
    {fl : gep_flags} {dt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code =
      ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post)
    (hg : globals x.st = genv) (hB : ¬ Equiv.Whole.F6.BadInboundsWild F x),
    ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, z) => atomVal3 (locals x.st) (some t) z) = some vs →
      ¬ GepWildExcused fl dt av vs

end Bridge

/-- **`gep_hnexW_stmt` holds**: an excused pair of operand values is a `BadInboundsWild` witness
(`evalTo_atom4` for the base, `mapM_atoms`/`evalTo_atom3` for the indices). -/
theorem gep_hnexW : gep_hnexW_stmt := by
  intro F x genv x0 fl dt e idxs md post hc hg hB av vs ha hvs hW
  obtain ⟨hin, hz, addr, steps, rfl, hne, hst⟩ := hW
  obtain ⟨hlen, hzip⟩ := Equiv.Whole.RelF3Excused.mapM_atoms hvs
  subst hg
  exact hB ⟨x0, fl, dt, _, e, idxs, md, post, addr, vs, steps, hc, hin,
    Equiv.Whole.RelF4.evalTo_atom4 ha, hne, hlen,
    fun ie w hm => Equiv.Whole.RelF3Excused.evalTo_atom3 (hzip ie w hm), hst, hz⟩

/-- **At a reachable position of a `NoInboundsWild` program** (G10's clause), `hnexW` holds. -/
theorem gep_hnexW_reach {p : Equiv.Fragment.Prog} {F : Equiv.Whole.RunHypF3.FTab}
    {x : Equiv.Whole.RunHypF3.VPos} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {x0 : raw_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    {md : List (metadata dtyp)} {post : code dtyp}
    (hN : Equiv.Whole.F6.NoInboundsWild p) (hR : Equiv.Whole.F6.Reach6 p F x)
    (hc : x.top.code =
      ((IId x0, INSTR_Op (OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post)
    (hg : globals x.st = genv) :
    ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, z) => atomVal3 (locals x.st) (some t) z) = some vs →
      ¬ GepWildExcused fl dt av vs :=
  gep_hnexW hc hg (hN F x hR)

/-! ## 4. The proofs -/

section Proofs

/-- **`addr_opd6W_stmt`**: at `false` it is `GepF6.addr_opd6L`; at `true` its proof with the
fourth disjunct of `LivePtr6 … true` (`NullOrWild6 true`) read off `PtrRel`'s five constructors:
`nullBlock` is the old null case, `noprovNil`/`noprovWild`/`nullBlockWild` are the fourth case. -/
theorem addr_opd6W : addr_opd6W_stmt := by
  intro _ μ m sc Γ l ρ s e p o genv wild hE hO ha ex hL hxa hG hgo hc
  cases wild with
  | false =>
    obtain ⟨a, w, h1, h2, h3⟩ := Equiv.Sim.GepF6.addr_opd6L o hE hO ha hL hxa hG hgo hc
    exact ⟨a, w, h1, h2, .inl h3, fun h => absurd h (by decide)⟩
  | true =>
    cases hO with
    | loc hx =>
      rename_i x lvl
      obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.1.2.2 lvl x hx
      have hwp := hE.2 lvl x dv w hx hl hρ
      have htt : t' = .ptr 0 := by
        simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
        have hc' : t' = .ptr 0 ∧ (LLVM2Lean.IR.Ty.ptr 0).sized = true := by
          simpa [LLVM2Lean.IR.req] using hc
        exact hc'.1
      subst htt
      obtain rfl := TyRel.inj ht' .ptr
      have hex : ex ≠ some x := fun h => hxa x h rfl
      have hav : Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
          (.EXP_Ident (.ID_Local x)) = some dv := by
        simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl]
      have hev : EvalsTo ρ (.loc lvl) o s w := EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ)
      cases hv with
      | ptr q w hq =>
        have hfin : Equiv.Sim.GepF6.LivePtrB6 μ s.mem q → ∃ (a : dvalue) (w' : LLVM2Lean.IR.PPtr),
            Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer))
              (.EXP_Ident (.ID_Local x)) = some a ∧
            EvalsTo ρ (.loc lvl) o s (.ptr w') ∧ AddrCase6W true μ s.mem a w' ∧
            (true = true → Equiv.Whole.WildPairsF6.WildPairV a (.ptr w')) := by
          intro hlv
          obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
          cases hq with
          | alloc _ _ b' base' hb' =>
            rw [hb] at hb'; cases hb'
            exact ⟨_, _, hav, hev, .inl (.inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)), fun _ => hwp⟩
        rcases hL.1 x _ hl hex q .base with hlive | hlive | hlive | hq0
        · exact hfin (.inl hlive)
        · exact hfin (.inr (.inl hlive))
        · exact hfin (.inr (.inr hlive))
        · obtain ⟨addr, pr⟩ := q
          cases hq with
          | alloc _ _ _ _ _ => rcases hq0 with h0 | h0 <;> cases h0
          | nullBlock => exact ⟨_, _, hav, hev, .inl (.inr (.inl ⟨addr, rfl, rfl⟩)), fun _ => hwp⟩
          | noprovNil _ res sole st =>
            exact ⟨_, _, hav, hev, .inr ⟨rfl, .inl ⟨addr, res, sole, st, .inr rfl, rfl⟩⟩, fun _ => hwp⟩
          | noprovWild _ res sole st =>
            exact ⟨_, _, hav, hev, .inr ⟨rfl, .inl ⟨addr, res, sole, st, .inl rfl, rfl⟩⟩, fun _ => hwp⟩
          | nullBlockWild => exact ⟨_, _, hav, hev, .inr ⟨rfl, .inr ⟨addr, rfl, rfl⟩⟩, fun _ => hwp⟩
      | poison _ t hty =>
        cases hty
        exact ⟨_, _, hav, EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), .inl (.inl ⟨rfl, rfl⟩), fun _ => hwp⟩
    | const hK =>
      cases hK with
      | undef ht =>
        cases ht
        exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
            atomVal, poison_of_dtyp, dtyp_is_empty],
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl (.inl ⟨rfl, rfl⟩), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV]⟩
      | poison ht =>
        cases ht
        exact ⟨_, _, by simp [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2,
            atomVal, poison_of_dtyp, dtyp_is_empty],
          EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl), .inl (.inl ⟨rfl, rfl⟩), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV]⟩
      | zero ht hz =>
        cases ht
        cases hz with
        | zero =>
          exact ⟨_, _, by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
            EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
            .inl (.inr (.inl ⟨0, rfl, rfl⟩)), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
        | null =>
          exact ⟨_, _, by
            simp only [Equiv.Sim.LocalsLive4.atomVal4, atomVal3, Equiv.Sim.InstrF2.atomVal2]
            rw [Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp]
            simp [Vellvm.Semantics.DynamicValues.default_dvalue_base_of_dtyp_base]; rfl,
            EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
            .inl (.inr (.inl ⟨0, rfl, rfl⟩)), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
      | null =>
        exact ⟨_, _, rfl, EvalsTo.of_pure (by simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]; rfl),
          .inl (.inr (.inl ⟨0, rfl, rfl⟩)), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩
      | func hf hn =>
        obtain ⟨g, hg⟩ := hgo rfl _ (.func hf hn)
        cases hg
      | decl hd hn hi =>
        obtain ⟨g, hg⟩ := hgo rfl _ (.decl hd hn hi)
        cases hg
      | global hg hn =>
        rename_i g gl
        subst hn
        obtain ⟨pv, pl, hlk, hgl, hr, hGP⟩ := hG g gl hg
        have hlv : Equiv.Sim.GepF6.LivePtrB6 μ s.mem pv := .inr (.inr hGP)
        obtain ⟨addr, aid, b, base, rfl, hb⟩ := hlv.shape
        cases hr with
        | alloc _ _ b' base' hb' =>
          rw [hb] at hb'; cases hb'
          refine ⟨_, _, hlk, run_eval_global ρ g _ o s hgl,
            .inl (.inr (.inr ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩)), fun _ => by simp [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]⟩


/-- **`gep_ptrIn6W_stmt`**: `GepF6.gep_ptrIn6` (weakened) on the three old cases; on the fourth,
Vellvm's `gep` keeps the provenance (`eval_gep_prov`), `none` or `some []`, which is
`LivePtr6 … true`'s `NullOrWild6 true`. -/
theorem gep_ptrIn6W : gep_ptrIn6W_stmt := by
  intro μ m fl dt a w vs v wild hc h p hp
  cases wild with
  | false => exact Equiv.Sim.GepF6.gep_ptrIn6 (addrCase6W_false.mp hc) h p hp
  | true =>
    rcases hc with hc | ⟨-, ⟨addr, r, sole, st, rfl | rfl, -⟩ | ⟨addr, rfl, -⟩⟩
    · exact (Equiv.Sim.GepF6.gep_ptrIn6 hc h p hp).weaken
    · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
      · cases hp
      · cases hp; exact .inr (.inr (.inr (.inr rfl)))
    · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
      · cases hp
      · cases hp; exact .inr (.inr (.inr (.inl rfl)))
    · rcases Equiv.Sim.InstrF3.eval_gep_prov h with rfl | ⟨a', rfl⟩
      · cases hp
      · cases hp; exact .inr (.inr (.inr (.inr rfl)))

/-- **`localsLive6_addW_stmt`**: at `false` it is `GepF6.LocalsLive6.add`; at `true` the leaf
clause as there and the environment clause `NoprovOk6 true` is `True`. -/
theorem localsLive6_addW : localsLive6_addW_stmt := by
  intro μ m ex l ρ x v w wild h hv hw
  cases wild with
  | false => exact Equiv.Sim.GepF6.LocalsLive6.add h hv (hw rfl)
  | true =>
    refine ⟨fun y u hy hey p hp => ?_, trivial⟩
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp

/-! ### `gep_core6W` -/

section GB5W
open Equiv.Sim.GepF6
open Vellvm.Semantics.Operations.Gep (eval_gep gep_steps gep_offset)
open LLVM2Lean.IR (PPtr PVal Outcome)
variable [Who]
/-- **`GepF6.gep_core6` at `MemF6 … wild`** (`CodeStep6` at `true` holds
only `MemF6 … true`). The proof is `gep_core6`'s verbatim; it reads only `hM.vab` and `hM.inv`,
which do not depend on `wild`. -/
theorem gep_core6M {μ : MemMap} {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {fl : gep_flags} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {a : dvalue} {w : PPtr} {vs : List dvalue} {js : List ((w : Nat) × PVal w)} (o : Orc)
    (hM : MemF6 μ σ s.mem wild Ad) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hd : memTyD6 dt = true)
    (hbnd : ∀ steps, Vellvm.Semantics.Operations.Gep.gep_steps dt vs = .raise_ret (some steps) →
      ∀ s ∈ steps, -2^63 ≤ s.1.toInt ∧ s.1.toInt < 2^63)
    (hc : AddrCase6 μ s.mem a w) (hne : ¬ GepExcused μ s.mem fl dt a vs) :
    Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (Vellvm.Semantics.Operations.Gep.eval_gep fl dt a vs)
      ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s).map .ptr) ∧
    ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = .ok q →
      Equiv.Whole.RelF3.valNoprov (.ptr q) = false := by
  refine ⟨?_, fun q hq => ?_⟩
  rotate_left
  · 
    have hP : ProvOut (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) := by
      rcases hc with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, -, -, rfl, -⟩
      · exact provOut_gep_poison _ _ _
      · exact provOut_gep _ _ _ _
      · exact provOut_gep _ _ _ _
    have := hP.2 o s q hq
    cases q with
    | noprov a r so st => exact (this a r so st rfl).elim
    | _ => rfl
  rcases gep_setup hlay hidx hok with ⟨hsn, hbn⟩ |
    ⟨steps, bits, hsteps, hb, hts, hus, hS4, hS6, hZimp⟩
  · rw [gep_poisonL' o s _ t js hbn w]
    rcases hc with ⟨rfl, -⟩ | ⟨addr, rfl, -⟩ | ⟨addr, aid, b, base, rfl, -⟩
    · simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
    · rw [eval_gep_cases, hsn]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  rcases hc with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hι, rfl, hlive⟩
  · rw [gep_poisonL o s _ t js bits _ _ hb hts hus]
    simp only [eval_gep]; exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.nullBlock addr) vs js hidx steps bits hsteps hb hts hus
        hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      by_cases hin : fl.gep_inbounds = true
      · have ha0 : addr.toInt = 0 := by
          refine Classical.byContradiction fun h0 => hne (.inr ⟨hin, hazV, addr, steps, rfl, h0, hsteps⟩)
        obtain rfl : addr = 0 := Equiv.Bridge.Num.Z_toInt_inj (by rw [ha0]; rfl)
        by_cases hnz : ∃ k sz, (k, sz) ∈ steps ∧ k.toInt * sz.toInt ≠ 0
        · have h := Equiv.Ops.gep_inbounds_null_poison o s μ.ι (Equiv.Corr.gepTr fl) hin dt t hlay (some [])
            vs js hidx hok steps hsteps hnz
          have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
          rw [e] at h
          have e0 : (⟨0, BitVec.ofInt 64 (0 : Z).toInt, []⟩ : LLVM2Lean.IR.Ptr) = LLVM2Lean.IR.Ptr.null := rfl
          rw [e0, h.1, h.2]
          exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
        · refine absurd (termsE_zero6 (tyRel_memTyL6 (Equiv.Bridge.toTy?_sound hlay.1) hd) hts
            (fun x hx => ?_)) hz
          simp only [List.mem_map] at hx
          obtain ⟨⟨k, sz⟩, hs, rfl⟩ := hx
          exact Classical.byContradiction fun h => hnz ⟨k, sz, hs, h⟩
      · exact gep_null_noinb_strict o s μ.ι fl (Bool.eq_false_iff.mpr hin) (by simpa [hin] using hfl)
          dt t addr vs js hidx steps bits hsteps hb hts hus hS4 (hbnd steps hsteps) (Bool.eq_false_iff.mpr hz)
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.nullBlock addr) vs js hidx hok
  · by_cases hz : (bits.map (·.1)).all (· == 0) = true
    · exact gep_allZero_strict o s μ.ι fl dt t _ _ (.alloc addr aid b base hι) vs js hidx steps bits hsteps
        hb hts hus hS4 hS6 (hZimp hz) hz
    by_cases hfl : (fl.gep_inbounds || fl.gep_nusw || fl.gep_nuw) = true
    · obtain ⟨k, hk, -⟩ := LivePtrB6.meta hlive hι
      have hbase := hM.vab.base aid b base k hι hk
      have hazV : (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false := by
        rw [allZero_rel vs js bits hidx hb]; exact Bool.eq_false_iff.mpr hz
      have hin : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps = true := by
        cases hg : Equiv.Whole.RunHypF3.gepInObject fl.gep_nuw (vs.all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0)
          (addr.toInt - base.toInt) k.size steps
        · exact (hne (.inl ⟨hfl, addr, aid, b, base, k, steps, rfl, hι, hk, hsteps, .inr hg⟩)).elim
        · rfl
      rw [hazV] at hin
      simp only [Equiv.Whole.RunHypF3.gepInObject, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hin
      obtain ⟨⟨⟨hoff1, hoff2⟩, hts'⟩, hus'⟩ := hin
      have hpart : ∀ j ≤ steps.length,
          0 ≤ addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ∧
          addr.toInt - base.toInt + (Vellvm.Semantics.Operations.Gep.gep_offset (steps.take j)).toInt ≤ k.size := by
        intro j hj
        rw [Equiv.Ops.gep_offset_toInt, ← Equiv.Ops.tterm_take_sum]
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · simp only [List.take_zero, List.sum_nil, Int.add_zero]; exact ⟨hoff1, hoff2⟩
        · have hm := partialSums_take (steps.map Equiv.Ops.tterm) j hj1 (by simpa using hj)
          have := hts' _ hm
          simpa using this
      have hnuwIdx : (Equiv.Corr.gepTr fl).nuw = true → ∀ s ∈ steps, 0 ≤ s.1.toInt ∨ s.2.toInt ≠ 1 := by
        intro hnuw s0 hs0
        refine Classical.byContradiction fun hcon0 => ?_
        have hcon : s0.1.toInt < 0 ∧ s0.2.toInt = 1 := by
          simp only [not_or, Int.not_le, ne_eq, Decidable.not_not] at hcon0; exact hcon0
        have hu := hus'.resolve_left (by simp only [Equiv.Corr.gepTr] at hnuw; simp [hnuw])
        have hnn : ∀ y ∈ steps.map (fun (x : Z × Z) => x.1.toInt % 2 ^ 64 * x.2.toInt), 0 ≤ y := by
          intro y hy
          simp only [List.mem_map] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact Int.mul_nonneg (Int.emod_nonneg _ (by decide)) (hS6 x hx)
        obtain ⟨p, hp, hle⟩ := mem_le_psum _ hnn (s0.1.toInt % 2 ^ 64 * s0.2.toInt)
          (List.mem_map.mpr ⟨s0, hs0, rfl⟩)
        have h1 := hu p hp
        have hk0 := (hS4 s0 hs0).1
        rw [hcon.2, Int.mul_one] at hle
        have : s0.1.toInt % 2 ^ 64 = s0.1.toInt + 2 ^ 64 := by omega
        omega
      have := Equiv.Ops.gep_flags_in_object_memRel o s μ σ hM.inv.rel (Equiv.Corr.gepTr fl) dt t hlay addr aid b base hι
        k hk hbase ⟨hoff1, hoff2⟩ vs js hidx hok steps hsteps hpart hnuwIdx
      have e : Equiv.Ops.vflags (Equiv.Corr.gepTr fl) = fl := by cases fl; rfl
      rw [e] at this
      exact this
    · obtain rfl : fl = Vellvm.Syntax.LLVMAst.gep_no_flags := by
        rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> simp_all <;> rfl
      exact Equiv.Ops.gep_agree_strict o s μ.ι dt t hlay _ _ (.alloc addr aid b base hι) vs js hidx hok


end GB5W


section Core

open LLVM2Lean.IR (PPtr PVal Ty Mem GepFlags)
open Equiv.Ops (runMG idxBits termsE)

variable [Who]

/-- relabel a null-block pointer as a provenance-free one -/
def toNoprov (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    PPtr → PPtr
  | .val q => .noprov q.off r sole st
  | x => x

/-- **LLVM2Lean's `gep` on a `noprov` base is its `gep` on the null block, relabelled** (raw form,
before `runMG`): `Sem/Gep.lean`'s `noprov` arm with `inbounds` excluded by `hinb`. -/
theorem gep_noprov_null (o : FVM.Orc) (s : LLVM2Lean.IR.StG Mem) (fl : GepFlags) (t : Ty)
    (a : BitVec 64) (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp)
    (js : List ((w : Nat) × PVal w)) bits ts us
    (hb : idxBits js = some bits) (hts : termsE t (bits.map (·.1)) = .ok ts)
    (hus : termsE t ((bits.map (·.1)).map (· % 2 ^ 64)) = .ok us)
    (hz : (bits.map (·.1)).all (· == 0) = true → (∀ x ∈ ts, x = 0) ∧ ∀ x ∈ us, x = 0)
    (hinb : fl.inbounds = true → a ≠ 0 → (bits.map (·.1)).all (· == 0) = true) :
    runMG o (LLVM2Lean.IR.gep fl t (.noprov a r sole st) js 0) s =
      (runMG o (LLVM2Lean.IR.gep fl t (.val ⟨0, a, []⟩) js 0) s).map (toNoprov r sole st) := by
  unfold LLVM2Lean.IR.gep
  simp only [Equiv.Ops.gepTerms_eq]
  split
  next bits' h =>
    have e' : idxBits js = some bits' := by
      rw [← h]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl
    obtain rfl : bits = bits' := Option.some.inj (hb.symm.trans e')
    simp only [hts, hus]
    have hps : ∀ l : List Int, (∀ x ∈ l, x = 0) → ∀ x ∈ LLVM2Lean.IR.partialSums l, x = 0 := by
      intro l hl x hx
      obtain ⟨j, -, rfl⟩ := Equiv.Ops.partialSums_mem l x hx
      exact Equiv.Sim.InstrF3.sum_take_zero l hl j
    by_cases hz0 : ((bits.map (·.1)).all (· == 0)) = true
    · obtain ⟨h1, h2⟩ := hz hz0
      have p1 := hps ts h1
      have p2 := hps us h2
      have hf : ts.foldl (· + ·) 0 = 0 := by
        clear p1 p2 hts hz
        induction ts with
        | nil => rfl
        | cons y l ih =>
          have hy := h1 y (by simp); subst hy
          simpa using ih (fun x hx => h1 x (by simp [hx]))
      have hu1 : ∀ x ∈ LLVM2Lean.IR.partialSums ts, LLVM2Lean.IR.inU64 (↑a.toNat + x) = true := by
        intro x hx; rw [p1 x hx]; simp [LLVM2Lean.IR.inU64]; omega
      have hu2 : ∀ x ∈ LLVM2Lean.IR.partialSums us, LLVM2Lean.IR.inU64 (↑a.toNat + x) = true := by
        intro x hx; rw [p2 x hx]; simp [LLVM2Lean.IR.inU64]; omega
      have a1 : ((LLVM2Lean.IR.partialSums ts).all fun s => LLVM2Lean.IR.inU64 (↑a.toNat + s)) = true :=
        List.all_eq_true.mpr hu1
      have a2 : ((LLVM2Lean.IR.partialSums us).all fun s => LLVM2Lean.IR.inU64 (↑a.toNat + s)) = true :=
        List.all_eq_true.mpr hu2
      simp [hz0, hf]
      have hx1 : ¬ ∃ x, x ∈ LLVM2Lean.IR.partialSums ts ∧ LLVM2Lean.IR.inU64 (↑a.toNat + x) = false :=
        fun ⟨x, hx, h⟩ => by rw [hu1 x hx] at h; cases h
      have hx2 : ¬ ∃ x, x ∈ LLVM2Lean.IR.partialSums us ∧ LLVM2Lean.IR.inU64 (↑a.toNat + x) = false :=
        fun ⟨x, hx, h⟩ => by rw [hu2 x hx] at h; cases h
      simp only [hx1, hx2, and_false, or_false, ite_false]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      · rfl
    · have hz0' : ((bits.map (·.1)).all (· == 0)) = false := Bool.eq_false_iff.mpr hz0
      by_cases hin : fl.inbounds = true
      · have ha0 : a = 0 := Classical.byContradiction fun h => hz0 (hinb hin h)
        subst ha0
        simp [hz0', hin]
        repeat' split
        all_goals first | rfl | simp_all
      · have hin' : fl.inbounds = false := Bool.eq_false_iff.mpr hin
        simp [hz0', hin']
        repeat' split
        all_goals first | rfl | simp_all
  next h => exact (h bits (by rw [← hb]; unfold idxBits; congr 1; funext x; rcases x with ⟨w, _ | b⟩ <;> rfl)).elim

/-- **`gep_noprov_null` under `runMG`**: on `.noprov a r sole st` the result is the null-block
result at offset `a`, relabelled by `toNoprov`, when `inbounds` with nonzero indices at `a ≠ 0` is
excluded (`hinb`, from `¬ GepWildExcused`). -/
theorem gep_noprov_eq (o : FVM.Orc) (s : LLVM2Lean.IR.StG Mem) (fl : GepFlags) {dt : dtyp} (t : Ty)
    (a : BitVec 64) (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp)
    {vs : List dvalue} (js : List ((w : Nat) × PVal w)) (hlay : Equiv.Ops.LayoutAgree dt t)
    (hidx : LLVM2Lean.IR.ListRel Equiv.Ops.GepIdxRel vs js) (hok : Equiv.Ops.GepOk dt vs)
    (hinb : ∀ steps, gep_steps dt vs = .raise_ret (some steps) → fl.inbounds = true → a ≠ 0 →
      (vs.all fun w => gep_index w == some 0) = true) :
    runMG o (LLVM2Lean.IR.gep fl t (.noprov a r sole st) js 0) s =
      (runMG o (LLVM2Lean.IR.gep fl t (.val ⟨0, a, []⟩) js 0) s).map (toNoprov r sole st) := by
  rcases gep_setup hlay hidx hok with ⟨-, hbn⟩ | ⟨steps, bits, hsteps, hb, hts, hus, -, -, hZimp⟩
  · rw [gep_poisonL' o s _ t js hbn, gep_poisonL' o s _ t js hbn]; rfl
  · refine gep_noprov_null o s fl t a r sole st js bits _ _ hb hts hus (fun hz => ?_) (fun hin ha => ?_)
    · have hZ := hZimp hz
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rcases hZ y hy with h | h <;> simp [Equiv.Ops.tterm, h]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rcases hZ y hy with h | h <;> simp [Equiv.Ops.uterm, h]
    · rw [← allZero_rel vs js bits hidx hb]; exact hinb steps hsteps hin ha

omit [Who] in
/-- **Vellvm's `gep` carries the provenance** (`eval_gep_cases`): a result related at
`(addr, some [])` to LLVM2Lean's null-block run is related at `(addr, pr)` to its image by `f`, when
`f` keeps poison and relates the null-block pointers at `pr`. -/
theorem gep_reprov {ι : Equiv.Bridge.PtrMap} {fl : gep_flags} {dt : dtyp} {addr : Z}
    {pr : Option (List N)} {vs : List dvalue} {x : Except LLVM2Lean.IR.Outcome PPtr} (f : PPtr → PPtr)
    (hf0 : f .poison = .poison)
    (hf : ∀ a' : Z, Equiv.Bridge.PtrRel ι (a', pr) (f (.val ⟨0, BitVec.ofInt 64 a'.toInt, []⟩)))
    (hnp : ∀ q, x = .ok q → Equiv.Whole.RelF3.valNoprov (.ptr q) = false)
    (h : Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (eval_gep fl dt (Equiv.Ops.vptr (addr, some [])) vs)
      (x.map .ptr)) :
    Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (eval_gep fl dt (Equiv.Ops.vptr (addr, pr)) vs)
      ((x.map f).map .ptr) := by
  have hret : ∀ (a' : Z),
      Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (.raise_ret (Equiv.Ops.vptr (a', some []))) (x.map .ptr) →
      Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (.raise_ret (Equiv.Ops.vptr (a', pr))) ((x.map f).map .ptr) := by
    intro a' h
    rcases x with e | q
    · cases h
    · cases h with
      | val _ _ hv =>
        cases hv with
        | ptr _ _ hp =>
          have hq := hnp q rfl
          cases hp with
          | nullBlock => exact .val _ _ (.ptr _ _ (hf a'))
          | noprovNil => simp [Equiv.Whole.RelF3.valNoprov] at hq
  have hpois :
      Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (.raise_ret (.DVALUE_Base .DVALUE_Poison)) (x.map .ptr) →
      Equiv.Ops.ResultRel.Strict ι Equiv.Ops.ptrT (.raise_ret (.DVALUE_Base .DVALUE_Poison))
        ((x.map f).map .ptr) := by
    intro h
    rcases x with e | q
    · cases h
    · cases h with
      | val _ _ hv =>
        generalize hw : LLVM2Lean.IR.Val.ptr q = w at hv
        cases hv with
        | poison _ t ht =>
          cases ht
          have : q = .poison := by cases hw; rfl
          subst this
          simp only [Except.map, hf0]
          exact .val _ _ (.poison Equiv.Ops.ptrT (.ptr 0) rfl)
  rw [eval_gep_cases] at h ⊢
  revert h
  rcases gep_steps dt vs with s0 | s0 | s0 | _ | steps
  · intro h; cases h
  all_goals try (intro h; rcases x with e | q <;> cases h <;> first | exact .ub _ _ | exact .oom _)
  · exact hpois
  · intro h
    by_cases hv : (Vellvm.Semantics.Operations.Gep.gep_flags_violated fl addr steps ||
        Vellvm.Semantics.Operations.Gep.gep_trunc_violated fl vs) = true
    · simp only [hv, ite_true] at h ⊢; exact hpois h
    · simp only [hv, Bool.false_eq_true, ite_false] at h ⊢; exact hret _ h

omit [Who] in
/-- `GepExcused` at the null pointer `(addr, some [])` is `GepWildExcused` at `(addr, none)`. -/
theorem gepExcused_null_iff {μ : MemMap} {m : LLVM2Lean.IR.Mem} {fl : gep_flags} {dt : dtyp} {addr : Z}
    {vs : List dvalue} (h : ¬ GepWildExcused fl dt (Equiv.Ops.vptr (addr, none)) vs) :
    ¬ GepExcused μ m fl dt (Equiv.Ops.vptr (addr, some [])) vs := by
  rintro (⟨-, _, _, _, _, _, _, he, -⟩ | ⟨h1, h2, addr', steps, he, h0, hs⟩)
  · cases he
  · cases he; exact h ⟨h1, h2, addr, steps, rfl, h0, hs⟩

omit [Who] in
/-- **`gep_core6W_stmt`**: the three F6a cases are `GepF6.gep_core6`; in the fourth, the base is
related as a null-block pointer at the same address (`gep_noprov_eq`), `gep_core6`'s null case gives
the result, and `gep_reprov` moves it to Vellvm's provenance (`none` or `some []`). -/
theorem gep_core6W : gep_core6W_stmt := by
  intro _ μ σ s fl dt t a w vs js wild Ad o hM hlay hidx hok hd hbnd hc hne hnw
  cases wild with
  | false =>
    have h := gep_core6M o hM hlay hidx hok hd hbnd (addrCase6W_false.mp hc) hne
    exact ⟨h.1, fun _ => h.2⟩
  | true =>
    refine ⟨?_, fun h => absurd h (by decide)⟩
    have hnull : ∀ (addr : Z), ¬ GepExcused μ s.mem fl dt (Equiv.Ops.vptr (addr, some [])) vs →
        Equiv.Ops.ResultRel.Strict μ.ι Equiv.Ops.ptrT (eval_gep fl dt (Equiv.Ops.vptr (addr, some [])) vs)
          ((Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t
            (.val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) js 0) s).map .ptr) ∧
        ∀ q, Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t
            (.val ⟨0, BitVec.ofInt 64 addr.toInt, []⟩) js 0) s = .ok q →
          Equiv.Whole.RelF3.valNoprov (.ptr q) = false := fun addr hn =>
      gep_core6M o hM hlay hidx hok hd hbnd (.inr (.inl ⟨addr, rfl, rfl⟩)) hn
    have hinb : ∀ (addr : Z) (pr : Option (List N)),
        ¬ GepExcused μ s.mem fl dt (Equiv.Ops.vptr (addr, some [])) vs →
        ∀ steps, gep_steps dt vs = .raise_ret (some steps) → (Equiv.Corr.gepTr fl).inbounds = true →
          BitVec.ofInt 64 addr.toInt ≠ 0 → (vs.all fun w => gep_index w == some 0) = true := by
      intro addr _ hn steps hs hin ha
      refine Classical.byContradiction fun hz => hn (.inr ⟨hin, Bool.eq_false_iff.mpr hz, addr, steps, rfl,
        fun h0 => ha (by rw [h0]; rfl), hs⟩)
    rcases hc with hc | ⟨-, ⟨addr, r, sole, st, rfl | rfl, rfl⟩ | ⟨addr, rfl, rfl⟩⟩
    · exact (gep_core6M o hM hlay hidx hok hd hbnd hc hne).1
    · have hn := gepExcused_null_iff (μ := μ) (m := s.mem) hnw
      obtain ⟨h1, h2⟩ := hnull addr hn
      rw [gep_noprov_eq o s _ t _ r sole st js hlay hidx hok (hinb addr none hn)]
      exact gep_reprov _ rfl (fun a' => .noprovWild a' r sole st) h2 h1
    · obtain ⟨h1, h2⟩ := hnull addr hne
      rw [gep_noprov_eq o s _ t _ r sole st js hlay hidx hok (hinb addr (some []) hne)]
      exact gep_reprov _ rfl (fun a' => .noprovNil a' r sole st) h2 h1
    · have hn := gepExcused_null_iff (μ := μ) (m := s.mem) hnw
      obtain ⟨h1, h2⟩ := hnull addr hn
      have := gep_reprov (pr := none) id rfl (fun a' => .nullBlockWild a') h2 h1
      rwa [show ∀ x : Except LLVM2Lean.IR.Outcome PPtr, x.map id = x from fun x => by cases x <;> rfl] at this

end Core

/-- **`gep_sim6W_stmt`**: `GepF6.gep_sim6A`'s proof at `wild`, with `addr_opd6W` for `addr_opd6L`,
`gep_core6W` (given `hnexW`) for `gep_core6`, `localsLive6_addW`/`gep_ptrIn6W` for the new local, and
`MemF6 … wild` unchanged (a `gep` does not touch memory). In `CodeLeaf6`, the fourth case's result has
provenance `none` or `some []` (`eval_gep_prov`), so it has no allocation leaf. -/
theorem gep_sim6W : gep_sim6W_stmt := by
  intro _ μ m sc Γ l ρ σ s x fl dt e idxs md i wild Ad cfg f fn lb o genv Side hE hI hF hx hw ex hL hxa hG hgo hM hfr hnex hnexW hpost
  have hne : idxs ≠ [] := by rintro rfl; simp at hF
  cases hI with
  | @gep _ _ _ _ t p is ht hO hIs => ?_
  obtain ⟨hwo, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok () :=
    hwo (p, _) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hci : ∀ q ∈ is, LLVM2Lean.IR.Opd.check m Γ q.2 (.int q.1) = .ok () := fun q hq =>
    hwo _ (by simp only [LLVM2Lean.IR.Inst.opdTys, List.mem_cons, List.mem_map]; exact .inr ⟨q, hq, rfl⟩)
  have hsh' : t.gepPathOk ((is.drop 1).map (·.2.fieldIdx?)) = true := by
    simp [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
    simpa [List.map_drop] using hsh.2.2
  have hgd := Equiv.Sim.GepF6.good6_of ht hF.1
  have hlay : Equiv.Ops.LayoutAgree dt t := ⟨hgd.1, hgd.2.2.1⟩
  obtain ⟨av, w, hav, hpw, hcase, hwpA⟩ := addr_opd6W o hE hO hF.2.1 hL hxa hG hgo hc
  obtain ⟨vs, js, hvs, hjs, hidx⟩ := gep_idxs3 hE.toEnvRel hIs hF.2.2.2.1 hci
  have hgok := Equiv.Sim.GepF6.gepOk_of_wf6 hlay hF.1 hIs hvs hidx hsh' hne
  have hex := hnex av vs hav hvs
  have hexW := hnexW av vs hav hvs
  obtain ⟨hrel, hnp⟩ := gep_core6W o hM hlay hidx hgok hF.1
    (fun _ h => Equiv.Sim.GepF6.gep_steps_bound6 hF.1 hF.2.2.2.2 hgok h) hcase hex hexW
  have hV : ∀ {T : Type} (va : Option _) (kv : Unit → CFGtop T),
      ITree.bind (denote_code [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)] va) kv =
        ITree.bind (denote_instr ((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) va)
          (fun _ => kv ()) := by
    intro T va kv
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
  have hL2 := fun call tm rest =>
    blockStep_gep4 cfg m call f fn lb tm ρ rest (Equiv.Corr.gepTr fl) t p is w js o s hpw hjs
  generalize hR : Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t w js 0) s = R at hrel hnp hL2
  generalize hGe : Vellvm.Semantics.Operations.Gep.eval_gep fl dt av vs = G at hrel
  cases R with
  | error e' =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.error e' : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub msg why =>
      cases hE'
      refine .inr ⟨msg, why, s, ?_, ?_⟩
      · intro T O r _hU _hI va kv st h1 h2 h3
        rw [hV va kv]
        exact VRun4_gep_ub r x fl dt e idxs md va _ st av vs msg (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
      · intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
    | oom msg =>
      cases hE'
      exact absurd hGe (eval_gep_ne_oom fl dt av vs hgok msg)
    | val => cases hE'
  | ok q =>
    simp only [Except.map] at hrel
    generalize hE' : (Except.ok (Val.ptr q) : Except LLVM2Lean.IR.Outcome Val) = E at hrel
    cases hrel with
    | ub => cases hE'
    | oom => cases hE'
    | val v w' hval =>
      cases hE'
      -- the new local's pair (`WildPairV`): Vellvm's `gep` keeps the base's provenance
      -- (`eval_gep_prov`); LLVM2Lean's keeps `.val`-ness (`provOut_gep`) or relabels a `noprov` base
      -- (`gep_noprov_eq`, under `¬ GepWildExcused`); the base's pair (`hwpA`) rules out the rest.
      have hwpR : wild = true → Equiv.Whole.WildPairsF6.WildPairV v (.ptr q) := by
        intro hw1
        have hprov : ∀ (a' : Z) (pr : List N),
            (∀ a r so st, q ≠ .noprov a r so st) →
              Equiv.Whole.WildPairsF6.WildPairV (Equiv.Ops.vptr (a', some pr)) (.ptr q) := by
          intro a' pr hq
          simp only [Equiv.Whole.WildPairsF6.WildPairV, Equiv.Whole.WildPairsF6.WildPair]
          constructor
          · intro h; cases h
          · rintro ⟨a, r, so, st, rfl⟩; exact absurd rfl (hq a r so st)
        rcases hcase with (⟨rfl, rfl⟩ | ⟨a0, rfl, rfl⟩ | ⟨a0, aid0, b0, base0, rfl, -, rfl, -⟩) |
            ⟨-, ⟨a0, r0, sole0, st0, rfl | rfl, rfl⟩ | ⟨a0, rfl, rfl⟩⟩
        · simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at hGe; cases hGe
          simp [Equiv.Whole.WildPairsF6.WildPairV]
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · simp [Equiv.Whole.WildPairsF6.WildPairV]
          · exact hprov _ _ ((Equiv.Sim.InstrF3.provOut_gep _ t _ js).2 o s q hR)
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · simp [Equiv.Whole.WildPairsF6.WildPairV]
          · exact hprov _ _ ((Equiv.Sim.InstrF3.provOut_gep _ t _ js).2 o s q hR)
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · simp [Equiv.Whole.WildPairsF6.WildPairV]
          · have hn := gepExcused_null_iff (μ := μ) (m := s.mem) hexW
            rw [gep_noprov_eq o s _ t _ r0 sole0 st0 js hlay hidx hgok (fun steps hs hin ha =>
              Classical.byContradiction fun hz => hn (.inr ⟨hin, Bool.eq_false_iff.mpr hz, a0, steps, rfl,
                fun h0 => ha (by rw [h0]; rfl), hs⟩))] at hR
            generalize hx0 : Equiv.Ops.runMG o (LLVM2Lean.IR.gep (Equiv.Corr.gepTr fl) t
              (.val ⟨0, BitVec.ofInt 64 a0.toInt, []⟩) js 0) s = X0 at hR
            cases X0 with
            | error e0 => cases hR
            | ok q0 =>
              simp only [Except.map, Except.ok.injEq] at hR
              subst hR
              cases q0 with
              | poison => cases hval with | ptr _ _ hq => cases hq
              | _ => simp [toNoprov, Equiv.Whole.WildPairsF6.WildPairV,
                  Equiv.Whole.WildPairsF6.WildPair]
        · exact absurd (hwpA hw1) (by simp [Equiv.Whole.WildPairsF6.WildPairV,
            Equiv.Whole.WildPairsF6.WildPair])
        · exact absurd (hwpA hw1) (by simp [Equiv.Whole.WildPairsF6.WildPairV,
            Equiv.Whole.WildPairsF6.WildPair])
      have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx Equiv.Bridge.TyRel.ptr hval hwpR
      have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (tm : LLVM2Lean.IR.Term) (rest : List Inst),
          (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb tm ρ ([.gep (Equiv.Corr.gepTr fl) t p is 0] ++ rest))).run o s =
            (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb tm (ρ.push (.ptr q)) rest)).run o s := by
        intro call tm rest
        simp only [List.singleton_append]
        exact hL2 call tm rest
      refine .inl ⟨μ, Maps.add x v l, ρ.push (.ptr q), σ, s,
        ⟨MemMap.Le.refl _, ?_, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstep, ?_⟩, ?_,
        hpost v q fun aid ha => ⟨av, hav, Equiv.Whole.RelF4.gep_aids hGe aid ha⟩⟩
      · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
      · exact localsLive6_addW hL (fun _ p hp => gep_ptrIn6W hcase hGe p hp) (fun hw => hnp hw q rfl)
      · exact AllocaNew.refl _ _ _ _
      · exact AllocaFresh.single (fun _ _ h => by cases h)
      · exact Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3
          (CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
            (fun _ fr h b hb => ⟨fr, h, hb⟩)))
      · intro fs fr h; exact ⟨fr, h⟩
      · exact LFrameStep.refl hfr
      · intro T O r va kv st h1 h2 h3
        rw [hV va kv]
        have := VRun4_gep_ok r x fl dt e idxs md va (fun _ => kv ()) st av v vs (by rw [h2, h3]; exact hav)
          (by rw [h2]; exact hvs) hGe
        rw [h2] at this
        subst h1
        exact this
      · -- the new local's leaves carry the base's allocation (`eval_gep_prov`)
        refine Equiv.Sim.GepF6.CodeLeaf6.add (fun _ addr' aid' hp => ?_)
        rcases hcase with (⟨rfl, -⟩ | ⟨a0, rfl, -⟩ | ⟨a0, aid0, b0, base0, rfl, -, -, -⟩) |
            ⟨-, ⟨a0, r0, sole0, st0, rfl | rfl, -⟩ | ⟨a0, rfl, -⟩⟩
        · simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at hGe; cases hGe; cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
        · rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩
          · cases hp
          · cases hp
            exact addr_leaf4 hO hxa hG hgo hav
        all_goals
          rcases Equiv.Sim.InstrF3.eval_gep_prov hGe with rfl | ⟨a', rfl⟩ <;> cases hp
      · rfl


end Proofs

/-! ## 3. Rule 6 for the definitions

`gep_inbounds_wild.ll`'s base: `%r = inttoptr (ptrtoint %a + 2)`, Vellvm `(addr, none)` against
LLVM2Lean `.noprov (ofInt addr) r sole st`. **Instance**: it is `AddrCase6W true`. **Mutation**:
it is not `AddrCase6W false` (`AddrCase6`), so the fourth case is load-bearing. Its
`gep inbounds i8 …, i64 16` is `GepWildExcused` (Vellvm gives a value); the flagless control and
all-zero indices are not. -/

section Rule6

/-- `i8`. -/
def i8T : dtyp := DTYPE_Base (DTYPE_I 8)

/-- An `i64` index. -/
def i64 (k : Int) : dvalue := DVALUE_Base (DVALUE_I 64 (Integers.repr 64 (Z.ofInt k)))

/-- **Instance**: the wildcard base is the fourth case at `wild := true`. -/
theorem addrCase6W_wild (μ : MemMap) (m : LLVM2Lean.IR.Mem) (addr : Z)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    AddrCase6W true μ m (Equiv.Ops.vptr (addr, none))
      (.noprov (BitVec.ofInt 64 addr.toInt) r sole st) :=
  .inr ⟨rfl, .inl ⟨addr, r, sole, st, .inl rfl, rfl⟩⟩

/-- **Mutation**: it is not an F6a address case. -/
theorem not_addrCase6W_wild_false (μ : MemMap) (m : LLVM2Lean.IR.Mem) (addr : Z)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp) :
    ¬ AddrCase6W false μ m (Equiv.Ops.vptr (addr, none))
      (.noprov (BitVec.ofInt 64 addr.toInt) r sole st) := by
  rw [addrCase6W_false]
  rintro (⟨h, -⟩ | ⟨_, -, h⟩ | ⟨_, _, _, _, -, -, h, -⟩) <;> simp_all [Equiv.Ops.vptr]

/-- Vellvm's `gep` off `(a, none)`, as an address with wildcard provenance (`none` otherwise). -/
def gepAddrWild (fl : gep_flags) (a : Int) (vs : List dvalue) : Option Int :=
  match eval_gep fl i8T (Equiv.Ops.vptr (Z.ofInt a, none)) vs with
  | .raise_ret (DVALUE_Base (DVALUE_Pointer (b, none))) => some b.toInt
  | _ => none

/-- **Mutation** (Vellvm side): `gep inbounds i8` by 16 off `(4098, none)` is defined,
`(4114, none)`, where LLVM2Lean gives poison or is unsupported. -/
theorem wild_inb_value : gepAddrWild (mk_gep_flags true false false) 4098 [i64 16] = some 4114 := by
  decide +kernel

/-- **Mutation** (LLVM2Lean side): the same `gep inbounds i8 …, i64 16` off
`.noprov (ofInt 4098) none false st`, with no resolved contributor, is `unsupported`
(`Sem/Gep.lean`'s `noprov` arm, "the object it is based on is not tracked"), where Vellvm gives
`(4114, none)` (`wild_inb_value`). With a sole resolved contributor it is `inboundsNoprov`'s reading,
poison off the block (D-0007 case B). -/
theorem wild_inb_llvm2lean [Who] (o : FVM.Orc) (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem)
    (st : Option LLVM2Lean.IR.I2PStamp) :
    ∃ why, Equiv.Ops.runMG o (LLVM2Lean.IR.gep { inbounds := true } (.int 8)
      (.noprov (BitVec.ofInt 64 4098) none false st) [⟨64, .val (BitVec.ofInt 64 16)⟩] 0) s =
      .error (.unsupported why) := by
  simp [LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk]
  exact ⟨_, rfl⟩

/-- The steps of a successful `gep_steps` (`[]` otherwise). -/
def stepsOf (r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))) : List (Z × Z) :=
  match r with
  | .raise_ret (some l) => l
  | _ => []

/-- Whether `gep_steps` succeeded. -/
def stepsOk (r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))) : Bool :=
  match r with
  | .raise_ret (some _) => true
  | _ => false

theorem eq_stepsOf {r : Vellvm.Semantics.EOU.EOUP (List (Z × Z))} (h : stepsOk r = true) :
    r = .raise_ret (some (stepsOf r)) := by
  unfold stepsOk at h; split at h <;> first | rfl | cases h

/-- **Mutation** (the excuse): that `gep` is `GepWildExcused`. -/
theorem wild_inb_excused :
    GepWildExcused (mk_gep_flags true false false) i8T (Equiv.Ops.vptr (Z.ofInt 4098, none))
      [i64 16] := by
  have hok : stepsOk (gep_steps i8T [i64 16]) = true := by decide +kernel
  exact ⟨rfl, by decide +kernel, Z.ofInt 4098, _, rfl, by decide, eq_stepsOf hok⟩

/-- **Control** (flagless): the same `gep` without `inbounds` is not excused, and Vellvm's value is
LLVM2Lean's offset (`gep_inbounds_wild_ctl.ll`, both `ret 18`). -/
theorem wild_ctl_flagless (a : dvalue) (vs : List dvalue) :
    ¬ GepWildExcused gep_no_flags i8T a vs ∧ gepAddrWild gep_no_flags 4098 [i64 16] = some 4114 :=
  ⟨fun h => absurd h.1 (by decide), by decide +kernel⟩

/-- **Control** (all-zero indices): not excused. -/
theorem wild_ctl_zero (a : dvalue) : ¬ GepWildExcused (mk_gep_flags true false false) i8T a [i64 0] :=
  fun h => absurd h.2.1 (by decide +kernel)

/-- **Rule 6 for `gep_hnexW`, mutation**: at a position whose head is `gep_inbounds_wild.ll`'s
`%g = getelementptr inbounds i8, ptr %r, i64 16` with `%r` at Vellvm's `(4098, none)`, the
premise `¬ BadInboundsWild` fails: the operand values are `GepWildExcused` (`wild_inb_excused`),
so the position is `BadInboundsWild` and `RunHypF6` (clause 7) excludes it. -/
theorem wild_inb_bad {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos} {x0 : raw_id}
    {e ie : exp dtyp} {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr (mk_gep_flags true false false) i8T
      (.DTYPE_Base .DTYPE_Pointer, e) [(DTYPE_Base (DTYPE_I 64), ie)])), md) :: post)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some (.DTYPE_Base .DTYPE_Pointer)) e =
      some (Equiv.Ops.vptr (Z.ofInt 4098, none)))
    (hi : atomVal3 (locals x.st) (some (DTYPE_Base (DTYPE_I 64))) ie = some (i64 16)) :
    Equiv.Whole.F6.BadInboundsWild F x :=
  Classical.byContradiction fun hB =>
    gep_hnexW hc rfl hB _ _ ha (by simp [hi]) wild_inb_excused

/-- **Rule 6 for `gep_hnexW`, instance**: the flagless control (`gep_inbounds_wild_ctl.ll`) is
never `BadInboundsWild`, so `gep_hnexW` gives `hnexW` there for every operand value. -/
theorem wild_ctl_hnexW {F : Equiv.Whole.RunHypF3.FTab} {x : Equiv.Whole.RunHypF3.VPos} {x0 : raw_id}
    {e : exp dtyp} {idxs : List (dtyp × exp dtyp)} {md : List (metadata dtyp)} {post : code dtyp}
    (hc : x.top.code = ((IId x0, INSTR_Op (OP_GetElementPtr gep_no_flags i8T
      (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md) :: post) :
    ∀ av vs, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some (.DTYPE_Base .DTYPE_Pointer)) e = some av →
      idxs.mapM (fun (t, z) => atomVal3 (locals x.st) (some t) z) = some vs →
      ¬ GepWildExcused gep_no_flags i8T av vs :=
  gep_hnexW (F := F) hc rfl (by
    rintro ⟨id', fl, t, du, e', idxs', md', c', a, vs, steps, h, hinb, -⟩
    rw [hc] at h; cases h; cases hinb)

end Rule6

end Equiv.Sim.GepF6Wild
